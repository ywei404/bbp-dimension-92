"""Read back the two LaTeX appendices and both JSON representations.

Usage: python check_print.py [BBP_Dimension_92.tex] [--data-dir DIRECTORY]
The input is the actual TeX source, not an intermediate table or PDF extraction.
No typesetting or table-generation package is imported.
"""
from paper_input import PAPER
import argparse
import json
import re
from fractions import Fraction as Q
from pathlib import Path


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def unique_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8-sig"),
                      object_pairs_hook=unique_object)


def math_content(s):
    require(s.startswith("$") and s.endswith("$") and s.count("$")==2,
            "invalid math cell", s)
    return s[1:-1]


def number(cell):
    """Parse the small arithmetic grammar of the printed tables exactly."""
    s = "".join(math_content(cell).split())
    sign = -1 if s.startswith("-") else 1
    if sign < 0:
        s = s[1:]
    # Parentheses include the base of a fractional power such as (3/2)^12.
    match = re.fullmatch(r"\((\d+)/(\d+)\)\^\{(\d+)\}",s)
    if match:
        a,b,n = map(int,match.groups())
        return sign*Q(a,b)**n
    def factor(x):
        m = re.fullmatch(r"(\d+)(?:\^\{(\d+)\})?",x)
        require(m, "unexpected numeric expression",cell)
        return int(m[1])**int(m[2] or 1)
    parts = s.split("/")
    require(len(parts) <= 2, "unexpected quotient",cell)
    val = Q(sign)
    for x in parts[0].split(r"\cdot"):
        val *= factor(x)
    if len(parts)==2:
        val /= factor(parts[1])
    return val


def row_id(s, prefix, destination):
    m = re.fullmatch(r"\\hypertarget\{(val|vec)-(R\d+)\}"
                     r"\{\\hyperlink\{(val|vec)-(R\d+)\}\{(R\d+)\}\}",s)
    require(m and (m[1],m[3])==(prefix,destination)
            and m[2]==m[4]==m[5],"bad row ID or broken cross-link",s)
    return m[2]


def table_rows(s, header):
    """Read the tabular* bodies. A line of data must end with TeX \\\\."""
    tables = re.findall(r"\\begin\{tabular\*\}(.*?)\\end\{tabular\*\}",s,re.S)
    require(tables and len(tables)==s.count(r"\begin{tabular*}")
            ==s.count(r"\end{tabular*}"), "missing or unbalanced tables")
    for table in tables:
        found = False
        for line in table.splitlines():
            line = line.strip()
            if "&" not in line:
                require(r"\hypertarget" not in line, "row outside table grammar",line)
                continue
            require(line.endswith(r"\\"),"row terminator",line)
            cells = [x.strip() for x in line[:-2].split("&")]
            if not found:
                require(cells==header, "column headings", cells)
                found = True
            else:
                require(len(cells)==len(header), "column count", line)
                yield cells
        require(found,"missing headings")


def section_for(rid):
    # Inclusive upper bounds on row numbers. A star spans two constructions.
    ends = ((1,"3.1"),(2,"3.2"),(3,"3.3"),(5,"3.4"),(7,"3.5"),
            (9,"3.6"),(12,"3.7"),(16,"3.8"),(18,"4.1"),(20,"4.2"),
            (22,"4.4"),(26,"4.5"),(30,"5.3"),(34,"7.1"),(38,"7.2"),
            (42,"7.3"),(54,"9.3"),(58,"8.2"),(64,"9.3"),(70,"9.4"),
            (92,"9.5"),(98,"4.3"),(104,"9.3"))
    n = int(rid[1:])
    return next(num for last,num in ends if n<=last)

def subsection_map(body):
    result = {}
    major = minor = 0
    seq = list(re.finditer(r"^\\(section|subsection)\{",body,re.M))
    for i,m in enumerate(seq):
        if m[1] == "section":
            major += 1
            minor = 0
        else:
            minor += 1
            stop = seq[i+1].start() if i+1<len(seq) else len(body)
            area = body[m.start():stop]
            k = re.match(r"\\subsection\{[^\n]*?\}\s*\\label\{([^}]+)\}",area)
            if k:
                require(k[1] not in result,"Repeated section label",k[1])
                result[k[1]]=f"{major}.{minor}"
    return result

def read_back(source):
    left, right = r"\label{app:values}", r"\label{app:coeff}"
    require(source.count(left)==source.count(right)==1,"appendix labels")
    a,b = source.split(left)[1].split(right)
    b = b.split(r"\end{document}")[0].split(r"\section{")[0]
    for d, expected in ((11,[-20,-62,-16,-80,-34]),(13,[38,24,62,74,34,72])):
        m = re.findall(r"w_\{"+str(d)+r"\}=\(([-,\d ]+)\)",a)
        require(len(m)==1 and list(map(int,m[0].split(",")))==expected,
                "weighted sine constants",d)
    values = {}
    header = ["Group","Row","$B$","$N$",r"$\lambda$","$h$","$m$","Section"]
    body=source.split(r"\clearpage\appendix")[0]
    sections=subsection_map(body)
    if sections:
        require(body.count(r"\paragraph{A seventh-root coda.}\phantomsection\label{late:coda}")==1,
                "Missing coda anchor")
    for g,tag,B,N,lam,h,m,link in table_rows(a,header):
        rid = row_id(tag,"val","vec")
        require(rid not in values, "repeated value",rid)
        if int(rid[1:])>=99:
            require(link==r"\hyperref[late:coda]{\ref*{late:seven}}","Coda link",rid)
            key="late:seven"
        else:
            match=re.fullmatch(r"\\ref\{([^}]+)\}",link)
            require(match,"Missing Section link",rid,link)
            key=match[1]
        if sections:
            require(sections.get(key)==section_for(rid),"Wrong derivation",rid,key)
        require(g==r"$\ast$" or (g.isdigit() and 1<=int(g)<=22), "group",rid)
        values[rid] = (23 if g==r"$\ast$" else int(g),number(B),int(N),
                       math_content(lam),number(h),int(m))

    vectors = {}
    rid = None
    for cells in table_rows(b,["Row"]+["$r$","$C_r$"]*6):
        if cells[0]:
            rid = row_id(cells[0],"vec","val")
            require(rid not in vectors and rid in values,"unexpected vector",rid)
            vectors[rid] = []
        require(rid and cells[1],"missing row or first pair",cells)
        entries = vectors[rid]
        blank = False
        for i,x in zip(cells[1::2],cells[2::2]):
            if not i and not x:
                blank = True
                continue
            require(not blank and i.isdigit() and x,"malformed pair",rid,i,x)
            index,v = int(i),number(x)
            require(v.denominator==1 and v!=0,"signed integer",rid,index,v)
            require(1<=index<=values[rid][2] and
                    (not entries or entries[-1][0]<index),"offset order",rid,index)
            entries.append([index,int(v)])
    require(list(values)==list(vectors),"appendix IDs or ordering")
    return values,vectors


def compare(source, catalogue, full):
    values, vectors = read_back(source)
    require(len(catalogue)==len(values)==len(full)==104,"row counts")
    require(list(values)==["R"+str(i) for i in range(1,105)],"nonconsecutive row labels")
    require(list(values)==[r["id"] for r in catalogue] and
            set(values)==set(full),"catalogue IDs")
    count = slots = 0
    for r in catalogue:
        rid = r["id"]
        require(set(r)=={"id","group","length","lambda_tex","base","h","terms"},
                "unrecognized fields",rid)
        require(type(r["group"]) is int and type(r["length"]) is int and
                all(type(i) is int and type(n) is int for i,n in r["terms"]),
                "catalogue types",rid)
        expected = (r["group"],Q(r["base"]),r["length"],
                    r["lambda_tex"],Q(r["h"]),len(r["terms"]))
        require(values[rid]==expected,rid,"metadata",values[rid],expected)
        require(vectors[rid]==r["terms"],rid,"sparse coefficient mismatch")
        dense = [0]*r["length"]
        for i,n in vectors[rid]:
            dense[i-1] = n
        require(len(dense)==len(full[rid]),rid,"dense length")
        for i,(a,b) in enumerate(zip(dense,full[rid]),1):
            require(type(b) is int and a==b,rid,"dense coefficient",i,a,b)
        slots += len(dense)
        count += len(vectors[rid])
    require((slots,count)==(46140,4284),"unexpected totals")
    print("PASS: all 104 row IDs, cross-links, groups, bases, lengths, multipliers, "
          "normalizations, support counts and both weighted sine lists.")
    print("PASS: 4284 signed sparse entries and 46140 full positions, "
          "including 41856 zeros.")


def main():
    here = Path(__file__).resolve().parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("tex",type=Path,nargs="?")
    p.add_argument("--data-dir",type=Path,default=here)
    args = p.parse_args()
    tex = args.tex
    if tex is None:
        options = [folder/name for name in (PAPER,"appendix.tex")
                   for folder in (here,here.parent,Path.cwd())]
        tex = next((path for path in options if path.is_file()),None)
    require(tex is not None,"supply the manuscript .tex path")
    print("Reading appendix source from",tex.name)
    compare(tex.read_text(encoding="utf-8-sig"),
            load_json(args.data_dir/"catalogue.json"),
            load_json(args.data_dir/"vectors_full.json"))


if __name__=="__main__":
    main()
