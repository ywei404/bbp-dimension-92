"""Compare both Appendix C tables with degree_two.json, using Python 3.10+.

Use --pdf with pdfplumber installed to check the supplied review PDF as well.
The PDF readback uses the printed columns of this edition. It locates the
last two pages dynamically. A native LaTeX build may have different geometry.
"""
from pathlib import Path
from fractions import Fraction as Q
import argparse
import json
import re

if not __debug__:
    raise RuntimeError("Enable Python assertions.")
HERE = Path(__file__).resolve().parent
SECTIONS = [
    ("sq:vectors","14.3"), ("sq:vectors","14.3"), ("sq:vectors","14.3"),
    ("sq:fractions","14.4"), ("sq:fractions","14.4"), ("sq:vectors","14.3"),
    ("deg:dseven","15.1"), ("cl:attain","21.1"), ("deg:cubic","18.5"),
    ("deg:cubic","18.5"),
]


def printed_base(value):
    if value == "531441/4096":
        assert Q(value) == Q(3,2)**12
        return "(3/2)^{12}"
    if value == "1048576":
        assert int(value) == 2**20
        return "2^{20}"
    return value


def metadata(row):
    return [str(row["group"]), row["id"], printed_base(row["base"]),
            str(row["length"]), row["lambda_tex"], row["h"], str(len(row["terms"]))]


def link(name, origin, target):
    return (r"\hypertarget{" + origin + "-" + name + r"}{\hyperlink{" +
            target + "-" + name + "}{" + name + "}}")


def tex_table(area):
    tables = re.findall(r"\\begin\{tabular\*\}(.*?)\\end\{tabular\*\}", area, re.S)
    assert len(tables) == 1
    data = tables[0].split(r"\toprule", 1)[1].split(r"\bottomrule", 1)[0]
    lines = []
    for line in data.splitlines():
        line = line.strip()
        if not line or line == r"\midrule" or re.fullmatch(r"\\addlinespace\[\d+pt\]", line):
            continue
        assert line.endswith(r"\\"), line
        lines.append([v.strip() for v in line[:-2].split("&")])
    return lines


def check_tex(tex, rows):
    left, right = r"\label{app:two}", r"\label{app:twoC}"
    assert tex.count(left) == tex.count(right) == 1
    body, area = tex.split(left)
    first, second = area.split(right)
    values, coeffs = tex_table(first), tex_table(second)
    assert values.pop(0) == ["Group","Row","$B$","$N$",r"$\lambda$","$h$","$m$","Section"]
    assert coeffs.pop(0) == ["Row"] + ["$r$", "$C_r$"]*6
    assert len(values) == len(rows) == len(SECTIONS)
    for row, cells, (label, _) in zip(rows, values, SECTIONS):
        name = row["id"]
        expected = metadata(row)
        expected[1] = link(name,"dv","dc")
        for k in (2,4,5):
            expected[k] = "$" + expected[k] + "$"
        expected.append(r"\ref{" + label + "}")
        assert expected == cells, (name,expected,cells)
        assert body.count(r"\label{" + label + "}") == 1, label
        terms = row["terms"]
        for start in range(0,len(terms),6):
            line = [link(name,"dc","dv") if start == 0 else ""]
            for j, v in terms[start:start+6]:
                line.extend([str(j), "$"+str(v)+"$"])
            seen = coeffs.pop(0)
            assert seen == line + [""]*(13-len(line)), (name,start,seen)
    assert not coeffs, "Unexpected sparse lines"
    print("Appendix C source: ten rows, all metadata, cross-references and 186 nonzero pairs verified.")


def text(glyphs):
    return "".join(g["text"] for g in sorted(glyphs,key=lambda c:c["x0"])).replace("−","-")


def printed_cells(glyphs, edges):
    out = []
    for lo,hi in zip(edges,edges[1:]):
        group = [g for g in glyphs if lo <= (g["x0"] + g["x1"])/2 < hi]
        # The powers in the B and lambda columns use smaller raised glyphs.
        base = text(g for g in group if g["size"] >= 8)
        power = text(g for g in group if g["size"] < 8)
        out.append(base + ("^{" + power + "}" if power else ""))
    return out


def check_pdf(path,rows):
    import pdfplumber
    with pdfplumber.open(path) as pdf:
        index, sparse = pdf.pages[-2:]
        pages = {p.page_obj.pageid:p for p in pdf.pages}
        assert "Catalogue of degree-two" in index.extract_text()
        assert "Sparse integer coefficients" in sparse.extract_text()

        def links(page, x):
            return sorted([a for a in page.annots if abs(a["x0"]-x)<.1],
                          key=lambda a:-a["y0"])

        def target(annotation):
            d = annotation["data"]["Dest"]
            return pages[d[0].objid], float(d[3])

        def row_target(annotation, page, peer):
            dest, y = target(annotation)
            # Click rectangle starts 3 pt below baseline. The destination
            # shows 22 pt of context above the first line of the row.
            assert dest is page and abs(y-peer["y0"]-25)<.02

        forward = links(index,130)
        back = links(sparse,71)
        sec = sorted((a for a in index.annots if a["x0"]>480),key=lambda a:-a["y0"])
        assert len(forward)==len(back)==len(sec)==len(rows)
        for i,row in enumerate(rows):
            a,b = forward[i],back[i]
            row_target(a,sparse,b)
            row_target(b,index,a)
            assert abs(a["y0"]-sec[i]["y0"])<2
            line = [g for g in index.chars if a["y0"]<=(g["y0"]+g["y1"])/2<=a["y1"]]
            got = printed_cells(line,[70,110,164,232,281,355,439,480,530])
            expected = metadata(row) + [SECTIONS[i][1]]
            assert got == expected,(row["id"],got,expected)
            dest,y = target(sec[i])
            heading = text(g for g in dest.chars
                           if 34 < y-g["y0"] < 44 and g["x0"]<120)
            assert heading.split()[0] == expected[-1], (row["id"],heading,expected[-1])

        # Read every digit and minus sign beneath the sparse header.
        # Each pair occupies one of six equal-width bands.
        stride = (sparse.width-144-31)/6
        edges = [70] + [x for i in range(6) for x in (103+i*stride,124+i*stride)] + [530]
        glyphs = [g for g in sparse.chars if g["y0"]<back[0]["y1"]]
        baselines = sorted({round(g["y0"]+g["size"]/5,2) for g in glyphs},reverse=True)
        for i,row in enumerate(rows):
            terms = row["terms"]
            for start in range(0,len(terms),6):
                y = baselines.pop(0)
                if start==0:
                    assert abs(y-back[i]["y0"]-3)<.02
                line = [g for g in glyphs if abs(g["y0"]+g["size"]/5-y)<.02]
                cells = printed_cells(line,edges)
                expected = [row["id"] if start==0 else ""]
                for j,v in terms[start:start+6]:
                    expected.extend([str(j),str(v)])
                assert cells == expected+[""]*(13-len(expected)), (row["id"],start,cells)
        assert not baselines, "Unexpected printed coefficients"
    print("Appendix C PDF: all ten index rows, 186 signed pairs, 20 reciprocal links and ten section targets verified.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pdf",action="store_true",help="Also check the distributed review PDF.")
    args = ap.parse_args()
    source = HERE/"BBP_Dimension_92.tex"
    if not source.is_file():
        source = HERE/"verification_input.tex"
    rows = json.loads((HERE/"degree_two.json").read_text(encoding="utf8"))
    assert [r["id"] for r in rows] == [f"D{i}" for i in range(1,11)]
    assert sum(len(r["terms"]) for r in rows)==186
    check_tex(source.read_text(encoding="utf8"),rows)
    if args.pdf:
        check_pdf(HERE/"BBP_Dimension_92.pdf",rows)


if __name__=="__main__":
    main()
