"""Review the 130-page v13r3 layout. Adapted from programs/check_links.py.

Run with pdfplumber and pypdfium2 installed. The counters and anchors here
apply to the separately rendered proof revision.
"""
from collections import Counter
import csv, json, re
from pathlib import Path
import pdfplumber
import sys
import pypdfium2 as pdfium

if not __debug__:
    raise SystemExit("Use Python without -O.")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PDF = ROOT / "paper/BBP_Dimension_92.pdf"
sys.path.insert(0, str(ROOT / "programs"))
from check_print import section_for
from check_catalogue_two import check_pdf as degree_two_pdf
from check_pdf import read_page

def read(name):
    return (ROOT/("paper" if name.endswith(".tex") else "programs")/name).read_text(encoding="utf8")

names = ["R%d" % i for i in range(1,105)]
records = json.loads(read("catalogue.json"))
assert [r["id"] for r in records] == names
with open(ROOT/"programs/row_ids_v8_to_v9.csv", encoding="utf8", newline="") as f:
    labels = list(csv.DictReader(f))
assert [r["v9_id"] for r in labels] == names
assert len(set(r["v8_id"] for r in labels)) == len(names)
for i, (r, t) in enumerate(zip(records, labels)):
    assert int(t["starred"]) == (i >= 92) == (r["group"] == 23)
    assert (int(t["length"]), t["base"], t["prefactor"], int(t["nonzero"])) == (
        r["length"], str(r["base"]), str(r["h"]), len(r["terms"]))

body = read("BBP_Dimension_92.tex").split(r"\clearpage\appendix")[0]
body = re.sub(r'% TOC-BEGIN.*?% TOC-END', '', body, flags=re.S)
tag = re.compile(r"\\hyperlink\{val-(R\d+)\}\{\1\}")
expected = Counter(tag.findall(body))
plain_r = re.findall(r"\bR\d+\b", tag.sub("", body))
assert plain_r == ["R1","R42","R93","R98"]
expected.update(plain_r)
assert sum(expected.values()) == 313

typetag = re.compile(r"\\hyperlink\{type-([DL]\d+)\}\{\1\}")
def_tag = re.compile(r"\\hypertarget\{type-([DL]\d+)\}\{\1\}")
expected_types = Counter(typetag.findall(body))
assert sum(expected_types.values()) == 105
plain_d = re.findall(r"\b[DL]\d+\b", def_tag.sub("",typetag.sub("",body)))
assert plain_d == ["D9","D10"]
assert Counter(def_tag.findall(body)) == Counter(expected_types.keys())
expected_types.update(plain_d)
type_refs = []
type_locations = {}
locations = {"A":{}, "B":{}}
rows = []
nlinks = 0
sections = {}
headings = {}
codas = []
with pdfplumber.open(PDF) as doc:
    assert len(doc.pages) == 130
    sparse = {}
    for i, page in enumerate(doc.pages[112:128]):
        key = None
        for rid, pairs in read_page(page,i==0):
            if rid:
                assert rid not in sparse
                key = rid
                sparse[key] = []
            assert key is not None
            sparse[key].extend(pairs)
    assert list(sparse)==names and all(sparse[r["id"]]==r["terms"] for r in records)
    print("PASS  Appendix B with 4,284 signed pairs")
    # Appendix C reciprocal links identify the exact index-row destinations.
    back = sorted([a for a in doc.pages[-1].annots if abs(a["x0"]-71)<.1],
                  key=lambda a:-a["y0"])
    assert len(back)==10
    for i in (9,10):
        target = back[i-1]["data"]["Dest"]
        assert target[0].objid == doc.pages[-2].page_obj.pageid
        type_locations["D"+str(i)] = (129,float(target[3]))
    # Identify the end of the contents from the first section's own link.
    first = doc.pages[1].annots[0]["data"]["Dest"][0].objid
    first_body = next(p.page_number for p in doc.pages if p.page_obj.pageid == first)
    assert first_body == 6
    number = {p.page_obj.pageid: p.page_number for p in doc.pages}
    for p in doc.pages:
        if not p.annots:
            continue
        chars = [((c["x0"]+c["x1"])/2, (c["y0"]+c["y1"])/2, c["text"])
                 for c in p.chars if c["text"] in "RDL0123456789"]
        # Record typeset subsection headings by page and actual height.
        if p.page_number <= 40:
            for c in p.chars:
                if abs(c["x0"]-72)>.05: continue
                if abs(c["size"]-12.25)<.05 and c["text"].isdigit():
                    line = "".join(ch["text"] for ch in p.chars
                                   if abs(ch["y0"]-c["y0"])<.05 and ch["x0"]<94)
                    if re.fullmatch(r"\d\.\d",line.strip()):
                        headings[line.strip()] = (p.page_number,c["y0"])
                if c["text"] == "A" and abs(c["size"]-11.15)<.05:
                    line = "".join(ch["text"] for ch in p.chars
                                   if abs(ch["y0"]-c["y0"])<.05)
                    if line.startswith("A seventh-root coda."):
                        codas.append((p.page_number,c["y0"]))
        # In the L/D tables and at the introduction of D7, the destination
        # is 2.35 em above the baseline. The font descent is 0.2 em.
        if p.page_number in (67,74,77):
            for c in p.chars:
                if c["text"] not in ("L","D"):
                    continue
                if p.page_number == 67 and abs(c["x0"]-98.9)>.1:
                    continue
                if p.page_number == 74 and abs(c["x0"]-80)>.1:
                    continue
                if p.page_number == 77 and abs(c["x0"]-291.8)>.1:
                    continue
                y = (c["y0"]+c["y1"])/2
                digit = [s for x,v,s in chars if abs(v-y)<.01 and
                         c["x1"] <= x < c["x1"]+c["size"]*.6 and s.isdigit()]
                if digit:
                    key = c["text"] + digit[0]
                    assert key not in type_locations
                    type_locations[key] = (p.page_number,c["y0"]+2.55*c["size"])
        for a in p.annots:
            if "Dest" not in a["data"]:
                continue
            d = a["data"]["Dest"]
            dest_page = number[d[0].objid]
            nlinks += 1
            if 2 <= p.page_number < first_body or p.page_number>len(doc.pages)-2:
                continue
            x, y, x1, y1 = (a[k] for k in ("x0","y0","x1","y1"))
            if len(doc.pages)-20<=p.page_number<=len(doc.pages)-18 and x>480 and abs(x1-x-37)<.02:
                printed = "".join(ch["text"] for ch in p.chars
                                  if x<=(ch["x0"]+ch["x1"])/2<=x1
                                  and y<=(ch["y0"]+ch["y1"])/2<=y1)
                row = "".join(ch["text"] for ch in p.chars
                              if 121<=ch["x0"]<151 and y<=(ch["y0"]+ch["y1"])/2<=y1)
                assert row in names and row not in sections, (p.page_number,row)
                assert printed == section_for(row), (row,printed)
                sections[row] = (printed,dest_page,float(d[3]))
            title = "".join(s for u,v,s in sorted(c for c in chars
                             if x<=c[0]<=x1 and y<=c[1]<=y1))
            if re.fullmatch(r"[LD]\d+", title):
                type_refs.append((p.page_number,title,dest_page,float(d[3])))
            if not re.fullmatch(r"R\d+", title):
                continue
            section = None
            if abs(x-121)<.05 and abs(y1-y-12.7)<.02:
                section = "A"
            elif abs(x-71)<.05 and abs(y1-y-11.9)<.02:
                section = "B"
            if section:
                assert title not in locations[section], (section, title)
                # Rows start 3 points above the link bottom. Each target
                # leaves 22 points of context above the label baseline.
                locations[section][title] = (p.page_number, y + 3 + 22)
            rows.append((p.page_number, title, section, dest_page, float(d[3])))
        p.close()
for s in locations:
    assert list(locations[s]) == names, (s,list(locations[s]))
body_end = locations["A"]["R1"][0]
found = Counter(label for p,label,*_ in rows if p < body_end)
assert found == expected, ("missing",expected-found,"extra",found-expected)
for p,label,section,dest_page,dest_y in rows:
    page,y = locations["B" if section == "A" else "A"][label]
    assert page == dest_page and abs(y-dest_y)<.025, (p,label,section,page,y,dest_page,dest_y)
notes = len(rows)-sum(found.values())-2*len(names)
assert notes == 15 and nlinks == 1592
assert list(sections)==names and len(codas)==1
for row,(num,dp,dy) in sections.items():
    coda = int(row[1:])>=99
    target,base = codas[0] if coda else headings[num]
    # ReportLab places a little context above a subsection or paragraph.
    diff = dy-base
    assert dp==target and (26<diff<31 if coda else 35<diff<43), (row,num,dp,target,diff)
print("All 104 Section cells match the printed derivation headings, including the six coda links.")
print("PDF row links verified at row level. Body %d, appendix notes %d, A/B links %d, total internal links %d."
      % (sum(found.values()), notes, 2*len(names), nlinks))
assert Counter(k for _,k,_,_ in type_refs) == expected_types
assert set(type_locations)==set(expected_types), type_locations
for p,k,dp,dy in type_refs:
    page,y = type_locations[k]
    assert dp == page and abs(y-dy)<.025,(p,k,page,y,dp,dy)
print("All %d references to the 15 referenced L and D formulas point to their definitions." % len(type_refs))

degree_two_pdf(PDF, json.loads(read("degree_two.json")))
doc = pdfium.PdfDocument(str(PDF))
texts = [page.get_textpage().get_text_bounded().replace("\r", "") for page in doc]
with (HERE/"statements.csv").open(encoding="utf-8-sig", newline="") as source:
    claims = list(csv.DictReader(source))
assert len(claims)==38
for row in claims:
    heading = r"(?m)^"+row["Type"].capitalize()+" "+row["Number"]+r"(?:\. | \()"
    pages = [i for i,t in enumerate(texts,1) if re.search(heading,t)]
    assert pages[0]==int(row["PDF page"]), (row["Number"],pages)
assert not any("??" in t for t in texts)
print("PASS  All 38 heading locations")
lrows = re.findall(r"(?m)^L[1-6] .+$", texts[66])
expected_lines = []
for key, line in re.findall(r"(?m)^\\hypertarget\{type-(L\d+)\}.*?&(.*)$", read("BBP_Dimension_92.tex")):
    vals = [s.strip().rstrip("\\").strip("$") for s in line.split("&")]
    # Radical bars are paths. Inspect them separately on page 67.
    expected_lines.append(key+" "+" ".join(vals).replace(r"\sqrt3","3"))
assert len(lrows)==6
assert [line.replace("−","-").replace(", ",",") for line in lrows]==expected_lines
print("PASS  Six L vectors and their text fields on page 67")
