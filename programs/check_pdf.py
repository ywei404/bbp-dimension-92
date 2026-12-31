"""Optional readback of every printed coefficient from the delivered PDF.
Install pdfplumber. Parsing is specific to the layout of this edition.
"""
import json
from pathlib import Path
import re
import pdfplumber

ROOT = Path(__file__).resolve().parent

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def read_integer(chars):
    normal = ''.join(x['text'] for x in chars if x['size'] >= 7).replace('−','-')
    powers = ''.join(x['text'] for x in chars if x['size'] < 7)
    if not powers:
        return int(normal)
    m = re.fullmatch(r'(-?)(?:(\d+)⋅)?2',normal)
    require(m is not None, (normal,powers))
    return (-1 if m[1] else 1) * int(m[2] or 1) * 2**int(powers)

def read_page(p, first):
    stride = (p.width-144-31)/6
    chars = [r for r in p.chars if r['top'] > (168 if first else 84)]
    ylines = sorted(set(round(c['top'],2) for c in chars
                 if 102<c['x0']<123 and c['text'].isdigit()))
    for y in ylines:
        line = sorted([c for c in chars if abs(c['top']-y)<3.5],key=lambda c:c['x0'])
        rid = ''.join(c['text'] for c in line if c['x0'] < 100)
        pairs = []
        for k in range(6):
            x = 103+k*stride
            off = ''.join(c['text'] for c in line if x-1<c['x0']<x+21)
            val = [c for c in line if x+21<c['x0']<x+stride-1]
            if not off:
                require(not val,'An integer lacks an offset')
                continue
            pairs.append([int(off),read_integer(val)])
        yield rid,pairs

def main():
    data = json.loads((ROOT/'catalogue.json').read_text('utf-8-sig'))
    sparse = {}
    with pdfplumber.open(ROOT/'BBP_Dimension_92.pdf') as pdf:
        start = next(i for i in range(len(pdf.pages)-1,-1,-1)
                     if 'Read each row from left to right' in pdf.pages[i].extract_text())
        for i,p in enumerate(pdf.pages[start:-2]):
            key = None
            for rid,pairs in read_page(p,i==0):
                if rid:
                    require(rid not in sparse,rid)
                    sparse[rid] = []
                    key = rid
                require(key is not None,'Missing row label')
                sparse[key].extend(pairs)
    require(list(sparse) == [r['id'] for r in data], 'Incorrect order or row labels')
    for r in data:
        k = r['id']
        require(sparse[k]==r['terms'],(k,sparse[k][:5],r['terms'][:5]))
    print('PASS: PDF glyphs of all',len(data),'rows and',
          sum(map(len,sparse.values())),'signed coefficient pairs match the catalogue.')
if __name__=='__main__':
    main()
