"""Replay the finite checks in Section 12 and match the tables to their inputs.
Requires Python 3.10+ and Node.js with BigInt. No third-party modules are needed.
The analytic steps and the final two small exceptions are proved in the paper.
"""
from paper_input import PAPER
import json, re, subprocess, sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
if not __debug__:
    raise RuntimeError("Run without -O so assertions remain enabled.")
root = Path(__file__).resolve().parent
def read(name):
    return (root / name).read_text(encoding='utf-8-sig')
tex = read(PAPER)
def table(marker):
    src = tex.split(marker, 1)[1].split(r'\midrule', 1)[1].split(r'\bottomrule',1)[0]
    return [[x.strip().strip('$') for x in line.split('&')]
            for line in src.split(r'\\') if line.strip()]

def verify_catalogue():
    blocks = defaultdict(set)
    rows = [row for row in json.loads(read('catalogue.json')) if row['group'] != 23]
    for row in rows:
        b = abs(Fraction(row['base']))
        families = []
        for c in ['2','3','3/2','4/3']:
            power = Fraction(c)
            while power < b:
                power *= Fraction(c)
            if power == b:
                families.append(c)
        assert len(families)==1
        blocks[families[0]].add(row['id'])
    assert len(rows)==92 and [len(blocks[k]) for k in ['2','3','3/2','4/3']]==[79,9,4,0]
    data={row['id']:row['lambda_tex'] for row in rows}
    assert data['R1']==r'\sqrt{3}' and data['R2']=='1'
    assert 'R1' in blocks['3'] and 'R2' in blocks['2']
    assert blocks['3/2']=={'R39','R40','R41','R42'}
    blocks['2'].add('R1')
    blocks['3/2'].add('R2')
    blocks['4/3'].add('R1')
    assert blocks['2'] & blocks['3']==blocks['4/3']
    assert (blocks['2']|blocks['3']) & blocks['3/2']=={'R2'}
    assert len(set.union(*blocks.values()))==92
    print('Catalogue split 79 + 9 + 4. Shared basis entries R1 and R2.',flush=True)
    return {c:len(group) for c,group in blocks.items()}

def verify_zero_data():
    src = read('verify_binary.js').split('const zeros=',1)[1].split(';',1)[0]
    actual = json.loads(re.sub(r'(\d+):',r'"\1":',src))
    vectors = defaultdict(list)
    for tag,expr in table('Coefficients in the local bases'):
        if tag:
            h=tag
        compact=expr.replace('{','').replace('}','').replace(' ','')
        parts=re.findall(r'([+-]?)(\d*)e_(\d+)',compact)
        assert ''.join(s+c+'e_'+j for s,c,j in parts)==compact
        vec={j:(-1 if s=='-' else 1)*int(c or '1') for s,c,j in parts}
        assert len(vec)==len(parts)
        vectors[h].append(vec)
    assert vectors==actual and sum(map(len,vectors.values()))==12
    print('All 12 printed dyadic zero vectors agree with the product input.',flush=True)

def verify_ranks():
    result=[]
    for prog in ('verify_binary.js','tern_all.js','frac_verify.js'):
        log=subprocess.check_output(['node',prog],cwd=root,encoding='utf8')
        print(log, end='',flush=True)
        for line in log.splitlines():
            if re.fullmatch(r'\d+( \d+){7}',line.strip()):
                result.append(list(map(int,line.split())))
    expected=[]
    totals=defaultdict(int)
    for row in table(r'$u-z$ & $\varphi(h)$ & Bound'):
        if row[0]:
            c=row[0]
        vals=list(map(int,row[1:]))
        expected.append(vals)
        h,E,D,u,z,b,phi,contribution=vals
        assert 0<=z<=u<=D<=2*E and b==u-z and contribution==phi*b
        totals[c]+=contribution
    assert result==expected and len(expected)==16
    return dict(totals)

if __name__=='__main__':
    lower=verify_catalogue()
    verify_zero_data()
    upper=verify_ranks()
    assert lower==upper=={'2':80,'3':9,'3/2':5,'4/3':1}
    subprocess.run([sys.executable,'-B','univ_bound.py'],cwd=root,check=True)
    print('All finite checks for Section 12 passed. See the text for the analytic arguments.')
