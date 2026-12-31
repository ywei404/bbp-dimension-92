"""Check archived hashes and Lean reports, or replay the complete source closure."""
from pathlib import Path
import tables
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    'BBP.Period.GridData.canonical',
    'BBP.Period.GridData.finite_field',
    'BBP.Period.GridData.weight_in_field',
    'BBP.Period.linear_iff_injective',
    'BBP.Period.RationalModel.descent',
    'BBP.Period.Frame.variation',
    'BBP.Period.GridData.test_C',
    'BBP.Period.GridData.test_Z',
    'BBP.Period.GridData.bridge',
    'BBP.Period.GridData.obstruction',
    'BBP.Period.local_bridge',
    'BBP.Period.numerical_iff',
    'BBP.Period.dimension_three',
    'BBP.Period.rational_primitive',
    'BBP.Period.irrational_primitive',
    'BBP.Period.irrational_all',
    'BBP.Period.quadratic_obstruction',
    'BBP.Period.conditional_classification',
    'BBP.Period.Family.from_finite_injectivity',
    'BBP.Period.Family.classification_of_preprint',
    'BBP.Geometry.smooth_both',
    'BBP.Geometry.complex_points',
    'BBP.Geometry.Relative.push_chart',
    'BBP.Geometry.smooth_pair',
    'BBP.Summand.stalk_bijective',
    'BBP.Summand.Model.smooth_pair_summand',
    'BBP.Summand.System.realizations',
    'BBP.Summand.System.filtered_realizations',
    'BBP.Period.RelativeData.occurrence',
    'BBP.Period.linear_of_direct_orbit',
    'BBP.Period.linear_of_twisted_orbit',
    'BBP.Period.linear_of_ambient_orbit',
    'BBP.Period.Family.linear_of_two_inputs',
    'BBP.Period.Family.classification_of_two_inputs',
    'BBP.Period.Family.from_relative_pairs',

    'BBP.Evaluations.degree_two_catalogue',
    'BBP.Second.cubic_attained',
    'BBP.Second.two_block_cubic',
    'BBP.Second.seventh_family',
    'BBP.Angle.angular_derivative',
    'BBP.Angle.d9_cert',
    'BBP.Angle.d10_cert',
    'BBP.Angle.d9_zero',
    'BBP.Angle.d10_zero',
    'BBP.LogGrid.compact_exact',
    'BBP.LogGrid.twenty_two',
    'BBP.LogGrid.ten_estimate',
    'BBP.Second.odd_span',
    'BBP.Second.unit_bound',
    'BBP.Second.all_values',
    'BBP.Second.thirteen',
    'BBP.Second.Cert.iff_coordinates',
    'BBP.Second.paper_iff',
    'BBP.Second.both_sums',
    'BBP.Second.multiplier_field',
    'BBP.Second.multiplier_dim',
    'BBP.Second.rational_iff',
    'BBP.Second.seven_types',
    'BBP.Second.irrational_lifts',
    'BBP.Second.irrational_minimal',
    'BBP.Second.unique_irrational_type',
    'BBP.Second.signed_sixty',
}
REQUIRED.update(['BBP.Forced.forced_factors', 'BBP.Forced.forced_factors_of_sum', 'BBP.Forced.three_complete', 'BBP.Forced.shift_basis', 'BBP.Forced.exact_projection', 'BBP.Forced.three_applications', 'BBP.Forced.degree_dimension_table', 'BBP.Forced.complement_values', 'BBP.Forced.dyadic_expansion', 'BBP.Prime13.prime_orders', 'BBP.Prime13.no_high_signed', 'BBP.Prime13.fourRadices_complete', 'BBP.Dimension.four_exact', 'BBP.Dimension.global_dimension_92', 'BBP.Plane.no_seventh', 'BBP.Formal94.formal_and_evaluated', 'BBP.Grid.two_lengths', 'BBP.Pairs.paired_classification', 'BBP.Evaluations.degree_two_catalogue', 'BBP.Abel.logs_exist', 'BBP.Abel.reflect', 'BBP.Abel.inv', 'BBP.Abel.pent', 'BBP.Pent.finite_certificate', 'BBP.Pent.certificate34', 'BBP.Abel.first_moment', 'BBP.Abel.third_moment', 'BBP.Abel.cancellation', 'BBP.Abel.lattice', 'BBP.Abel.exact_values', 'BBP.Abel.select_integer', 'BBP.Abel.printed_enclosures', 'BBP.Second.thirteen', 'BBP.Second.multiplier_dim', 'BBP.Second.seven_types', 'BBP.Second.unique_irrational_type', 'BBP.Period.Family.from_finite_injectivity', 'BBP.Period.Family.classification_of_preprint', 'BBP.Period.Family.from_relative_pairs'])
def check(test, message):
    if not test: raise RuntimeError(str(message))

def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda:stream.read(2**20),b''): h.update(block)
    return h.hexdigest()

def original_manifest(current):
    """Reconstruct the pinned input inventory without rewriting any receipt."""
    key = 'audit/edition.json'
    record = json.loads((ROOT / key).read_bytes())
    originals = current.copy()
    originals.pop(key)
    for name, old_hash in record['prior'].items():
        check(name in originals and originals[name] != old_hash, name + ' edition mapping')
        originals[name] = old_hash
    raw = (json.dumps(originals, indent=2, ensure_ascii=False) + '\n').encode()
    check(hashlib.sha256(raw).hexdigest() == record['manifest'], 'archived manifest')
    return originals


def reports(source, raw, label):
    log=raw.decode('utf-8')
    check(not re.search(r"(?m)(error[:(]|sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|warning: declaration uses 'sorry')",log), label+" diagnostics")
    lines=re.findall(r"(?m)^'([^'\r\n]*(?:'[^\r\n]*)?)' (?:depends on axioms: \[([^\]\r\n]*)\]|does not depend on any axioms)\r?$",log)
    for name, axioms in lines:
        used=set(filter(None,(s.strip() for s in axioms.split(','))))
        check(used<=STANDARD,(label,name,used-STANDARD))
    check(len(lines)==source.count('#print axioms'),(label,len(lines),source.count('#print axioms')))
    return [n for n,_ in lines]

def audit():
    manifest=json.loads((ROOT/'SHA256.json').read_text('utf8'))
    for f,digest in manifest.items():
        loc=(ROOT/f).resolve()
        check(loc.is_relative_to(ROOT) and loc.is_file() and sha(loc)==digest, f)
    prior = original_manifest(manifest)
    modules=json.loads((ROOT/'modules.json').read_text('utf8'))
    seen={'Mathlib'}
    all_names=[]
    current=[]
    for item in modules:
        name=item['module']
        check(name not in seen and re.fullmatch(r'\w+',name), name)
        src=name+'.lean'
        log='records/'+name+'.log'
        check(src in manifest and log in manifest and 'records/'+name+'.json' in manifest,name)
        text=(ROOT/src).read_text('utf8')
        deps=set(re.findall(r'(?m)^import (\S+)',text))
        deps={d for d in deps if not d.startswith('Mathlib.')}
        check(deps<=seen, (name,deps-seen))
        seen.add(name)
        check(not re.search(r'(?m)^\s*(?:private\s+)?(?:axiom|sorry|admit)\b|\b(?:sorryAx|native_decide|ofReduceBool|ofReduceNat)\b',text),name)
        data=json.loads((ROOT/'records'/(name+'.json')).read_text('utf8'))
        check(prior[src]==data.get('identity',data)['source'],name+' source')
        check(prior[log]==data['log'],name+' historical log digest')
        found=reports(text,(ROOT/log).read_bytes(),name)
        check(len(found)==item['checks'],name+' report count')
        all_names.extend(found)
        if item['stage']=='final':
            current.extend(found)
        if item['stage']=='22-23':
            check('warning:' not in (ROOT/log).read_text('utf8'),name+' warning')
    check(REQUIRED<=set(all_names), REQUIRED-set(all_names))
    closure=set()
    pending=['I180All']
    while pending:
        name=pending.pop()
        if name in closure: continue
        check(name in seen, name)
        closure.add(name)
        pending += [dep for dep in re.findall(r'(?m)^import (\S+)',(ROOT/(name+'.lean')).read_text('utf8')) if dep.split('.')[0]!='Mathlib']
    check(closure==seen-{'Mathlib'},'entry point closure')
    if 'audit/rebuild.json' in manifest:
        comparison=json.loads((ROOT/'audit/rebuild.json').read_text('utf8'))
        check([c['module'] for c in comparison]==[m['module'] for m in modules if m['stage']!='interval180'],'rebuild order')
        for row in comparison:
            name=row['module']
            receipt=json.loads((ROOT/'records'/(name+'.json')).read_text('utf8'))
            check(row['sourceMatches'] and row['reportNamesMatch'],name+' rebuild')
            check(row['threads']==int(receipt['threads']) and row['seconds']==receipt['seconds'],name+' timing')
    replaylog=(ROOT/'audit'/'kernel-report.txt').read_text('utf8')
    sequence=[row['module'] for row in modules if row['stage']=='22-23']
    entries=re.findall(r'(?m)^PASS (\w+) (\d+)$',replaylog)
    check([name for name,n in entries]==sequence,'kernel reports and import order')
    check('Kernel replay passed for '+str(len(sequence))+' modules and '+str(sum(int(n) for name,n in entries))+' constant entries.' in replaylog,'kernel totals')
    check({p.stem for p in ROOT.glob('*.lean')}==seen-{'Mathlib'},'Lean inventory')
    more=(ROOT/'audit'/'final-kernel.txt').read_text('utf8')
    additions=[row['module'] for row in modules if row['stage']=='final']
    added=re.findall(r'(?m)^PASS (\w+) (\d+)$',more)
    check([name for name,n in added]==additions,'new kernel reports')
    check('Kernel replay passed for '+str(len(additions))+' modules and '+str(sum(int(n) for name,n in added))+' constant entries.' in more,'new kernel total')
    extra=[m for m in modules if m['stage']=='interval180']
    names=[m['module'] for m in extra]
    report=(ROOT/'audit'/'kernel-180.txt').read_text('utf8')
    parts=re.findall(r'(?m)^PASS (I180\w+) (\d+)$',report)
    check([m for m,n in parts]==names,'interval replay order')
    total=sum(int(n) for m,n in parts)
    check(f"Kernel replay passed for {len(extra)} modules and {total} constant entries." in report,
          'interval replay total')
    check('PASS independent interval proof' in report,'interval dependency audit')
    for entry in ('tailG','tailT','pair_eval','evalG180','evalT180','pi_bounds','G_interval',
                  'productG','T_intervals','finiteChecks','lattice180','selected_values','select180'):
        check('USES BBP.I180.'+entry+'\n' in report,entry)
    for entry in ('exact_values','printed_enclosures','first_moment','third_moment','lattice'):
        check('EXCLUDES BBP.Abel.'+entry+'\n' in report, entry)
    check('USES BBP.Pent.certificate34\n' in report,'34-row certificate')
    check('EXCLUDES BBP.Evaluations.Nine.both9\n' in report,'independent of both9')
    for n in ('cubic_difference','branch_zero','orbit_lattice','selected_values','three_intervals',
              'G_interval','T_intervals','finiteChecks','tailG','tailT','realG','machin','pi_bounds'):
        check('BBP.I180.'+n in set(all_names),n)
    for name in names:
        log=(ROOT/'records'/(name+'.log')).read_text('utf8')
        check('warning:' not in log, name+' warning')
    repeat=json.loads((ROOT/'audit/rebuild-180.json').read_text('utf8'))
    check([r['module'] for r in repeat]==names+['Replay180'],'independent rebuild order')
    for r in repeat:
        module=r['module']
        if module=='Replay180':
            check(r['source']==prior['audit/Replay180.lean'] and r['log']==prior['audit/kernel-180.txt'],'replay script')
        else:
            receipt=json.loads((ROOT/'records'/(module+'.json')).read_text('utf8'))
            check(all(receipt[k]==r[k] for k in ('source','object','log')),module+' independent rebuild')
        check(r['threads']==4,module+' thread count')
    subprocess.run([sys.executable,'-B','check_interval180.py'],cwd=ROOT,check=True)
    tables.verify(ROOT,ROOT/'records')
    transcript=(ROOT/'audit'/'computational.log').read_text('utf8')
    check('All selected checks passed.' in transcript and len(re.findall('(?m)^Running ',transcript))==21,'v13 computational checks')
    check('All 12 rational enclosures verified.' in (ROOT/'audit/loggrid.txt').read_text('utf8'),'grid enclosure checks')
    print(f"PASS  {len(manifest)} SHA-256 digests, {len(modules)} Lean modules, {len(all_names)} axiom reports ({sum(m['checks'] for m in extra)} for the interval extension).")
    print('Recorded reports use at most propext, Classical.choice and Quot.sound.')
    return modules

def replay(modules,jobs):
    env=os.environ.copy()
    env['LEAN_NUM_THREADS']=str(jobs)
    version=subprocess.check_output(['lean','--version'],env=env,cwd=ROOT,text=True)
    check('version 4.37.1' in version,version)
    with tempfile.TemporaryDirectory(prefix='bbp2223_') as tmp:
        env['LEAN_PATH']=os.pathsep.join([str(Path(tmp).resolve()),env.get('LEAN_PATH','')])
        for i,rec in enumerate(modules,1):
            name=rec['module']
            source=(ROOT/(name+'.lean')).read_text('utf8')
            print(f"[{i}/{len(modules)}] {name}",flush=True)
            r=subprocess.run(['lean',f'-j{jobs}','-o',str(Path(tmp)/(name+'.olean')),name+'.lean'],
                cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if r.returncode:
                sys.stderr.write(r.stdout.decode('utf-8',errors='replace'))
                raise SystemExit(r.returncode)
            found=reports(source,r.stdout,name)
            expected=reports(source,(ROOT/'records'/(name+'.log')).read_bytes(),name)
            check(sorted(found)==sorted(expected),name+' report names')
            if name in ('CatalogueAudit','DegreeAudit'):
                (Path(tmp)/(name+'.log')).write_bytes(r.stdout)
        tables.verify(ROOT,Path(tmp))
        final=[r['module'] for r in modules if r['stage']=='final']
        subprocess.run(['lean',f'-j{jobs}','--run',str(ROOT/'audit'/'ReplayFinal.lean'),*final],
            cwd=ROOT,env=env,check=True)
        new=[r['module'] for r in modules if r['stage']=='22-23']
        subprocess.run(['lean',f'-j{jobs}','--run',str(ROOT/'audit'/'Replay.lean'),*new],
            cwd=ROOT,env=env,check=True)
        interval=[r['module'] for r in modules if r['stage']=='interval180']
        subprocess.run(['lean',f'-j{jobs}','--run',str(ROOT/'audit'/'Replay180.lean'),*interval],
            cwd=ROOT,env=env,check=True)
    print('PASS  Full Lean replay with fresh project objects.')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--threads',type=int,default=4)
    args=parser.parse_args()
    if args.threads<1: parser.error('positive thread count required')
    mods=audit()
    if args.replay: replay(mods,args.threads)

