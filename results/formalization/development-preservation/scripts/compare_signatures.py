#!/usr/bin/env python3
from pathlib import Path
import ast, hashlib, json, os, re, shutil, subprocess, sys

ROOT = Path.cwd()
BASE = ROOT / '.scratch/o123-smx54ly3v-integration'
OUT = ROOT / '.scratch/o123-signature-comparison'
DEVLIB = OUT / 'dev-lib'
LOGS = OUT / 'logs'
LOGS.mkdir(parents=True, exist_ok=True)
ORIGINAL = os.environ.get('LEAN_PATH', '')
DECL = re.compile(r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([A-Za-z_][A-Za-z0-9_.']*)")
SIG = re.compile(r'@@SIG\|([^|]+)\|([^|]+)\|(.*?)\|@@ENDSIG', re.S)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def snapshot():
    arts = {}
    for p in (BASE / '.lake/build/lib/lean').rglob('*'):
        if p.is_file():
            arts[str(p.relative_to(BASE / '.lake/build/lib/lean'))] = digest(p)
    status = subprocess.check_output(['git','-C',str(BASE),'status','--porcelain=v1','-uall'], text=True)
    return {'head': subprocess.check_output(['git','-C',str(BASE),'rev-parse','HEAD'], text=True).strip(),
            'status_sha256': hashlib.sha256(status.encode()).hexdigest(),
            'artifact_count': len(arts), 'artifact_sha256': hashlib.sha256(json.dumps(arts,sort_keys=True).encode()).hexdigest(),
            'status': status}

before = snapshot()
(OUT/'base-before.json').write_text(json.dumps({k:v for k,v in before.items() if k!='status'},indent=2)+'\n')
(OUT/'base-before-status.txt').write_text(before['status'])
if before['head'] != 'a6f44758e36df3fe0ba772532d849952ec43311d':
    raise SystemExit('unexpected frozen base '+before['head'])
if DEVLIB.exists(): shutil.rmtree(DEVLIB)
print('COPY canonical artifacts to private overlay', flush=True)
subprocess.run(['cp','-a','--reflink=auto',str(BASE/'.lake/build/lib/lean')+'/',str(DEVLIB)+'/'],check=True)

HEADER = '''set_option pp.fullNames true
set_option pp.explicit true
open Lean Elab Command
'''
DUMP = '''
run_cmd do
  let env ← getEnv
  let targets : Array Name := TARGETS
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if targets.contains mod then
        logInfo m!"@@SIG|{name}|{mod}|{info.type}|@@ENDSIG"
'''
DUMP_NAMES = '''
run_cmd do
  let env ← getEnv
  let names : Array Name := NAMES
  for name in names do
    let some info := env.find? name | throwError m!"missing declaration {name}"
    logInfo m!"@@SIG|{name}|EXPLICIT|{info.type}|@@ENDSIG"
'''

def run_lean(source, log, lean_path, output=None, root=None, allow_failure=False):
    env=dict(os.environ)
    env['LEAN_PATH']=str(lean_path)+((':'+ORIGINAL) if ORIGINAL else '')
    cmd=['lean','-DwarningAsError=true']
    if root is not None: cmd.append('--root='+str(root))
    if output is not None: cmd += ['-o',str(output)]
    cmd.append(str(source))
    print('LEAN',source,'>',log.name,flush=True)
    with log.open('w') as f:
        result=subprocess.run(cmd,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT)
    if result.returncode:
        tail='\n'.join(log.read_text(errors='replace').splitlines()[-30:])
        if allow_failure:
            print('SUPERSEDED VARIANT FAILED',source,'\n'+tail,flush=True)
            return False
        raise SystemExit(f'Lean failed {source} ({result.returncode})\n{tail}')
    if output is not None and not output.is_file():
        if allow_failure:return False
        raise SystemExit('missing output '+str(output))
    return True

def parse(log):
    records={}
    for name,mod,typ in SIG.findall(log.read_text(errors='replace')):
        if name in records: raise SystemExit('duplicate signature record '+name)
        records[name]={'module':mod,'type':typ.strip()}
    return records

def source_names(path):
    return set(DECL.findall(path.read_text()))

def explicit_records(records, simple_names):
    grouped={s:[] for s in simple_names}
    for name,rec in records.items():
        simple=name.rsplit('.',1)[-1]
        if simple in grouped: grouped[simple].append((name,rec))
    out={}
    missing=[]
    for simple, values in grouped.items():
        if len(values)!=1:
            missing.append({'simple':simple,'candidates':[v[0] for v in values]})
        else:
            out[values[0][0]]=values[0][1]
    return out,missing

O2_NAMES = [
 'O2ActualBandLowFrequency','O2ActualCurrentMoments','O2DiscreteEighthMoment',
 'O2DyadicPathMaximum','O2ExplicitAveraging','O2RegularizedHigherMoments']
O2_MODULES=['SquareIce.Analysis.'+x for x in O2_NAMES]
DEV_O2 = BASE/'development/o2'
DEV_O2_REL={m:'SquareIce/Analysis/'+m.rsplit('.',1)[1]+'.lean' for m in O2_MODULES}
# Topological order over only the variants being rebuilt.
graph={}
for m in O2_MODULES:
 text=(DEV_O2/DEV_O2_REL[m]).read_text()
 graph[m]=set(re.findall(r'(?m)^\s*import\s+(SquareIce\.Analysis\.[A-Za-z0-9_]+)',text)) & set(O2_MODULES)
ordered=[]
def visit(m):
 if m in ordered:return
 for d in sorted(graph[m]):visit(d)
 if m not in ordered:ordered.append(m)
for m in sorted(O2_MODULES):visit(m)
print('O2 VARIANT BUILD ORDER',ordered,flush=True)
dev_build_status={}
for m in ordered:
 rel=Path(*m.split('.')).with_suffix('.olean')
 out=DEVLIB/rel
 out.parent.mkdir(parents=True,exist_ok=True)
 if out.exists():out.unlink()
 ok=run_lean(DEV_O2/DEV_O2_REL[m],LOGS/('dev-build-'+m+'.log'),DEVLIB,out,root=DEV_O2,allow_failure=True)
 dev_build_status[m]=ok
 if not ok:
  # Keep subsequent independent variants testable, but record the restored
  # dependency as canonical rather than mislabelling it as the failed variant.
  canonical=BASE/'.lake/build/lib/lean'/rel
  if not canonical.is_file():raise SystemExit('no canonical fallback for '+m)
  shutil.copy2(canonical,out)
  print('restored canonical dependency after superseded failure',m,flush=True)

imports='\n'.join('import '+m for m in O2_MODULES)
targets=' #['+','.join('`'+m for m in O2_MODULES)+']'
dump_src=OUT/'SignatureDumpO2.lean'
dump_src.write_text(imports+'\n'+HEADER+DUMP.replace('TARGETS',targets))
run_lean(dump_src,LOGS/'canonical-o2-signatures.log',BASE/'.lake/build/lib/lean')
run_lean(dump_src,LOGS/'development-o2-signatures.log',DEVLIB)
can_all=parse(LOGS/'canonical-o2-signatures.log')
dev_all=parse(LOGS/'development-o2-signatures.log')
results=[]
for m in O2_MODULES:
 dev_path=DEV_O2/DEV_O2_REL[m]
 can_path=BASE/DEV_O2_REL[m]
 simple=source_names(dev_path)
 can,miss_c=explicit_records({n:r for n,r in can_all.items() if r['module']==m},simple)
 dev,miss_d=explicit_records({n:r for n,r in dev_all.items() if r['module']==m},simple)
 names=sorted(set(can)|set(dev))
 ok=dev_build_status[m]
 diffs=[] if not ok else [{'name':n,'canonical':can.get(n),'development':dev.get(n)} for n in names if can.get(n,{}).get('type')!=dev.get(n,{}).get('type')]
 results.append({'module':m,'development_elaboration':ok,'explicit_simple_names':len(simple),'canonical_records':len(can),'development_records':len(dev),
   'canonical_selection_issues':miss_c,'development_selection_issues':miss_d,
   'name_sets_equal':set(can)==set(dev),'exact_type_matches':(len(names)-len(diffs) if ok else None),'differences':diffs})
print('O2 comparisons recorded',flush=True)

O1 = [
 ('SquareIce.Components.CoherentBandAndShear', BASE/'development/O1O3/CoherentBandAndShear.lean'),
 ('SquareIce.TorusLimit.CommonLawBatch', BASE/'development/O1/CommonLawBatch.lean'),
 ('SquareIce.Components.EnclosingCircuitProbability', BASE/'development/O1O3/EnclosingCircuitProtection.lean')]
for index,(module,dev_path) in enumerate(O1):
 can_path=BASE/Path(*module.split('.')).with_suffix('.lean')
 simple=source_names(dev_path)
 dump=OUT/f'O1CanonicalDump{index}.lean'
 dump.write_text('import '+module+'\n'+HEADER+DUMP.replace('TARGETS',' #[`'+module+']'))
 log=LOGS/f'canonical-o1-{index}.log'
 run_lean(dump,log,BASE/'.lake/build/lib/lean')
 can_all_one=parse(log)
 can,miss_c=explicit_records(can_all_one,simple)
 names=sorted(can)
 dev_dump=OUT/f'O1DevelopmentDump{index}.lean'
 names_lean=' #['+','.join('`'+n for n in names)+']'
 dev_dump.write_text(dev_path.read_text()+'\n'+HEADER+DUMP_NAMES.replace('NAMES',names_lean))
 dev_log=LOGS/f'development-o1-{index}.log'
 ok=run_lean(dev_dump,dev_log,DEVLIB,allow_failure=True)
 dev_all_one=parse(dev_log) if ok else {}
 dev={n:r for n,r in dev_all_one.items() if n in can}
 miss_d=[] if ok and set(dev)==set(can) else [] if ok else [{'elaboration':'superseded development file failed; see its build log'}]
 diffs=[] if not ok else [{'name':n,'canonical':can.get(n),'development':dev.get(n)} for n in names if can[n]['type']!=dev.get(n,{}).get('type')]
 results.append({'module':module,'development_elaboration':ok,'development_file':str(dev_path.relative_to(BASE)),
   'explicit_simple_names':len(simple),'canonical_records':len(can),'development_records':len(dev),
   'canonical_selection_issues':miss_c,'development_selection_issues':miss_d,'name_sets_equal':set(can)==set(dev),
   'exact_type_matches':(len(names)-len(diffs) if ok else None),'differences':diffs})
 print('O1 comparison',module,flush=True)

after=snapshot()
(OUT/'base-after.json').write_text(json.dumps({k:v for k,v in after.items() if k!='status'},indent=2)+'\n')
(OUT/'base-after-status.txt').write_text(after['status'])
unchanged={k:before[k]==after[k] for k in ['head','status_sha256','artifact_count','artifact_sha256']}
summary={'base':'a6f44758e36df3fe0ba772532d849952ec43311d','groups':len(results),
 'base_unchanged':unchanged,'all_exact':all(r['development_elaboration'] and r['name_sets_equal'] and not r['differences'] and not r['canonical_selection_issues'] and not r['development_selection_issues'] for r in results),
 'results':results}
(OUT/'SIGNATURE_COMPARISON.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
for r in results:
 print(r['module'],'names',r['canonical_records'],r['development_records'],'differences',len(r['differences']),'issues',r['canonical_selection_issues'],r['development_selection_issues'],flush=True)
print('BASE UNCHANGED',unchanged,flush=True)
print('ALL EXACT',summary['all_exact'],flush=True)
if not all(unchanged.values()):raise SystemExit('frozen base changed')
