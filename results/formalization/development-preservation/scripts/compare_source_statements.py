#!/usr/bin/env python3
from pathlib import Path
import json,re
ROOT=Path.cwd(); BASE=ROOT/'.scratch/o123-smx54ly3v-integration'
PAT=re.compile(r"(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*(?P<kind>theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+(?P<name>[A-Za-z_][A-Za-z0-9_.']*)")

def declarations(path):
 text=path.read_text(); hits=list(PAT.finditer(text)); out={}
 for i,m in enumerate(hits):
  end=hits[i+1].start() if i+1<len(hits) else len(text)
  block=text[m.start():end].rstrip()
  kind=m.group('kind');name=m.group('name')
  if kind in ('theorem','lemma','instance'):
   b=re.search(r':=\s*by\b',block)
   if b is None:b=re.search(r':=',block)
   statement=block[:b.start()].rstrip() if b else block
  else: statement=block
  out[name]={'kind':kind,'statement':statement,'block':block}
 return out

def norm(s):return re.sub(r'\s+',' ',s).strip()
GROUPS=[
 ('SquareIce.Analysis.O2ActualBandLowFrequency','development/o2/SquareIce/Analysis/O2ActualBandLowFrequency.lean','SquareIce/Analysis/O2ActualBandLowFrequency.lean'),
 ('SquareIce.Analysis.O2ActualCurrentMoments','development/o2/SquareIce/Analysis/O2ActualCurrentMoments.lean','SquareIce/Analysis/O2ActualCurrentMoments.lean'),
 ('SquareIce.Analysis.O2DiscreteEighthMoment','development/o2/SquareIce/Analysis/O2DiscreteEighthMoment.lean','SquareIce/Analysis/O2DiscreteEighthMoment.lean'),
 ('SquareIce.Analysis.O2DyadicPathMaximum','development/o2/SquareIce/Analysis/O2DyadicPathMaximum.lean','SquareIce/Analysis/O2DyadicPathMaximum.lean'),
 ('SquareIce.Analysis.O2ExplicitAveraging','development/o2/SquareIce/Analysis/O2ExplicitAveraging.lean','SquareIce/Analysis/O2ExplicitAveraging.lean'),
 ('SquareIce.Analysis.O2RegularizedHigherMoments','development/o2/SquareIce/Analysis/O2RegularizedHigherMoments.lean','SquareIce/Analysis/O2RegularizedHigherMoments.lean'),
 ('SquareIce.Components.CoherentBandAndShear','development/O1O3/CoherentBandAndShear.lean','SquareIce/Components/CoherentBandAndShear.lean'),
 ('SquareIce.TorusLimit.CommonLawBatch','development/O1/CommonLawBatch.lean','SquareIce/TorusLimit/CommonLawBatch.lean'),
 ('SquareIce.Components.EnclosingCircuitProbability','development/O1O3/EnclosingCircuitProtection.lean','SquareIce/Components/EnclosingCircuitProbability.lean')]
results=[]
for module,drel,crel in GROUPS:
 d=declarations(BASE/drel);c=declarations(BASE/crel)
 rows=[]
 for name in sorted(set(d)|set(c)):
  dv=d.get(name);cv=c.get(name)
  rows.append({'name':name,'development_kind':dv and dv['kind'],'canonical_kind':cv and cv['kind'],
   'statement_exact':bool(dv and cv and norm(dv['statement'])==norm(cv['statement'])),
   'body_exact':bool(dv and cv and norm(dv['block'])==norm(cv['block'])),
   'development_statement':dv and dv['statement'],'canonical_statement':cv and cv['statement']})
 results.append({'module':module,'development_count':len(d),'canonical_count':len(c),
  'development_only':sorted(set(d)-set(c)),'canonical_only':sorted(set(c)-set(d)),
  'statement_mismatches':[r for r in rows if not r['statement_exact']],
  'definition_body_mismatches':[r for r in rows if r['development_kind'] not in ('theorem','lemma','instance') and not r['body_exact']]})
for r in results:
 print(r['module'],'development',r['development_count'],'statement mismatches',len(r['statement_mismatches']),'definition-body mismatches',len(r['definition_body_mismatches']))
 for x in r['statement_mismatches'][:10]:print(' STATEMENT',x['name'],x['development_kind'],x['canonical_kind'])
 for x in r['definition_body_mismatches'][:10]:print(' BODY',x['name'],x['development_kind'],x['canonical_kind'])
Path('.scratch/o123-signature-comparison/SOURCE_STATEMENT_COMPARISON.json').write_text(json.dumps({'results':results},indent=2)+'\n')
