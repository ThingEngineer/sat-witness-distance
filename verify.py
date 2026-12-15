"""Standalone replay. No previously built modules accepted."""
import os, sys, re, shutil, subprocess, tempfile, runpy
from pathlib import Path
here=Path(__file__).resolve().parent
root=here/'lean'
if len(sys.argv)!=2: sys.exit('Usage: python3 -uIB verify.py /absolute/path/to/lean')
lean=Path(sys.argv[1]).resolve()
extras=runpy.run_path(str(here/'audit.py'))
require=extras['check']
extras['hashes']('SHA256SUMS.txt',here)
extras['hashes']('compiler.sha256',lean.parent.parent)
print('PASS package and toolchain hashes')
print(subprocess.check_output([lean,'--version'],text=True).strip())
mods=(here/'modules.txt').read_text().split()
base,new=mods[:-4],mods[-4:]
require(len(set(mods))==len(mods)==1863,'module list')
with tempfile.TemporaryDirectory() as tmp:
    wd=Path(tmp)
    env=dict(os.environ,LEAN_PATH=tmp)
    env.pop('LEAN_SRC_PATH',None)
    def run(*cmd,fail=False):
        p=subprocess.run(cmd,cwd=wd,env=env,text=True,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,timeout=100)
        require((p.returncode!=0)==fail,p.stdout[:1500])
        if fail:
            require('error:' in p.stdout and 'timeout' not in p.stdout and 'unknown' not in p.stdout
                    and any(s in p.stdout for s in ("tactic 'apply' failed, failed to unify",'type mismatch','unsolved goals','tactic \'rfl\' failed','tactic \'rewrite\' failed')),p.stdout[:500])
        else:
            require('warning:' not in p.stdout and 'depends on axioms:' not in p.stdout,p.stdout[:500])
        return p.stdout
    count=0
    audit=[]
    for m in base+new:
        path=root/(m+'.lean')
        shutil.copyfile(path,wd/path.name)
        src=path.read_text()
        src=src.replace("set_option maxRecDepth 8192","") if m in {"SelectBoundary","SelectEquality","SelectMinimum"} else src
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|set_option)\b',re.sub(r'--[^\n]*|/-.*?-/','',src,flags=re.S)),m)
        out=run(lean,'-o',m+'.olean',path.name)
        names=re.findall(r'^theorem ([\w.]+)',src,re.M)
        checked=re.findall(r"^'([^']+)' does not depend on any axioms$",out,re.M)
        require(names and len(names)==len(set(checked))==len(checked)
                and all(sum(c.endswith('.'+name) for c in checked)==1 for name in names),m)
        count+=len(names)
        if m in base and count%100< len(names): print('base audits',count,m)
        if m in new:
            scope=''
            for line in src.splitlines():
                if line in ['namespace Job','namespace Pick','namespace Fee']:
                    scope=line.split()[1]+'.'
                if line=='end Fee': scope=''
                if line.startswith('def ') or line.startswith('structure '):
                    audit.append('SatReview.Gen.Hist.VM.Standard.'+scope+line.split()[1])
            print(out,end='')
    print('PASS',len(new),'new modules,',count,'theorems rebuilt,',0,'cached')
    (wd/'Audit.lean').write_text('import StandardTheorems\n'+''.join('#print axioms '+x+'\n' for x in audit))
    out=run(lean,'Audit.lean')
    require(out.count('does not depend on any axioms')==len(audit),'definitions')
    print(out,end='')
    print('PASS',len(audit),'definition audits')
    for m,before,after in [
        ('StandardTargets','fixedLength m ∧','Standard.total m ∧'),
        ('StandardTail','a : Eventual.Inside D','a : Eventual.Covers D'),
        ('StandardTheorems','Cuts.below α Cuts.half','Cuts.below α Cuts.one'),
        ('StandardTheorems','Standard.high pair ordinary3 ↔ TMCall.sameRP','Standard.high pair ordinary3 ↔ TMCall.sameP')]:
        src=(root/(m+'.lean')).read_text()
        require(before in src,m)
        (wd/'Bad.lean').write_text(src.replace(before,after,1))
        run(lean,'Bad.lean',fail=True)
        print('REJECTED',m,before,'->',after)
    shutil.copyfile(root/'StandardCases.lean',wd/'StandardCases.lean')
    (wd/'listing').write_text(run(lean,'--run','StandardCases.lean'))
    print(run(sys.executable,'-IB',root/'standard_cases.py'),end='')

    extras['audit'](lean,wd)
    extras['controls'](lean,wd)
    print('PASS complete replay')
