"""Additional checks on an already compiled tree. Python 3.10+, standard library only."""
import sys, re, tempfile, subprocess, hashlib, os
from pathlib import Path
here=Path(__file__).resolve().parent
def check(b,m):
    if not b: raise ValueError(m)
def hashes(path,base):
    for row in (here/path).read_text().splitlines():
        digest,f=row.split('  ',1)
        check(hashlib.sha256((base/f).read_bytes()).hexdigest()==digest,f)
def audit(lean,objects):
    mods=(here/'modules.txt').read_text().split()
    check(len(mods)==len(set(mods))==1863,'module names')
    graph={}
    defs=[]
    public=[]
    private=[]
    edges=[]
    for m in mods:
        code=(here/'lean'/(m+'.lean')).read_text()
        check((objects/(m+'.olean')).is_file(),m)
        body=re.sub(r'--[^\n]*|/-.*?-/','',code,flags=re.S)
        check(not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|noncomputable|opaque|extern|macro|syntax|elab|run_tac|initialize|attribute|example)\b|@\[|#(?!print axioms )',body),m)
        scope=[]
        parents=[]
        for line in body.splitlines():
            if not line.strip():continue
            v=line.split()
            if v[0]=='set_option':
                check(m in ['SelectBoundary','SelectEquality','SelectMinimum'] and line=='set_option maxRecDepth 8192',m)
            if v[0]=='import':
                check(len(v)==2 and v[1] in graph,(m,v))
                parents.append(v[1])
            if v[0]=='namespace': scope.append(v[1])
            if v[0]=='end': check(scope.pop()==v[1],m)
            if v[0] in ('def','structure','abbrev','inductive','class','theorem'):
                (public if v[0]=='theorem' else defs).append('.'.join(scope+[v[1]]))
            if v[:2]==['private','theorem']:
                check(m=='Pilot',m)
                private.append('.'.join(scope+[v[2]]))
        check(not scope,m)
        graph[m]=parents
        edges.append(m+' '+' '.join(parents))
    roots=sorted(set(mods)-{a for l in graph.values() for a in l})
    reach=set()
    for m in reversed(mods):
        if m=='StandardTheorems' or m in reach:
            reach.add(m)
            reach.update(graph[m])
    print('PASS topological order',len(mods),'modules',sum(map(len,graph.values())),'import edges, implicit Init')
    print('StandardTheorems imports (inclusive)',len(reach),'outside',sorted(set(mods)-reach))
    print('Leaves',roots)
    check(len(public)==5614 and len(private)==8 and len(defs)==4803,'counts')
    check(len(set(defs+public))==len(defs+public),'names')
    print('Import index digest',hashlib.sha256(('\n'.join(edges)+'\n').encode()).hexdigest())
    with tempfile.TemporaryDirectory() as wd:
        def run(src):
            (Path(wd)/'Inspect.lean').write_text(src)
            out=subprocess.run([lean,'Inspect.lean'],cwd=wd,env=dict(os.environ,LEAN_PATH=str(objects)),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            errors=[x for x in out.stdout.splitlines() if not x.endswith('does not depend on any axioms')]
            check(out.returncode==0 and not errors,errors[:15])
            return re.findall(r"^'([^']+)' does not depend on any axioms$",out.stdout,re.M)
        a=run((here/'lean/Pilot.lean').read_text()+'\n'+''.join('#print axioms '+x+'\n' for x in private))
        check(all(any(x.endswith(n) for x in a) for n in private),a)
        print('PASS private lemmas',len(private))
        imports=''.join('import '+x+'\n' for x in roots)
        a=run(imports+''.join('#print axioms '+x+'\n' for x in defs))
        check(a==defs,(set(defs)-set(a),set(a)-set(defs)))
        print('PASS axiom-free named definitions, abbreviations and type declarations',len(a))
        names=[x for x in public if x.endswith(('.sheldonYoung','.manuscript','.satComplete','.pIff','.npIff','.rpIff','.exactRun'))]
        a=run(imports+''.join('#print axioms '+x+'\n' for x in names))
        check(a==names and len(a)>=7,a)
        print('PASS endpoints',*a,sep='\n')
def controls(lean,objects):
    import json
    tests=here/'tests'
    review=here/'verification'
    with tempfile.TemporaryDirectory() as wd:
        env=dict(os.environ,L=str(lean),LEAN_PATH=str(objects))
        def run(*cmd,fail=False):
            result=subprocess.run(cmd,cwd=wd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
            out=result.stdout
            check((result.returncode!=0)==fail,out[:800])
            if fail:
                check('error:' in out and 'timeout' not in out and 'unknown' not in out and
                      any(s in out for s in ("tactic 'apply' failed, failed to unify",'type mismatch','unsolved goals',"tactic 'rfl' failed","tactic 'rewrite' failed")),out[:500])
            else: check('warning:' not in out and 'depends on axioms:' not in out,out[:500])
            return out
        for case,(py,mutations) in json.loads((tests/'controls.json').read_text()).items():
            print(case)
            for m,b,a in mutations:
                src=(here/'lean'/(m+'.lean')).read_text()
                check(b in src and b!=a,m)
                (Path(wd)/'Mutant.lean').write_text(src.replace(b,a,1))
                run(lean,'Mutant.lean',fail=True)
                print('REJECTED',m,b,'->',a)
            (Path(wd)/case).write_bytes((tests/case).read_bytes())
            (Path(wd)/'listing').write_text(run(lean,'--run',case))
            print(run(sys.executable,'-IB',tests/py),end='')
        for name in ['Challenge.lean','CoinsOnly.lean','Blank.lean']:
            (Path(wd)/name).write_bytes((review/'model'/name).read_bytes())
            print(run(lean,name),end='')
        for p in [review/'fidelity/boundary.py',review/'model/control.py']:
            print(run(sys.executable,'-IB',p),end='')
        print('PASS additional controls')

