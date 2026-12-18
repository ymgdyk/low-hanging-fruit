import os,subprocess,pathlib,concurrent.futures as cf
P=pathlib.Path
os.chdir(P(__file__).resolve().parent)
os.environ['LEAN_PATH']='.'
import shutil,sys
exe=shutil.which(sys.argv[1] if len(sys.argv)>1 else 'lean')
if not exe: sys.exit('Provide the full path to Lean 4.37.1')
version=subprocess.check_output([exe,'--version'],text=True)
if 'version 4.37.1,' not in version: sys.exit(version)
if '--check' in sys.argv:
 print(version);sys.exit(0)
P('progress.txt').write_text('')
def lc(n):
 with open(n+'.log','w',encoding='utf8') as f:
  rc=subprocess.call([str(exe),'-j1','-s','65536','-o',n+'.olean',n+'.lean'],stdout=f,stderr=subprocess.STDOUT)
 with open('progress.txt','a') as f: print(n,rc,file=f)
 if rc: raise RuntimeError(n)
for n in ['Sun644','Rows','Gate','Cbank','D3List','D1List']:lc(n)
with cf.ThreadPoolExecutor(int(os.getenv('LEAN_JOBS','4'))) as pool:list(pool.map(lc,[f'D{r}P{i}' for r in (3,1) for i in range(0,256,8)]))
for n in ['D3Bank','D1Bank','G3','G1','Final','Least']:lc(n)
print(P('Least.log').read_text())
