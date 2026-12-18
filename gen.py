from pathlib import Path
M,N=256,7654105
group=8
Z=Path('.')
def write(name,imp,lines):
    (Z/(name+'.lean')).write_text('\n'.join(
      ['import '+i for i in imp]+['open Sun644 Rows','namespace Certs',
      'set_option maxRecDepth 100000','set_option maxHeartbeats 0',
      'set_option exponentiation.threshold 10000000']+lines+['end Certs','']),encoding='utf8')
def tree(v,op):
    if len(v)==1:return v[0]
    m=len(v)//2
    return op(tree(v[:m],op),tree(v[m:],op),m,v)
def bank(prefix,start,end):
    if end-start==1:return '(.leaf '+prefix+str(start)+')'
    m=(start+end)//2
    return '(.node %d %s %s)'%(m,bank(prefix,start,m),bank(prefix,m,end))
def nat(n):return hex(n)
def il(xs):return '['+','.join(map(str,xs))+']'
def q(k,r,x):return x*(k*x+r)//2
C=[0]*M; XC=[[] for _ in C]
for x in range(-2259,2260):
    j,s=divmod(q(3,1,x),M);C[s]|=1<<j;XC[s].append(x)
lines=['def c%d : Slot PC := mkC %d %s (by decide) %s (by decide +kernel)'%
        (s,s,nat(C[s]),il(XC[s])) for s in range(M)]
write('Cbank',['Rows'],lines+['def cbank : Bank PC := '+bank('c',0,M)])
T=[(a,b) for a in range(8) for b in range(6) if 9**a*16**b<=N]
ts='['+','.join('(%d,%d)'%t for t in T)+']'
for r in (3,1):
  ds=list(range(-1480,1481))
  pref='d'+str(r)+'_';DN='D'+str(r)
  write(DN+'List',['Cbank'],['def dx%d : List Int := %s'%(r,il(ds))])
  D=[0]*M;imps=[]
  for lo in range(0,M,group):
    ln=[];name=DN+'P'+str(lo);imps.append(name)
    for s in range(lo,lo+group):
      for d in ds:
        z=q(7,r,d);u=(s-z)%M
        D[s]|=C[u]<<((z+u-s)//M)
      ln.append('def %s%d : Slot (PD %d) := mkD %d cbank %d %s (by decide) dx%d (by decide +kernel)'%
          (pref,s,r,r,s,nat(D[s]),r))
    write(name,[DN+'List'],ln)
  B='b'+str(r)
  write(DN+'Bank',imps,['def '+B+' : Bank (PD '+str(r)+') := '+bank(pref,0,M)])
  gates=[];lines=['def ts%d : List (Nat × Nat) := %s'%(r,ts)]
  for s in range(M):
    m=(N-(r==3)-s)//M+1
    target=(1<<m)-1-(s==0)
    actual=0
    for a,b in T:
      z=9**a*16**b;u=(s-z)%M;actual|=D[u]<<((z+u-s)//M)
    assert actual&target==target
    g='g%d_%d'%(r,s);gates.append(g)
    lines.append('theorem %s : Gate %d %d %d := single (s:=%d) (fun i hp hb => finish %d i %d hp hb %s (by decide) ts%d (by decide +kernel))'%(g,r,s,s+1,s,s,r,B,r))
  G=tree(gates,lambda a,b,m,v:'(joinG '+a+' '+b+')')
  write('G'+str(r),[DN+'Bank','Gate'],lines+['theorem all%d : Gate %d 0 256 := %s'%(r,r,G)])
write('Final',['G1','G3'],[
 'theorem minimal {n r : Int} (hr : r=1 ∨ r=3) (hn : 0<n) (hb : n<7654105) : Represented n r := by',
 '  rcases hr with h | h <;> subst r',
 '  · exact applyG all1 hn (by change n ≤ (7654105:Int); omega)',
 '  · exact applyG all3 hn (by change n ≤ (7654104:Int); omega)',
 'theorem endpoint : Represented 7654105 1 := ⟨0,0,1564,-1067,by decide⟩',
 '#print axioms minimal','#print axioms endpoint'])
print('256 C rows; 512 D rows; 512 final coverages pass')

