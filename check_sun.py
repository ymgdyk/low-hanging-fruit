
N=7654105
def terms(k,r):
    out={}
    for sign in (1,-1):
        i=0 if sign==1 else 1
        while True:
            x=sign*i
            v=x*(k*x+r)//2
            if v>N: break
            assert v not in out
            out[v]=x
            i+=1
    return out

T=[]
u=1
while u<=N:
    t=u
    while t<=N:
        T.append(t)
        t*=16
    u*=9

C=terms(3,1)
buf=bytearray(N//8+1)
for v in C: buf[v//8] |= 1<<(v%8)
cbits=int.from_bytes(buf,'little')
mask=(1<<(N+1))-1
for r in (3,1):
    D=terms(7,r)
    probes=hits=0
    for t in T:
        for v in D:
            if t+v<=N:
                probes+=1
                hits+=N-t-v in C
    sums=0
    for v in D: sums |= (cbits<<v)&mask
    yes=0
    for t in T: yes |= (sums<<t)&mask
    no=(mask^1)&~yes
    first=(no&-no).bit_length()-1 if no else None
    print(r,len(C),len(D),len(T),probes,hits,no.bit_count(),first)

