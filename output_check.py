"""A parity containing the output and two inputs. See PARITY.md.

The short lists below were found by a floating-point LP. Verification
depends only on rational arithmetic in Q[sqrt(7)], not on the optimizer.
"""
from parity_check import R,F,o,z,t,i,rho,T

# P(label) = i^|x & z| X^x Z^z, x in low 2 bits, z in high 2.
# On each encoded wire give X and Z images. The two tuples are
# the coefficients on X, Z, Y respectively of a hull facet and a state.
h=R(F(-2),F(1))
A=((1,4),(2,8))
B=((1,6),(2,9))
C=((1,12),(3,8))
D=((5,11),(7,10))
E=((4,11),(6,10))
seeds={
  1:[(A,(-h,-o,-o),(z,o,z)), (A,(-h,o,-o),(z,z,-o)),
     (B,(-o,o,-h),(z,z,o)), (C,(-h,-o,-o),(o,z,z)),
     (C,(-h,-o,-o),(t,t,t)), (D,(-o,-h,-o),(t,-t,t))],
 -1:[(A,(-o,o,-h),(z,o,z)), (A,(-h,o,-o),(z,z,-o)),
     (A,(-h,o,-o),(-t,t,t)), (A,(-h,o,-o),(t,t,-t)),
     (C,(-h,o,o),(t,t,t)), (E,(o,o,-h),(-t,-t,-t))]}

def wt(a):return bin(a).count('1')
def phase(u,v):
    x,b=u&3,u>>2
    y,c=v&3,v>>2
    return (wt(x&b)+wt(y&c)-wt((x^y)&(b^c))+2*wt(b&y))%4

def image(basis,r,v):
    assert sum(k in [h,-h] for k in r)==1 and all(k in [h,-h,o,-o] for k in r)
    assert (all(k in [t,-t] for k in v) or
            (sum(k==z for k in v)==2 and all(k in [z,o,-o] for k in v)))
    return word_image(basis,r,v)

def word_image(basis,r,v):
    assert all(phase(a,b)%2==0 for a in basis[0] for b in basis[1])
    tab={0:o}
    for (a,b),values in zip(basis,[r,v]):
        assert phase(a,b)%2==1
        # Y=iXZ. Distinct encoded wires commute.
        opts=[(0,0,o),(a,0,values[0]),(b,0,values[1]),
              (a^b,(1+phase(a,b))%4,values[2])]
        new={}
        for u,val in tab.items():
            for p,j,c in opts:
                s=(j+phase(u,p))%4
                assert s in (0,2) and (u^p) not in new
                new[u^p]=(o if not s else -o)*val*c
        tab=new
    assert len(tab)==16
    return tab

def swap(u):
    return (u&5)*2+(u&10)//2
def flip(u,eps):
    # Global conjugation followed by S on all three sites interchanges
    # X and Y. If the root becomes Y, multiply by the parity operator.
    x,b=u&3,u>>2
    if wt(x)%2==0:return x+4*(x^b),o
    return x+4*(3^x^b),R(F(-eps if wt(x&b)==0 else eps))

def twirl(tab,eps):
    out=[]
    for u in range(16):
        j,sign=flip(u,eps)
        out.append((tab[u]+tab[swap(u)]+sign*(tab[j]+tab[swap(j)]))*R(F(1,4)))
    return out

def target(eps):
    # Root witness has trace normalized to one and X,Y,Z coordinates
    # -sqrt(7)/3. Retain twice the parity-projected operator.
    r=R(F(0),F(-1,3))
    out=[]
    for u in range(16):
        x,b=u&3,u>>2
        root=wt(x)%2
        y=wt(x&b)
        j=wt(x|b)
        sign=R(F(-eps if ((wt(x)+root)//2-y)%2 else eps))
        out.append([o,t,t*t][j]*(r if root else o)+
                   sign*r*[o,t,t*t][2-wt(b&~x)])
    return out

def inv(v):
    assert v.c==v.d==0
    m=v.a*v.a-7*v.b*v.b
    return R(v.a/m,-v.b/m)

def solve(cols,rhs):
    rows=[list(line) for line in zip(*cols,rhs)]
    for j in range(len(cols)):
        k=next(k for k in range(j,len(rows)) if rows[k][j]!=z)
        rows[k],rows[j]=rows[j],rows[k]
        u=inv(rows[j][j])
        rows[j]=[q*u for q in rows[j]]
        for k,row in enumerate(rows):
            if k!=j:rows[k]=[q-row[j]*v for q,v in zip(row,rows[j])]
    return [rows[j][-1] for j in range(len(cols))]

def direct(eps,w):
    # Reconstruct each parity-sector matrix, average the swap and S*K,
    # then compare with the projected product. No Pauli-coordinate
    # twirl or formula for its action is used here.
    witness=rho(*(R(F(0),F(-1,3)),)*3)
    matrices=[image(*data) for data in seeds[eps]]
    def entry(u,v):
        x=u^v
        return sum((tab[x+4*b]*mass*(o,i,-o,-i)[wt(x&b)]*
                    (o if wt(b&v)%2==0 else -o)
                    for tab,mass in zip(matrices,w) for b in range(4)),z)
    def idx(u):
        return u+4*((wt(u)+int(eps<0))%2)
    for u in range(4):
        for v in range(4):
            f=entry(u,v)+entry(swap(u),swap(v))
            r,s=idx(u),idx(v)
            g=f+f.conj()*(o,i,-o,-i)[(wt(r)-wt(s))%4]
            a,b,c=[2*((r>>j)&1)+((s>>j)&1) for j in range(3)]
            assert g==R(F(4))*T[a]*T[b]*witness[c]

def check(eps):
    cols=[twirl(image(*data),eps) for data in seeds[eps]]
    rhs=target(eps)
    w=solve(cols,rhs)
    assert all(u.positive() for u in w)
    for i in range(16):
        assert sum((u*v[i] for u,v in zip(w,cols)),z)==rhs[i]
    direct(eps,w)
    print('Parity',eps,'verified all 16 coefficients and all matrix entries. Weights (a,b) for a+b sqrt(7):')
    for v in w:print(v.a,v.b)

if __name__=='__main__':
    for eps in (1,-1):check(eps)
