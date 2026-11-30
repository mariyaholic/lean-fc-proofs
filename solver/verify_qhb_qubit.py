#!/usr/bin/env python3
"""Check the arithmetic in Zhang--Chen arXiv:2606.15558v1, S7--S8.

The tables are read directly from certificate_tables.tex. Polynomial
identities use sparse integer arithmetic; finite checks use exact integers.
"""
from fractions import Fraction
from math import comb
from pathlib import Path
import argparse
import ast
import re

ROOT = Path(__file__).resolve().parents[1]
def parse_tables(tex_dir):
    source = (tex_dir / 'certificate_tables.tex').read_text()
    sections = re.split(r'\\subsubsection\*', source)[1:]
    tables = {}
    for section in sections:
        name = re.search(r'Coefficient vectors for \$(P_\d)\$', section)
        if not name: continue
        rows = re.findall(r'\$i=(\d+):\\quad \((.*?)\)\$', section)
        indices = [int(i) for i, _ in rows]
        if indices != list(range(len(rows))) or not rows:
            raise ValueError('Missing or out-of-order coefficient rows')
        key = name.group(1).replace('_', '')
        if key in tables: raise ValueError(f'Duplicate table {key}')
        tables[key] = [[int(n) for n in values.replace(r'\allowbreak', '').split(',')]
                       for _, values in rows]
    if set(tables) != {'P2', 'P3', 'P4'}: raise ValueError('Expected tables P2, P3, P4')
    return tables

class P(dict):
    def __add__(a, b):
        if isinstance(b, int): b = P({(0, 0): b})
        c = P(a)
        for k,v in b.items(): c[k] = c.get(k,0)+v
        return P({k:v for k,v in c.items() if v})
    __radd__ = __add__
    def __neg__(a): return P({k:-v for k,v in a.items()})
    def __sub__(a,b): return a + -as_poly(b)
    def __rsub__(a,b): return as_poly(b) + -a
    def __mul__(a,b):
        b=as_poly(b); c=P()
        for (i,j),v in a.items():
            for (k,l),w in b.items(): c[i+k,j+l]=c.get((i+k,j+l),0)+v*w
        return P({k:v for k,v in c.items() if v})
    __rmul__=__mul__
    def __pow__(a,n):
        z=as_poly(1)
        for _ in range(n): z=z*a
        return z

def as_poly(a): return a if isinstance(a,P) else P({(0,0):a})
def from_rows(rows): return P({(i,j):v for i,row in enumerate(rows) for j,v in enumerate(row) if v})
def require_equal(label,a,b):
    d=a-b
    if d:
        for k in sorted(d)[:10]: print(f'{label}: coefficient x^{k[0]} y^{k[1]} differs by {d[k]}')
        raise AssertionError(f'{label}: {len(d)} differing coefficients')
    print(f'{label}: exact equality')

def verify_certificates(tex_dir):
    tables=parse_tables(tex_dir)
    for name,rows in tables.items():
        assert all(v>0 for row in rows for v in row)
        print(f'{name}: {sum(map(len,rows))} strictly positive recorded coefficients')
    x=P({(1,0):1}); y=P({(0,1):1})
    p1=from_rows([[398961,225552,46960,4272,144],[410400,176028,24676,1128],[157314,45600,3244],[26556,3900],[1665]])
    for k,l in [(2,4),(3,7)]:
        z=x+y+k+l; r=x+k; s=y+l
        tn=(9*z-5*s-1)**2; td=4*z*(8*z-5*s-1)
        an=3*(r+2*z-1)*(2*r+6*z-3); ad=(r+6*z-3)**2
        if k==2:
            d1=4*z*(7*x+6*y+35)**2*(8*x+3*y+27)
            require_equal('S56--S57',p1*td*ad,d1*(tn*ad-an*td))
            p2=from_rows(tables['P2'])
            expected=p1**2*(5*x+4*y+24)*(7*x+6*y+39)**4 - 864*r*(r+4*z)**2*(r+2*z-1)**2*z**2*(7*x+6*y+35)**4*(8*x+3*y+27)**2
            require_equal('S58--S59 (P2)',p2,expected)
        else:
            hn=9*(4*z+r-1)*(2*z+r-1); hd=(6*z+r-1)**2
            d3=4*(y+8)*z*(7*x+6*y+60)**2*(7*x+6*y+62)**2*(8*x+3*y+44)
            p3=from_rows(tables['P3'])
            require_equal('S62 (P3)',p3*td*ad*hd*(s+1),d3*(tn*ad*hd*(s+1)-an*td*hd*(s+1)-hn*td*ad))
            p4=from_rows(tables['P4'])
            expected=p3**2*(5*x+4*y+41)*(7*x+6*y+64)**4 - 216*r*(r+4*z)**2*(r+2*z-1)**2*(y+8)**2*z**2*(7*x+6*y+60)**4*(7*x+6*y+62)**4*(8*x+3*y+44)**2
            require_equal('S63--S64 (P4)',p4,expected)
    return tables


def verify_lean_tables(tables):
    source=(ROOT/'lean/qhb-qubit-certify/QhbQubitCertify/PolyCert.lean').read_text()
    x=P({(1,0):1}); y=P({(0,1):1})
    def expression(n):
        if isinstance(n,ast.Constant) and type(n.value)==int: return as_poly(n.value)
        if isinstance(n,ast.Name) and n.id in ('x','y'): return {'x':x,'y':y}[n.id]
        if isinstance(n,ast.BinOp) and isinstance(n.op,(ast.Add,ast.Mult)):
            a,b=expression(n.left),expression(n.right)
            return a+b if isinstance(n.op,ast.Add) else a*b
        raise ValueError('Unexpected Lean polynomial syntax')
    for name,rows in tables.items():
        match=re.search(r'^def '+name.lower()+r' \(x y : Nat\) : Nat := (.+)$',source,re.M)
        if not match: raise ValueError(f'Missing Lean definition {name}')
        body = match.group(1).strip()
        reflected = re.fullmatch(r'beval\s+x\s+y\s+(\w+)', body)
        if reflected:
            symbol = reflected.group(1)
            definition = re.search(r'^def ' + re.escape(symbol) + r' : BPoly := (\[.*?\])\s*(?=^\S|\Z)',
                                   source, re.M | re.S)
            if not definition:
                raise ValueError(f'Missing Lean coefficient table {symbol}')
            coefficients = ast.literal_eval(definition.group(1))
            if not isinstance(coefficients, list) or not all(
                isinstance(row, list) and all(type(c) is int and c >= 0 for c in row)
                for row in coefficients
            ):
                raise ValueError(f'Expected rows of natural coefficients in {symbol}')
            polynomial = from_rows(coefficients)
        else:
            polynomial = expression(ast.parse(body, mode='eval').body)
        require_equal(f'Lean {name} versus paper', polynomial, from_rows(rows))

class Rat:
    def __init__(self,n,d=1): self.n,self.d=as_poly(n),as_poly(d)
    def __add__(a,b):
        b=as_rat(b); return Rat(a.n*b.d+b.n*a.d,a.d*b.d)
    __radd__=__add__
    def __neg__(a): return Rat(-a.n,a.d)
    def __sub__(a,b): return a+-as_rat(b)
    def __rsub__(a,b): return as_rat(b)+-a
    def __mul__(a,b):
        b=as_rat(b); return Rat(a.n*b.n,a.d*b.d)
    __rmul__=__mul__
    def __truediv__(a,b):
        b=as_rat(b); return Rat(a.n*b.d,a.d*b.n)
    def __rtruediv__(a,b): return as_rat(b)/a
    def __pow__(a,n): return Rat(a.n**n,a.d**n)
def as_rat(a): return a if isinstance(a,Rat) else Rat(a)
def same_rat(label,a,b):
    a,b=as_rat(a),as_rat(b)
    require_equal(label,a.n*b.d,b.n*a.d)
def T(t,s): return (18*t-5*s-1)**2/(8*t*(16*t-5*s-1))

def small_symbolic():
    x=Rat(P({(1,0):1}))
    for s,offset,num,den in [
        (2,1,[729,6075,21526,37764,26424],lambda t:8*t*(14*t-5)*(16*t-11)*(17*t-8)),
        (3,2,[3456,15024,23828,16032,3897],lambda t:32*t*(t-1)*(7*t-2)*(47*t-22)),
        (5,5,[99097600,131509536,69931704,18612008,2477928,131979],lambda t:20*t*(5*t-3)*(7*t-3)*(8*t-13)*(53*t-51))]:
        t=x+offset
        a=(t-(3 if s==5 else offset))/(3*(5*t-(3 if s==5 else 2)))
        f=({2:lambda: (1+3*a)*(1+7*a)/((1-a)*(1+2*a)),
            3:lambda: (1+3*a)*(18+46*a)/((1-a)*(12+8*a)),
            5:lambda: (1+3*a)*(80+490*a+454*a**2)/((1-a)*(60+160*a))}[s])()
        same_rat(f'S{ {2:69,3:73,5:77}[s] }',T(t,s)-f,sum(c*x**i for i,c in enumerate(num))/den(t))
    t=x+2
    same_rat('S79',T(t,2*t-1)-(t+1)/t,(t*t-t-1)/(t*(3*t+2)))
    num=sum(c*x**i for i,c in enumerate([6091,17783,18951,8801,1510]))
    same_rat('S83',1-9*t*(3*t-1)**2*(11*t-3)/(7*t-3)**4,num/(7*x+11)**4)
    print('S69, S73, S77, S79, S83: numerators have positive coefficients on the stated domains')

def w(n,k): return comb(n,k)*3**k if 0<=k<=n else 0
def vol(n,k): return sum(w(n,j) for j in range(max(0,k+1)))
def ci(t,s):
    n=6*t-1; r=2*t-s; N=n-1-s
    c=sum(comb(s,a)*2**a*(1 if d==0 else 2)*comb(s-a,(s-a-d)//2)*vol(N+1,(r-a-d)//2)
          for a in range(min(s,r)+1) for d in range(min(s-a,r-a)+1) if (s-a-d)%2==0)
    i=sum(comb(s,a)*2**a*comb(s-a,(s-a)//2)*w(N,(r-a)//2)
          for a in range(min(s,r)+1) if (a-s)%2==0)
    return c,i

def lloyd(n,t,s):
    return sum((-1)**j * 3**(k-j)*comb(s,j)*comb(n-s,k-j)
               for k in range(t+1) for j in range(k+1) if j<=s and k-j<=n-s)

def finite_checks():
    for t in range(1,16):
        n=6*t-1
        for s in range(1,2*t+1):
            c,i=ci(t,s); L=lloyd(n,t,s)
            assert L>0 and vol(n,t)*c<L**2, (t,s)
            if s==2:
                assert c==2*vol(6*t-3,t-1)+14*vol(6*t-3,t-2)
                assert i==2*w(6*t-4,t-1)+4*w(6*t-4,t-2)
            if s==3:
                assert c==18*vol(6*t-4,t-2)+46*vol(6*t-4,t-3)
                assert i==12*w(6*t-5,t-2)+8*w(6*t-5,t-3)
            if s==5:
                assert c==80*vol(6*t-6,t-3)+490*vol(6*t-6,t-4)+454*vol(6*t-6,t-5)
                assert i==60*w(6*t-7,t-3)+160*w(6*t-7,t-4)+32*w(6*t-7,t-5)
            if s==2*t-1 and t>=2: assert Fraction(c,i)==Fraction(t+1,t)
    assert Fraction(*ci(3,5))==Fraction(4,3)
    assert Fraction(*ci(4,5))==Fraction(489,322)
    for s,expected in [(1,Fraction(4,9)),(2,Fraction(1,2))]:
        assert Fraction(vol(5,1)*ci(1,s)[0],lloyd(5,1,s)**2)==expected
    print('S66--S67, S70--S71, S74--S75, S78 and S8: checked exact cases t=1..15; specified t=1, 3, 4 values agree')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--tex-dir', type=Path, default=Path('/tmp/arxiv-2606.15558'), help='directory containing the paper TeX sources')
    args=parser.parse_args()
    tables=verify_certificates(args.tex_dir)
    verify_lean_tables(tables)
    small_symbolic()
    finite_checks()
