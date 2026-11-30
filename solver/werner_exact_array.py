"""Small exact dense matrices for the staged rational cell-module generator."""
import builtins
import operator
from itertools import product

class Array:
    def __init__(self, shape, data=None):
        self.shape = (shape,) if isinstance(shape,int) else tuple(shape)
        self.a = list(data) if data is not None else [0] * self.size
    @property
    def size(self):
        s = 1
        for n in self.shape: s *= n
        return s
    def ravel(self): return self.a.copy()
    def copy(self): return Array(self.shape,self.a)
    def _indices(self, key):
        if not isinstance(key,tuple): key=(key,)
        key = key+(slice(None),)*(len(self.shape)-len(key))
        dims=[]; shape=[]
        for i,n in zip(key,self.shape):
            if isinstance(i,slice):
                seq=range(n)[i]; dims.append(seq); shape.append(len(seq))
            else: dims.append([range(n)[i]])
        def linear():
            for t in product(*dims):
                k=0
                for n,i in zip(self.shape,t): k=k*n+i
                yield k
        return shape,linear()
    def __getitem__(self,key):
        if isinstance(key,tuple) and len(key)==2 and all(isinstance(k,int) for k in key):
            return self.a[key[0]*self.shape[1]+key[1]]
        if isinstance(key,int) and len(self.shape)==1: return self.a[key]
        sh,idx=self._indices(key)
        return Array(sh,(self.a[k] for k in idx)) if sh else self.a[next(idx)]
    def __setitem__(self,key,v):
        if isinstance(key,tuple) and len(key)==2 and all(isinstance(k,int) for k in key):
            self.a[key[0]*self.shape[1]+key[1]]=v
            return
        if isinstance(key,int) and len(self.shape)==1: self.a[key]=v;return
        sh,idx=self._indices(key)
        if isinstance(v,Array):
            assert tuple(sh)==v.shape
            for k,x in zip(idx,v.a): self.a[k]=x
        else:
            for k in idx:self.a[k]=v
    def __iter__(self): return iter(self.a)
    def _op(self,v,f):
        if isinstance(v,Array):
            assert self.shape==v.shape
            return Array(self.shape,map(f,self.a,v.a))
        return Array(self.shape,(f(x,v) for x in self.a))
    def __add__(self,v): return self._op(v,operator.add)
    __radd__=__add__
    def __ne__(self,v):return self._op(v,operator.ne)
    def __mul__(self,v):return self._op(v,operator.mul)
    __rmul__=__mul__
    def __sub__(self,v):return self._op(v,operator.sub)
    @property
    def T(self):
        n,m=self.shape
        return Array((m,n),(self.a[i*m+j] for j in range(m) for i in range(n)))
    def dot(self,v):
        n,k=self.shape; l,m=v.shape;assert k==l
        return Array((n,m),(sum(self.a[i*k+h]*v.a[h*m+j] for h in range(k)
                            if self.a[i*k+h] and v.a[h*m+j]) for i in range(n) for j in range(m)))
    __matmul__=dot
def zeros(shape,dtype=None):return Array(shape)
def array_equal(a,b):return a.shape==b.shape and a.a==b.a
def any(a):return builtins.any(a.a)
def kron(a,b):
    n,m=a.shape; p,q=b.shape
    return Array((n*p,m*q),(a.a[i*m+j]*b.a[h*q+l] if a.a[i*m+j] and b.a[h*q+l] else 0
                             for i in range(n) for h in range(p) for j in range(m) for l in range(q)))
