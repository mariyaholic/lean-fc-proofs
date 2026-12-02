module

public import Std

@[expose] public section

namespace Werner3CopyCertify

/-- Matrices are indexed by the three local tensor factors. Entries are exact real rationals. -/
abbrev Index (d : Nat) := Fin d × Fin d × Fin d
abbrev Matrix (d : Nat) := Index d → Index d → Rat

def sumFin (d : Nat) (f : Fin d → Rat) : Rat := ((List.finRange d).map f).sum

def normSq {d : Nat} (c : Matrix d) : Rat :=
  sumFin d fun i => sumFin d fun j => sumFin d fun k =>
  sumFin d fun a => sumFin d fun b => sumFin d fun e =>
    c (i,j,k) (a,b,e) * c (i,j,k) (a,b,e)

def tr1 {d : Nat} (c : Matrix d) (j k b e : Fin d) : Rat :=
  sumFin d fun i => c (i,j,k) (i,b,e)
def tr2 {d : Nat} (c : Matrix d) (i k a e : Fin d) : Rat :=
  sumFin d fun j => c (i,j,k) (a,j,e)
def tr3 {d : Nat} (c : Matrix d) (i j a b : Fin d) : Rat :=
  sumFin d fun k => c (i,j,k) (a,b,k)
def tr12 {d : Nat} (c : Matrix d) (k e : Fin d) : Rat :=
  sumFin d fun i => sumFin d fun j => c (i,j,k) (i,j,e)
def tr13 {d : Nat} (c : Matrix d) (j b : Fin d) : Rat :=
  sumFin d fun i => sumFin d fun k => c (i,j,k) (i,b,k)
def tr23 {d : Nat} (c : Matrix d) (i a : Fin d) : Rat :=
  sumFin d fun j => sumFin d fun k => c (i,j,k) (a,j,k)
def trace {d : Nat} (c : Matrix d) : Rat :=
  sumFin d fun i => sumFin d fun j => sumFin d fun k => c (i,j,k) (i,j,k)

def sq (x : Rat) : Rat := x*x

def t0 {d : Nat} (c : Matrix d) : Rat := normSq c
def t1 {d : Nat} (c : Matrix d) : Rat :=
  (sumFin d fun i => sumFin d fun j => sumFin d fun a => sumFin d fun b => sq (tr1 c i j a b)) +
  (sumFin d fun i => sumFin d fun j => sumFin d fun a => sumFin d fun b => sq (tr2 c i j a b)) +
  (sumFin d fun i => sumFin d fun j => sumFin d fun a => sumFin d fun b => sq (tr3 c i j a b))
def t2 {d : Nat} (c : Matrix d) : Rat :=
  (sumFin d fun i => sumFin d fun j => sq (tr12 c i j)) +
  (sumFin d fun i => sumFin d fun j => sq (tr13 c i j)) +
  (sumFin d fun i => sumFin d fun j => sq (tr23 c i j))
def t3 {d : Nat} (c : Matrix d) : Rat := sq (trace c)

def q {d : Nat} (a : Rat) (c : Matrix d) : Rat :=
  t0 c - a * t1 c + a*a * t2 c - a*a*a * t3 c

def endpoint {d : Nat} (c : Matrix d) : Rat := q (1/2) c
def oneSite {d : Nat} (c : Matrix d) : Rat := t0 c - (1/2) * t3 c
def cutAverage {d : Nat} (c : Matrix d) : Rat :=
  t0 c - (1/6) * (t1 c + t2 c) + (1/4) * t3 c

def curve (a : Rat) : Rat := (1-2*a)*(1-a)*(1-a)

end Werner3CopyCertify

end
