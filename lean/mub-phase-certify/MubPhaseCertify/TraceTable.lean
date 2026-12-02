module

public import Lean
public import MubPhaseCertify.FastFourier

@[expose] public section

namespace MubPhaseCertify

open Lean

def cycExpr (x : Cyc) : Expr :=
  mkApp4 (mkConst ``Cyc.mk) (toExpr x.a) (toExpr x.b) (toExpr x.c) (toExpr x.d)

def traceExpr : FourierTrace → MetaM Expr
  | .leaf v => return mkApp (mkConst ``FourierTrace.leaf) (cycExpr v)
  | .node v children => do
    let args ← children.attach.toList.mapM (fun ⟨child, _⟩ => traceExpr child)
    return mkApp2 (mkConst ``FourierTrace.node) (cycExpr v)
      (← Meta.mkArrayLit (mkConst ``FourierTrace) args)

/-- Row a stores the traces for b = a+1, …, m-1. The kernel checks
each generated tree against the phase function in `packedPair`. -/
def traceTableExpr (fs : List Nat) (m : Nat) (p : Nat → Nat → Int) : MetaM Expr := do
  let ty := mkConst ``FourierTrace
  let rows ← (List.range m).mapM fun a => do
    let traces ← (List.range (m-(a+1))).mapM fun i =>
      traceExpr (makeFourierTrace (fun r => root12 (p (a+1+i) r - p a r)) fs 0)
    Meta.mkArrayLit ty traces
  Meta.mkArrayLit (mkApp (mkConst ``Array [0]) ty) rows

end MubPhaseCertify
