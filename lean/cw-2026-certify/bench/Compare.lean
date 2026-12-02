module

public import Lean.Elab.Command
public import CwCertify.Certs2026.Cw98_4_1
public import CwCertify.Certs2026.Cw990_10_1
public import CwCertify.Certs2026.Cw381_19_1

@[expose] public section

open CwCertify Lean Elab Command

namespace CwBench

/-- Enumerate all ordered support differences and count their residues in disjoint bit fields. -/
private def differences (n width : Nat) (a b : List Nat) : Nat :=
  (a.map fun i => (b.map fun j => 1 <<< (width * ((n+j-i) % n))).sum).sum

private def sparse (n k : Nat) (p m : List Nat) : Bool :=
  let width := k.log2 + 1
  differences n width p p + differences n width m m ==
    k + differences n width p m + differences n width m p

/- Run one reduction per process. The stress input embeds the weight-361 row in order 990. -/
run_cmd do
  let mode := (← IO.getEnv "CW_METHOD").getD "packed"
  let code := (← IO.getEnv "CW_CASE").getD "381"
  let (n, k, p, m, expected) ← match code with
    | "98" => pure (98, 16, ``pos98_4_1, ``neg98_4_1, true)
    | "381" => pure (381, 361, ``pos381_19_1, ``neg381_19_1, true)
    | "990" => pure (990, 100, ``pos990_10_1, ``neg990_10_1, true)
    | "stress" => pure (990, 361, ``pos381_19_1, ``neg381_19_1, false)
    | _ => throwError "unknown CW_CASE"
  let checker ← match mode with
    | "packed" => pure ``checkCorrelation
    | "sparse" => pure ``sparse
    | "full" => pure ``checkCW
    | _ => throwError "unknown CW_METHOD"
  let e := mkApp4 (mkConst checker) (mkNatLit n) (mkNatLit k) (mkConst p) (mkConst m)
  let env ← getEnv
  let start ← IO.monoNanosNow
  let result := Kernel.whnf env {} e
  match result with
  | .ok b =>
    unless b.isConstOf (if expected then ``Bool.true else ``Bool.false) do
      throwError "unexpected reduction {b}"
  | .error _ => throwError "kernel reduction failed"
  let elapsed := (← IO.monoNanosNow) - start
  logInfo m!"{mode} n={n} k={k} result={expected} kernel_ns={elapsed}"

end CwBench
