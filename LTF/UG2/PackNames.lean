import LTF.UG2.AppliedFormula
import LTF.UG2.Canonical

/-! Supply candidate names for a finite formula, reusing binders after
their last occurrence. The propositional checks in AppliedFormula and
the kernel-checked alpha conversion in Canonical independently validate
each use of this computation. -/
namespace LTF.UG2.PackNames
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open AppliedFormula (freeNames allowedNames checkedFree checkedNames)
open FixedFormula (params result)

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private def pool := Alphabet.names.filter (fun i => decide (i < 110))

private def available (i : Nat) (p : Formula) (env : List (Nat × Nat)) :=
  let used := env.filter fun a => a.1 != i && p.occurs a.1
  pool.filter fun k => !(used.any fun a => a.2 == k)

private def encode : Formula → (Nat → Nat) → List Nat → List (Nat × Nat) → Formula
  | .eq i j, σ, _, _ => eq (σ i) (σ j)
  | .mem i j, σ, _, _ => mem (σ i) (σ j)
  | .neg p, σ, ns, env => neg (encode p σ ns env)
  | .imp p q, σ, ns, env => imp (encode p σ ns env) (encode q σ ns env)
  | .all i p, σ, ns, env =>
    let vs := if ns.isEmpty then available i p env else ns
    let k := vs.headD 7
    all k (encode p (fun j => if i = j then k else σ j) vs.tail ((i,k)::env))

def pack (p : Formula) (a b c d : Nat) :=
  encode p (fun i => if i = a then 110 else if i = b then 111 else
    if i = c then 112 else if i = d then 113 else i) pool []

def useFour (p : Formula) (l : allowedNames p = true) (k : freeNames p = true) :
    Seq [] (all 610 (all 611 (all 612 (all 613 (all 710 (all 711 (all 712 (all 713
      (all 5 (all 3 (all 4 (imp OpenB.elementary (imp params (result p)))))))))))))) :=
  ⟨.generalize 610 (.generalize 611 (.generalize 612 (.generalize 613
    (.generalize 710 (.generalize 711 (.generalize 712 (.generalize 713
      (.generalize 5 (.generalize 3 (.generalize 4
        (FixedFormula.transfer p (checkedNames p l) (checkedFree p k))))))))))))⟩

def cast {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (hp : p.bound ≤ 1024) (hq : q.bound ≤ 1024)
    (e : Canonical.form id 1024 p = Canonical.form id 1024 q) : Seq Γ q :=
  (Seq.mp.liftTree (Canonical.convertL p q hp hq e)).mp d

def checked {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (hp : p.bound ≤ 1024) (hq : q.bound ≤ 1024)
    (e : Canonical.check 1024 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Canonical.verifiedL p q hp hq e)).mp d

end LTF.UG2.PackNames
