import LTF.C.Alignment

/-! Reverse the two successor tests. This permits a direct derivation
starting with the embedding at slot 0. No change of variables in either
large unary formula is required. -/
namespace LTF.C.Statement
open Hilbert Hilbert.Formula

/-- The innermost 0 holds the threshold. The outer 0 in backwards
holds its second successor. -/
def lower (q : Formula) :=
  all 0 (imp inductiveAtZero (imp (successor 0 1) q))

def backwards (q : Formula) := all 1 (imp (successor 1 0) (lower q))

private def reverseOne (E q : Formula) :
    Tree (imp (specializes E (backwards q)) (imp (neg (lower q))
      (all 0 (imp (successor 1 0) (neg E))))) := by
  let Γ := [neg (lower q),specializes E (backwards q)]
  have n : Seq Γ (neg (lower q)) := Seq.top
  have a : Seq Γ (specializes E (backwards q)) := Seq.top.weak
  have h : Seq (E::successor 1 0::Γ) (backwards q) :=
    a.spec.weak.weak.mp Seq.top
  have d := Seq.deny (h.spec.mp Seq.top.weak) n.weak.weak
  exact (Seq.gen 0 d.intro (by simp [Fresh,Γ,lower,specializes,occurs])).intro.intro.proof

def reverseTwo {E q S : Formula} (e : E.occurs 1 = false) (tq : q.occurs 1 = false)
    (s : S.occurs 1 = false) :
    Tree (imp (specializes E (backwards q))
      (imp (outputStep q S) (contract E S))) := by
  let premise := specializes E (backwards q)
  let Δ := [neg S,neg (denial E),inductiveAtZero,outputStep q S,premise]
  have a : Seq Δ premise := Seq.top.weak.weak.weak.weak
  have b : Seq Δ (outputStep q S) := Seq.top.weak.weak.weak
  have n : Seq Δ inductiveAtZero := Seq.top.weak.weak
  have h : Seq Δ (neg (denial E)) := Seq.top.weak
  have z : Seq Δ (neg S) := Seq.top
  have avoid : Seq (successor 0 1::Δ) (neg (lower q)) := by
    have t : Seq (lower q::successor 0 1::Δ) (lower q) := Seq.top
    exact Seq.deny ((b.spec.mp n).weak.weak.mp ((t.spec.mp n.weak.weak).mp Seq.top.weak))
      z.weak.weak
  have f : Fresh 1 Δ := by
    simp [Fresh,Δ,s,premise,specializes,backwards,denial,inductiveAtZero,successor,
      Formula.iff,conj,occurs,e,outputStep,tq]
  have g : Fresh 0 [outputStep q S,premise] := by
    simp [Fresh,premise,outputStep,specializes,occurs]
  have d : Seq Δ (denial E) :=
    Seq.gen 1 (Seq.intro (((Seq.mp.liftTree (reverseOne E q)).mp a.weak).mp avoid)) f
  exact (Seq.gen 0 (Seq.raa d h).intro.intro g).intro.intro.proof

end LTF.C.Statement
