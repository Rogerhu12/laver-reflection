import LTF.C.Contract

/-! Syntactic change of the two unary predicates. Expansion of the
embedding test is contravariant and the output test is covariant. -/
namespace LTF.C.Statement
open Hilbert Hilbert.Formula

def specializes (P Q : Formula) := all 0 (imp P Q)
def outputStep (P Q : Formula) := all 0 (imp inductiveAtZero (imp P Q))

/-- Transfer the denial through the two shadowing universal binders.
Slot 1, which holds the intermediate ordinal, must be fresh. -/
def denialRule {E E' : Formula} (h : E.occurs 1 = false) (k : E'.occurs 1 = false) :
    Tree (imp (specializes E' E) (imp (denial E) (denial E'))) := by
  let Δ := [denial E,specializes E' E]
  have f : Fresh 1 Δ := by simp [Fresh,Δ,denial,specializes,occurs,h,k]
  let Γ := [all 0 (imp (successor 1 0) (neg E)),specializes E' E]
  have g : Fresh 0 Γ := by simp [Fresh,Γ,specializes,occurs]
  have t : Seq Γ (all 0 (imp (successor 1 0) (neg E'))) := by
    apply Seq.gen 0 _ g
    apply Seq.intro
    have j : Seq Γ (specializes E' E) := Seq.top.weak
    have d : Seq Γ (all 0 (imp (successor 1 0) (neg E))) := Seq.top
    exact Seq.deny (j.spec.weak.weak.mp Seq.top) (d.spec.weak.mp Seq.top).weak
  have r : Seq Δ (denial E) := Seq.top
  have u : Seq Δ (specializes E' E) := Seq.top.weak
  have v : Seq Δ (denial E') := by
    apply Seq.gen 1 _ f
    apply Seq.intro
    exact ((Seq.mp.liftTree t.intro.intro.proof).mp u.weak).mp (r.spec.weak.mp Seq.top)
  exact v.intro.intro.proof

def adapt {E S E' S' : Formula} (h : E.occurs 1 = false) (k : E'.occurs 1 = false) :
    Tree (imp (specializes E' E) (imp (outputStep S S')
      (imp (contract E S) (contract E' S')))) := by
  let Δ := [contract E S,outputStep S S',specializes E' E]
  have f : Fresh 0 Δ := by simp [Fresh,Δ,contract,specializes,outputStep,occurs]
  have a : Seq Δ (contract E S) := Seq.top
  have b : Seq Δ (outputStep S S') := Seq.top.weak
  have c : Seq Δ (specializes E' E) := Seq.top.weak.weak
  have d := (Seq.mp.liftTree (denialRule h k)).mp c
  have t : Seq Δ (contract E' S') := by
    apply Seq.gen 0 _ f
    apply Seq.intro
    apply Seq.intro
    apply (b.spec.weak.mp Seq.top).weak.mp
    apply (a.spec.weak.mp Seq.top).weak.mp
    exact Seq.deny (d.weak.weak.weak.mp Seq.top) Seq.top.weak
  exact t.intro.intro.intro.proof

end LTF.C.Statement
