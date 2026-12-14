import LTF.RULES.Live
import LTF.RULES.DistFresh

/-! Joint tables for persistent supports at two fresh-name environments.
The tables retain every old mark, and synchronize all fresh codes
below the same arbitrary internal cutoff. -/
namespace LTF.RULES.Stable
open LTF.A.Model LTF.H6
open Tower (names selector)
open Choice (chart)
variable {M : Type} [Ops M] [IsPA M]
variable {h x e f p s u v cut : M}

theorem synchronized
    (left : Live (names h) (chart selector) p s)
    (right : Live (names h) (chart selector) u v)
    (same : DistFresh.Except x e f) :
    ∃ t w, Free.Compatible p s cut e t ∧ Free.Compatible u v cut f w ∧
      ∀ c, lt c cut → DistFresh.Fresh x c → (bit t c ↔ bit w c) := by
  obtain ⟨B,forward⟩ := DistBounds.later (h := h) (e := e) (f := f) (k := cut) (DistFresh.defined x)
    (fun _ _ fresh _ pos neg => DistFresh.cross fresh.1 fresh.2 same pos neg)
  obtain ⟨K,backward⟩ := DistBounds.later (k := cut) (DistFresh.defined x)
    (fun _ _ fresh _ pos neg => DistFresh.cross fresh.1 fresh.2 same.symm pos neg)
  let b := S (add B K)
  have bigB : lt B b := lt_of_le_of_lt (le_add_right _ _) (lt_succ_self _)
  have bigK : lt K b := lt_of_le_of_lt (le_add_left _ _) (lt_succ_self _)
  obtain ⟨a,d,maskA,keepA⟩ := left b
  obtain ⟨q,r,maskB,keepB⟩ := right b
  obtain ⟨t,w,tableA,tableB,agree⟩ := DistPaired.complete (DistFresh.defined x) cut
    maskA maskB (fun _ fresh => DistFresh.shape fresh)
    (fun _ fresh => DistFresh.underNeg fresh) (fun _ _ fresh => DistFresh.underImp fresh)
    (fun c low fresh leaf => forward b bigB c low fresh leaf a d q r maskA maskB)
    (fun c low fresh leaf => backward b bigK c low fresh leaf q r a d maskB maskA)
  exact ⟨t,w,tableA.pull keepA,tableB.pull keepB,agree⟩

#print axioms synchronized
end LTF.RULES.Stable
