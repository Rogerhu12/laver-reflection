import LTF.DESCENT.Assembly

/-! The common action can live upstairs. Its instance is brought
down at the very formula output by the PA program. The index need
not be a standard number. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M α β : Type} [Ops M] [IsPA M] {r : α → α → Prop} {s : β → β → Prop}
  {D : G.Level r} {F : G.Level s} {j : α → β} {A : G.Adj D F j}
  {L : World M D.World} {U : World M F.World}

open LTF.RULES

namespace Dial
variable {a b m c : M}

theorem wellBind (i : Nat) (f : WF a) (g : WF b) : WF (Dial.bind i a b) :=
  wfNegIntro (wfAllIntro _ (wfImpIntro f (wfNegIntro g)))

theorem wellNumbers (m : M) : ∃ p q, State m p q ∧ WF p ∧ WF q := by
  let P := fun n : M => ∃ p q, State n p q ∧ WF p ∧ WF q
  have dp : Definable P := by
    unfold Definable P State WF
    apply dp_ex
    apply dp_ex
    apply dp_and
    · apply app₂ (RawRec.runDef _) (dt_var _) (dt_pair (dt_var _) (dt_var _))
    apply dp_and <;> apply app₂ (RawRec.runDef _) (dt_var _) (dt_const _)
  apply induction_on m dp
  · exact ⟨_,_,initial,wfNumeral _,wfNumeral _⟩
  rintro i ⟨a,b,h,p,q⟩
  exact ⟨_,_,Dial.next h,wellBind _ q (wfNumeral _),wellBind _ p (wfNumeral _)⟩

theorem formed {e : B.Unary} (h : Runs (B.Raw.instanceCode e) m c) : WF c := by
  obtain ⟨p,q,r,w,_⟩ := wellNumbers m
  rw [instanceEq r h]
  exact wellBind _ w (wfNumeral _)

end Dial

theorem Elementary.back {X Y : Type} {l : World M X} {u : World M Y}
    {i : X → Y} (lift : Elementary l u i) {p : M} (w : WF p) (v : u.Valid p) :
    l.Valid p := by
  intro e
  obtain ⟨f,r⟩ := lift.assignments e
  exact (lift.transfer w r).mpr (v f)

namespace Slices
variable (a : Slices A L U)
include a

theorem upperNumbers : U.NumberOps := by
  constructor
  · rw [a.upper]
    exact fun _ _ h => F.extensional h
  · rw [a.upper]
    obtain ⟨x,hx⟩ := a.emptyRow
    exact ⟨A.inc x,(A.empty_iff _).mpr hx⟩
  · rw [a.upper]
    exact fun x => F.insertOne x x

theorem descending {d : M}
    (source : ∀ m, Peak d m → Nonempty (a.upperNumbers.Motion m)) :
    L.Instances d := by
  rcases lastIndex d with none | ⟨m,h⟩
  · intro n c i p row pass
    exact (none n ⟨c,i,p,row,pass⟩).elim
  obtain ⟨step⟩ := source m h
  have put : TOP3.Critical.Adjoin U.mem := by
    rw [a.upper]
    exact F.insertOne
  intro n c i p row pass
  have check := extraProgram pass
  exact a.lift.back (Dial.formed check) (step.valid put (h.2 n ⟨c,i,p,row,pass⟩) check)

end Slices
end LTF.DESCENT
