import LTF.TOP3.NameMinLaw

/-! T3-R. The original foundation line has uniform cost eight
in the name interpretation. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}


def regCode (i j k r : M) :=
  quant i (arrow (opposite (quant r (opposite (holds r i)))) (foundMin i j k))

private theorem regLabel :
    (num B.ZAx.foundation.form.code : M) = regCode (num 0) (num 1) (num 2) (num 7) := by
  simp only [B.ZAx.form,B.ZFHelpers.exF,B.ZFHelpers.andF,B.emptyAt,B.Fm.code,
    B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f


theorem regularity (hc : lt (num B.ZAx.foundation.form.code) d) :
    LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) (num 8) (num B.ZAx.foundation.form.code) := by
  rw [regLabel] at hc ⊢
  unfold regCode at hc ⊢
  apply f.validAll (k := 7) hc
  apply validAt
  intro w z step
  obtain ⟨u,m,t⟩ := Frame.parts (i := 6) (j := 1) step
  obtain ⟨x,a⟩ := get w (varLow hc)
  have b := subLow hc
  by_cases e : ∃ y, mem y x
  · exact (f.imp b).right t (minimalYes g hd f (argR b) a e m)
  have eq : x = ord (num 0) (num 0) :=
    H6.Names.extensional a.ok.2.real (H6.Names.finite_dom _ _) fun y =>
      iff_of_false (fun q => e ⟨y,q⟩) (H6.Names.zeroEmpty _)
  subst x
  have ne : (num 0 : M) ≠ num 7 := fun e => (show (0 : Nat) ≠ 7 by decide) (num_inj.mp e)
  obtain ⟨q,r,l⟩ := Frame.parts (i := 1) (j := 5) m
  obtain ⟨v',r',l'⟩ := Frame.parts (i := 1) (j := 4) l
  have yes := emptyYes g hd f (insideNeg (argL b)) ne a r
  have no := f.double (argL b) r' yes
  exact (f.imp b).left t ((signs L p v hd _).neg.stable l' no)

#print axioms regularity
end LTF.TOP3.Command.Names
