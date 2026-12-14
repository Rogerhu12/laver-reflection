import LTF.DESCENT.Initial

/-! The cut itself is inductive. Transfer first gives a successor
inside the cut. Transfer at the *open* graph then identifies that
witness as the full successor upstairs. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M X Y : Type} [Ops M] [IsPA M] {L : World M X} {U : World M Y}

namespace World
variable (w : World M X)

theorem successorExists (e : M) (x : X) :
    w.holds (num (B.ZFHelpers.exF 1 (B.succAt 0 1)).code) (w.put e (num 0) x) ↔
    ∃ y, G.Next w.mem x y := by
  rw [w.standard,w.changeAt,B.holds_exF]
  apply exists_congr
  intro y
  simp [B.holds_succAt,B.Fm.setAt,G.Next,B.IsSucc]

theorem successorGraph (e : M) (x y : X) :
    w.holds (num (B.succAt 0 1).code) (w.put (w.put e (num 0) x) (num 1) y) ↔
    G.Next w.mem x y := by
  rw [w.standard,w.changeAt,w.changeAt,B.holds_succAt]
  simp [B.Fm.setAt,G.Next,B.IsSucc]

end World

namespace Initial
variable (c : Initial L U) (u : Ambient U)
include c u

theorem inductiveRow : G.InductiveSet U.mem c.b := by
  obtain ⟨z,hz⟩ := u.emptyRow
  have old := c.full _ (c.old (L.read (num 1))) z (fun t ht => (hz t ht).elim)
  refine ⟨⟨z,old,hz⟩,?_⟩
  intro t ht
  obtain ⟨x,rfl⟩ := (c.bound t).mp ht
  obtain ⟨f,h⟩ := c.lift.assignments (num 0)
  have rel := h.put (num 0) x
  have up := (U.successorExists f (c.inc x)).mpr (u.numbers.succ _)
  have down := (c.lift.transfer (wfNumeral _) rel).mpr up
  obtain ⟨y,hy⟩ := (L.successorExists _ _).mp down
  refine ⟨c.inc y,c.old y,(U.successorGraph f _ _).mp ?_⟩
  exact (c.lift.transfer (wfNumeral _) (rel.put (num 1) y)).mp
    ((L.successorGraph _ _ _).mpr hy)

theorem infinity : L.Valid (num B.ZAx.infinity.form.code) := by
  apply c.lift.back (wfNumeral _)
  intro f
  apply (U.standard _ f).mpr
  simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_andF,B.holds_emptyAt,
    B.holds_succAt,B.Fm.setAt]
  obtain ⟨⟨z,hz,emp⟩,sc⟩ := c.inductiveRow u
  exact ⟨c.b,⟨z,emp,hz⟩,fun x hx => by
    obtain ⟨y,hy,suc⟩ := sc x hx
    exact ⟨y,suc,hy⟩⟩

end Initial
end LTF.DESCENT
