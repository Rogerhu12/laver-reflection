import LTF.TOP3.SchemaClosure

/-! T3-R. The actual replacement matrix forces a set containing
exactly the range of every single-valued instance on a bottom set.
All quantified variables, including the uniqueness test, use the
binder positions in ZFHelpers. -/
namespace LTF.TOP3.High.Schema
open LTF.A.Model LTF.H6
open LTF.B (Fm ZAx)
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (bindBelow close span above exF andF)
open LTF.TOP3.Signs (Base Env beta)
variable {M : Type} [Ops M] [IsPA M] {p : Fm}


def At (p : Fm) (η : Env M) (x y : Base M) :=
  Fm.Holds rel (setAt (setAt η 0 x) 1 y) p

private theorem freeSmall {j : Nat} (h : p.free j = true) : j < span p := by
  apply Nat.lt_of_not_ge
  intro hi
  rw [above hi] at h
  contradiction

private theorem unique (θ : Env M) (x y : Base M) (f : At p θ x y)
    (u : ∀ z, At p θ x z → z = y) :
    Fm.Holds rel (setAt θ 0 x) (B.ZFHelpers.uniqueOutput p) := by
  let t := span p + 4
  let η := setAt (setAt θ 0 x) 1 y
  rw [B.ZFHelpers.uniqueOutput,exH]
  refine ⟨y,(andH ..).mpr ⟨f,(exH ..).mpr ⟨y,(andH ..).mpr ⟨?_,?_⟩⟩⟩⟩
  · change Fm.Holds rel (setAt η t y) (.eq t 1)
    have ne : 1 ≠ t := by unfold t; omega
    simp [Fm.Holds,η,setAt,ne]
  · change Fm.Holds rel (setAt η t y) (.all 1 (.imp p (.eq 1 t)))
    rw [Fm.Holds]
    intro z
    rw [Fm.Holds]
    intro g
    have same : At p θ x z := by
      refine (Fm.holds_congr p ?_).mp g
      intro j hj
      have lo := freeSmall hj
      have ne : j ≠ t := by unfold t; omega
      by_cases eq : j = 1 <;> simp [η,setAt,ne,eq]
    have nt : t ≠ 1 := by unfold t; omega
    simpa only [Fm.Holds,setAt,nt,↓reduceIte] using u z same

theorem replacement (h : Pieces.Good (num (ZAx.repl p).form.code : M))
    (η : Env M) (A : Base M)
    (total : ∀ x : Base M, rel x A → ∃ y, At p η x y ∧ ∀ z, At p η x z → z = y) :
    ∃ B : Base M, ∀ y : Base M, rel y B ↔ ∃ x, rel x A ∧ At p η x y := by
  have g := unclose (p := B.ZFHelpers.replacement p) h η
  let a := span p + 2
  let b := a + 1
  let θ := setAt η a A
  have na : a ≠ 0 := by unfold a; omega
  have ma : a ≠ 1 := by unfold a; omega
  have mb : b ≠ 1 := by unfold b a; omega
  have neq : a ≠ b := by unfold b; omega
  have eq (x y : Base M) : At p η x y ↔ At p θ x y := by
    apply Fm.holds_congr
    intro j hj
    have lo := freeSmall hj
    have ne : j ≠ a := by unfold a; omega
    simp [θ,setAt,ne]
  have ok : Fm.Holds rel θ (.all 0 (.imp (.mem 0 a) (B.ZFHelpers.uniqueOutput p))) := by
    rw [Fm.Holds]
    intro x
    rw [Fm.Holds]
    intro hx
    have ax : rel x A := by simpa only [Fm.Holds,setAt,θ,na,↓reduceIte] using hx
    obtain ⟨y,f,u⟩ := total x ax
    exact unique θ x y ((eq x y).mp f) (fun z k => u z ((eq x z).mpr k))
  rw [B.ZFHelpers.replacement,Fm.Holds] at g
  have result := g A
  rw [Fm.Holds] at result
  obtain ⟨Y,hy⟩ := (exH ..).mp (result ok)
  rw [Fm.Holds] at hy
  refine ⟨Y,fun y => ?_⟩
  have body := (B.holds_iffF ..).mp (hy y)
  rw [exH] at body
  let ρ := setAt (setAt θ b Y) 1 y
  change Fm.Holds rel ρ (.mem 1 b) ↔
    ∃ x, Fm.Holds rel (setAt ρ 0 x) (andF (.mem 0 a) p) at body
  have memY : Fm.Holds rel ρ (.mem 1 b) ↔ rel y Y := by simp [Fm.Holds,ρ,setAt,mb]
  refine (memY.symm.trans body).trans (exists_congr fun x => ?_)
  rw [andH]
  apply and_congr
  · simp [Fm.Holds,ρ,θ,setAt,na,ma,neq]
  · apply Fm.holds_congr
    intro j hj
    have lo := freeSmall hj
    have nx : j ≠ a := by unfold a; omega
    have ny : j ≠ b := by unfold b a; omega
    by_cases j0 : j = 0
    · simp [setAt,ρ,j0]
    simp [ρ,θ,setAt,j0,nx,ny]

#print axioms replacement
end LTF.TOP3.High.Schema
