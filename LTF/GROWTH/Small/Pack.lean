import LTF.GROWTH.Small.Factor

/-! Reading a row after inserting t low bits. The offset v counts
backwards from the right endpoint of the block. In particular, the
last block is anchored at zero modulo the table size. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

def Offset (t i u v : M) := lt v (P t) ∧ add i v = mul (P t) u

theorem hasOffset (t i : M) : ∃ u v, Offset t i u v := by
  obtain ⟨q,r,hr,h⟩ := divide i (P t) (two_pow_pos _)
  rcases zero_le r with a|a
  · obtain ⟨v,e⟩ := difference (le_of_lt hr)
    refine ⟨S q,v,by rw [e]; exact lt_add_of_pos_left a _,?_⟩
    rw [h,mul_succ,add_comm r,add_assoc,← e]
  exact ⟨q,num 0,two_pow_pos _,by rw [add_zero,h,← a,zero_add]⟩

theorem Offset.unique (h : Offset t i u v) (g : Offset t i x y) : u = x ∧ v = y := by
  have eq : cut t (add v i) = cut t (add y i) := by
    rw [add_comm v,add_comm y,h.2,g.2,(cutZero ..).mpr ⟨u,rfl⟩,(cutZero ..).mpr ⟨x,rfl⟩]
  have vy := cutCancel eq
  rw [smallCut h.1,smallCut g.1] at vy
  exact ⟨mul_left_cancel (two_pow_pos t) (h.2.symm.trans ((congrArg (add i) vy).trans g.2)),vy⟩

def Filled (l t a i y : M) :=
  lt y (P l) ∧ ∀ u v, Offset t i u v → cut l (add y v) = ev C l a u

theorem filledExists (l t a i : M) : ∃ y, Filled C l t a i y := by
  obtain ⟨u,v,h⟩ := hasOffset t i
  obtain ⟨z,eq⟩ := difference (le_of_lt (cutBound l v))
  let w := ev C l a u
  refine ⟨_,cutBound l (add w z),?_⟩
  intro r j g
  obtain ⟨rfl,rfl⟩ := h.unique g
  rw [cutEqLeft (cutCut (le_refl l) (add w z)) v,
    cutEqRight (cutCut (le_refl l) v).symm (add w z),
    add_assoc,add_comm z,← eq,cutPlus _ _ (powDiv_pow.mpr (le_refl _))]
  exact evSmall ..

noncomputable def pack (l t a i : M) := Classical.choose (filledExists C l t a i)

theorem packRead (l t a i : M) : Filled C l t a i (pack C l t a i) :=
  Classical.choose_spec (filledExists C l t a i)

theorem packEq (h : Offset t i u v) (l a : M) :
    cut l (add (pack C l t a i) v) = ev C l a u :=
  (packRead ..).2 u v h

theorem packBound (l t a i : M) : lt (pack C l t a i) (P l) :=
  (packRead ..).1

theorem packDef (l t a : M) : Definable₂ (fun i y => pack C l t a i = y) := by
  have spec (i y : M) : pack C l t a i = y ↔ Filled C l t a i y := by
    refine ⟨fun e => e ▸ packRead C l t a i,fun g => ?_⟩
    obtain ⟨u,v,h⟩ := hasOffset t i
    have f := cutCancel ((packEq C h l a).trans (g.2 _ _ h).symm)
    rwa [smallCut (packBound ..),smallCut g.1] at f
  simp only [spec,Filled,Offset]
  small_def

#print axioms packDef
end LTF.GROWTH.Small
