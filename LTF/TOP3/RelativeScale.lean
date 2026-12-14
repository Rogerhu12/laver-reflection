import LTF.TOP3.RelativeLevels
import LTF.TOP3.RelativeMiss

/-! Comparisons at an internal index retain every preceding test.
The index bounds the observations, without imposing any condition
on the ranks of the two objects being compared. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

theorem Seen.front (f : Seen L r C) (k : le r H) : Front s h r C := by
  obtain ⟨i,j,b,w,rfl,q⟩ := f
  exact ((L.front i b).cut k).map q

theorem Seen.cut (f : Seen L r C) (k : le r H) (d : le n r) : Seen L n C := by
  have q := (f.front k).bound d
  obtain ⟨i,j,b,w,e,_⟩ := f
  exact ⟨i,j,b,w,e,q⟩

theorem Seen.map (f : Seen L r C) (w : Row T h j) (k : lt (T.action j (C r)) s) :
    Seen L r (image T j C) := by
  obtain ⟨i,p,b,q,rfl,_⟩ := f
  obtain ⟨z,l⟩ := compose T j p
  exact ⟨i,z,b,l.row w q,(l.image_eq _).symm,k⟩

def spanSize (i : M) := S (add i i)

theorem spanLe (d : le i k) : le (spanSize i) (spanSize k) := by
  rcases twiceLe d with q|q
  · exact le_of_lt (succ_lt_succ q)
  exact .inr (congrArg S q)

theorem spanZero : spanSize (num 0 : M) = S (num 0) := by
  rw [spanSize,add_zero]

theorem spanStart (i : M) : le (S (num 0)) (spanSize i) := by
  rw [← spanZero]
  exact spanLe (zero_le _)

theorem spanSucc (i : M) : spanSize (S i) = S (S (spanSize i)) := by
  unfold spanSize
  rw [twiceStep]

theorem spanStep (q : lt i k) : le (S (S (spanSize i))) (spanSize k) := by
  rw [← spanSucc]
  exact spanLe (succ_le_of_lt q)

structure Scale (L : Series T h H l) (R : Rows P raw) (A : Look P raw) (m : M) where
  high : lt (spanSize m) H
  level : ∀ i, Relation P (spanSize i)
  law : ∀ {i C x y}, le i m → Seen L (spanSize i) C →
    P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    ((level i).holds (x,y) C ↔ A.initial.holds (x,y) C ∧
      ∀ k, lt k i → (same (through R (level k))).holds (x,y) C)

namespace Scale
variable (J : Scale L R A m)

abbrev mem (J : Scale L R A m) (i : M) := through R (J.level i)

theorem low (J : Scale L R A m) (h : le i m) : le (spanSize i) H :=
  le_trans (spanLe h) (le_of_lt J.high)

theorem start (J : Scale L R A m) : le (S (num 0)) H :=
  le_trans (spanStart _) (le_of_lt J.high)

theorem refl (J : Scale L R A m) (q : le i m)
    (f : Seen L (spanSize i) C) (a : P.ok (C (num 0)) x) :
    (J.level i).holds (x,x) C := by
  have g := f.front (J.low q)
  exact (J.law q f a a).mpr
    ⟨A.refl (g.cut (spanStart _)) a,fun k h => sameRefl (J.mem k) (g.cut (spanStep h)) a⟩

theorem symm (J : Scale L R A m) (q : le i m)
    (f : Seen L (spanSize i) C) (a : P.ok (C (num 0)) x)
    (b : P.ok (C (num 0)) y) (p : (J.level i).holds (x,y) C) :
    (J.level i).holds (y,x) C := by
  obtain ⟨r,t⟩ := (J.law q f a b).mp p
  exact (J.law q f b a).mpr ⟨A.symm r,fun k h => sameSymm (J.mem k) (t k h)⟩

theorem restrict (J : Scale L R A m) (q : le i m) (l : le k i)
    (f : Seen L (spanSize i) C) (a : P.ok (C (num 0)) x)
    (b : P.ok (C (num 0)) y) (p : (J.level i).holds (x,y) C) :
    (J.level k).holds (x,y) C := by
  obtain ⟨r,t⟩ := (J.law q f a b).mp p
  exact (J.law (le_trans l q) (f.cut (J.low q) (spanLe l)) a b).mpr
    ⟨r,fun j h => t j (lt_of_lt_of_le h l)⟩

#print axioms restrict
end Scale
end LTF.TOP3.Command.Relative
