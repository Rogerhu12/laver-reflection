import LTF.TOP3.RelativeLevels
import LTF.TOP3.ActivationBase
import LTF.TOP3.NameExt

/-! An index bounds both grades independently. The bottom comparison
is literal. At every successor the two sets are compared by the
memberships from the preceding comparison, including when their
grades differ. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

def Gate (g : M → M) (i x y : M) :=
  le (g x) i ∧ le (g y) i ∧ (g x = num 0 → g y = num 0 → x = y)

structure Tower (L : Series T h H l) (R : Rows P raw) (g : M → M) (m : M) where
  pos : lt (num 0) h
  grades : Grades P raw g m
  original : Original P raw g
  high : lt (add m m) H
  level : ∀ i : M, Relation P (add i i)
  base : ∀ {C x y}, Seen L (add (num 0) (num 0)) C →
    P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    ((level (num 0)).holds (x,y) C ↔ Gate g (num 0) x y)
  next : ∀ {i C x y}, le (S i) m → Seen L (add (S i) (S i)) C →
    P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    ((level (S i)).holds (x,y) C ↔
      Gate g (S i) x y ∧ (same (through R (level i))).holds (x,y) C)

namespace Tower
variable (J : Tower L R g m)

abbrev mem (J : Tower L R g m) (i : M) := through R (J.level i)

theorem low (J : Tower L R g m) (d : le i m) :
    le (add i i) H := le_trans (twiceLe d) (le_of_lt J.high)

theorem enough (J : Tower L R g m) (d : le (S i) m) :
    le (S (S (add i i))) H := by rw [← twiceStep]; exact J.low d

theorem gate (J : Tower L R g m) (d : le i m) (s : Seen L (add i i) C)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (p : (J.level i).holds (x,y) C) : Gate g i x y := by
  rcases zero_or_succ i with rfl|⟨k,rfl⟩
  · exact (J.base s a b).mp p
  exact ((J.next d s a b).mp p).1

theorem refl (J : Tower L R g m) (d : le i m) (seen : Seen L (add i i) C)
    (f : Front s h H C) (a : P.ok (C (num 0)) x) (q : le (g x) i) :
    (J.level i).holds (x,x) C := by
  have k : Gate g i x x := ⟨q,q,fun _ _ => rfl⟩
  rcases zero_or_succ i with rfl|⟨r,rfl⟩
  · exact (J.base seen a a).mpr k
  exact (J.next d seen a a).mpr ⟨k,sameRefl (J.mem r) (f.cut (J.enough d)) a⟩

theorem symm (J : Tower L R g m) (d : le i m) (s : Seen L (add i i) C)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (p : (J.level i).holds (x,y) C) : (J.level i).holds (y,x) C := by
  obtain ⟨l,t,q⟩ := J.gate d s a b p
  have k : Gate g i y x := ⟨t,l,fun v w => (q w v).symm⟩
  rcases zero_or_succ i with rfl|⟨r,rfl⟩
  · exact (J.base s b a).mpr k
  exact (J.next d s b a).mpr ⟨k,sameSymm (J.mem r) ((J.next d s a b).mp p).2⟩

theorem lowerMember (J : Tower L R g m) (b : P.ok u y) (k : le (g y) (S i))
    (p : raw u x y) : le (g x) i := by
  rcases zero_le (g y) with t|t
  · exact lt_succ.mp (lt_of_lt_of_le (J.grades.down b p t) k)
  rw [J.grades.base b p t.symm]
  exact zero_le _

theorem hit (J : Tower L R g m) (d : le i m) (e : Trace L n C D)
    (b : P.ok (C (num 0)) y) (k : le (g y) (S i))
    (p : raw (C (num 0)) x y) : (J.mem i).holds (x,y) C :=
  ⟨x,p,J.refl d (e.starts (J.low d)) e.start (R.member b p) (J.lowerMember b k p)⟩

#print axioms hit
end Tower
end LTF.TOP3.Command.Relative
