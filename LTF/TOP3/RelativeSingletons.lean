import LTF.TOP3.RelativeRenew

/-! At index two the singleton containers of the two empty names
are equal. This covers the explicit pair which the rank-one
comparison of raw rows separates. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Tower
variable (J : Tower L R g m)

theorem twinMiss (J : Tower L R g m) (d : le (one M) m)
    (w : Seen L r C) (f : Front s h (S (add (one M) (one M))) C)
    (t : Twins P raw (C (num 0)) x y a b)
    (l : le (g x) (one M)) (k : le (g y) (one M)) :
    ¬ miss (J.mem (one M)) C a b := by
  rintro ⟨z,o,⟨p,m,e⟩,neg⟩
  have u := f.bound (zero_le _)
  have eq := (t.left.read f.base u t.ax t.aa p).mp m
  subst p
  have t' := le_of_lt (lt_succ_self (add (one M) (one M)))
  have seen : Seen L (add (one M) (one M)) C := by
    obtain ⟨i,j,v,r,h,_⟩ := w
    exact ⟨i,j,v,r,h,f.bound t'⟩
  have front := f.cut t'
  rw [firstRank] at front
  have equal := J.swapVoid d seen front t.ax t.by' o l k t.vx t.vy e
  exact (J.mem (one M)).clash (x := (z,b)) f ⟨o,t.bb⟩
    ⟨y,(t.right.read f.base u t.by' t.bb y).mpr rfl,equal⟩ neg

theorem twinEq (J : Tower L R g m) (d : le (two M) m)
    (e : Trace L n C D) (t : Twins P raw (C (num 0)) x y a b)
    (k : Gate g (two M) a b) : (J.level (two M)).holds (a,b) C := by
  have c := e.starts (J.low d)
  apply (J.next d c t.aa t.bb).mpr
  refine ⟨k,?_⟩
  have u := e.start.bound (zero_le _)
  have l := J.lowerMember t.aa k.1 ((t.left.read e.start.base u t.ax t.aa x).mpr rfl)
  have r := J.lowerMember t.bb k.2.1 ((t.right.read e.start.base u t.by' t.bb y).mpr rfl)
  intro j w o p
  have f := ((e.start.cut (J.enough d)).map o).cut (le_of_lt (lt_succ_self _))
  have v := f.bound (zero_le _)
  have q := t.move w v
  have lx : le (g (P.push j x)) (one M) := by rw [J.grades.stable t.ax w v]; exact l
  have ry : le (g (P.push j y)) (one M) := by rw [J.grades.stable t.by' w v]; exact r
  have low := le_of_lt (lt_of_lt_of_le (lt_succ_self _) d)
  have seen := seenPush c w o
  exact Or.elim p (J.twinMiss low seen f q lx ry)
    (J.twinMiss low seen f
      ⟨q.by',q.ax,q.bb,q.aa,q.vy,q.vx,fun j w m => (q.apart j w m).symm,q.right,q.left⟩ ry lx)

#print axioms twinEq
end Tower
end LTF.TOP3.Command.Relative
