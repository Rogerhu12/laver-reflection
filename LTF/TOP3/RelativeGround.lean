import LTF.TOP3.RelativeTower

/-! Each comparison level retains the literal bottom. In particular,
the old labels in a membership test cannot acquire a different old
representative by projection to a previous comparison. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Tower
variable (J : Tower L R g m)

theorem prior (J : Tower L R g m) (d : le i m) (seen : Seen L (add i i) C)
    (a : Names.Ok s (C (num 0)) x) (b : Names.Ok s (C (num 0)) y)
    (yes : (J.mem i).holds (x,y) C) : H6.Names.mem x y := by
  obtain ⟨z,w,e⟩ := yes
  obtain ⟨o,m⟩ := (J.original.entry b z).mp w
  have h := J.original.first.mpr a
  have l := J.original.first.mpr o
  rwa [(J.gate d seen h.1 l.1 e).2.2 h.2 l.2]

theorem oldDisjoint (J : Tower L R g m) (d : le (S i) m) (e : Trace L n C D)
    (a : Names.Ok s (C (num 0)) x) (b : Names.Ok s (C (num 0)) y)
    (no : ¬ H6.Names.mem x y) : (J.mem i).deny.holds (x,y) C := by
  intro j w u p
  have k := lt_of_lt_of_le (lt_succ_self _) (J.enough d)
  have l := succ_le_of_lt (lt_trans (lt_succ_self _) k)
  have t := (e.start.cut l).map u
  have o := t.bound (zero_le _)
  have seen : Seen L (add i i) (image T j C) := by
    obtain ⟨time,row,bound,rowOk,rfl,_⟩ := e.starts (J.low d)
    obtain ⟨q,c⟩ := compose T j row
    exact ⟨time,q,bound,c.row w rowOk,(c.image_eq _).symm,t.bound (le_of_lt (lt_succ_self _))⟩
  change (J.mem i).holds (P.push j x,P.push j y) (image T j C) at p
  rw [J.original.step a w o,J.original.step b w o] at p
  have l := le_of_lt (lt_of_lt_of_le (lt_succ_self _) d)
  exact no ((Names.respects J.pos a b w o).2.mpr
    (J.prior l seen (Names.action J.pos a w o).2 (Names.action J.pos b w o).2 p))

theorem oldFollow (J : Tower L R g m) (d : le (S i) m) (e : Trace L n C D)
    (a : Names.Ok s (C (num 0)) x) (b : Names.Ok s (C (num 0)) y)
    (c : Names.Ok s (C (num 0)) z)
    (same' : (same (J.mem i)).holds (x,y) C)
    (hit' : H6.Names.mem z x) : H6.Names.mem z y := by
  apply Classical.byContradiction
  intro h
  have t := J.original.first.mpr a
  have k : le (g x) (S i) := by rw [t.2]; exact zero_le _
  have w := J.hit (le_of_lt (lt_of_lt_of_le (lt_succ_self _) d)) e t.1 k
    ((J.original.entry a z).mpr ⟨c,hit'⟩)
  exact noMiss (J.mem i) (e.start.cut (J.enough d)) t.1 (J.original.first.mpr b).1 same'
    ⟨z,(J.original.first.mpr c).1,w,J.oldDisjoint d e c b h⟩

theorem oldPair (J : Tower L R g m) (d : le (S i) m) (e : Trace L (S n) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (x0 : g x = num 0) (y0 : g y = num 0)
    (same' : (same (J.mem i)).holds (x,y) C) : x = y := by
  have f := J.original.first.mp ⟨a,x0⟩
  have q := J.original.first.mp ⟨b,y0⟩
  have t := J.original.first.mp ⟨e.keep a,x0⟩
  have u := J.original.first.mp ⟨e.keep b,y0⟩
  have eq := e.retain (A := same (J.mem i)) (J.enough d) a b same'
  have last : Trace L (num 0) D D := by
    obtain ⟨i,j,r,v,_,z⟩ := e.source
    exact ⟨e.stop,e.stop,add i (S n),j,r,by rw [add_zero]; exact v,z,by rw [add_zero]; exact z⟩
  apply Names.ext f.2 q.2
  intro z o
  have l := succ_le_of_lt (e.forward.before (zero_le _) (zero_le _))
  have ok := show Names.Ok s (D (num 0)) z from ⟨t.1,o.mono l l⟩
  exact ⟨J.oldFollow d last t u ok eq,
    J.oldFollow d last u t ok (sameSymm (J.mem i) eq)⟩

#print axioms oldPair
end Tower
end LTF.TOP3.Command.Relative
