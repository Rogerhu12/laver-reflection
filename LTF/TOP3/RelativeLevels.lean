import LTF.TOP3.RelativeMember
import LTF.TOP3.HereditaryGrade

/-! At a positive grade the equality test consults the membership
predicate at its predecessor. Lower grades retain their earlier
tests even when more coordinates of the column are available. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X : Type} [Ops M] [IsPA M] {s t h H l n r j x y z a b : M} {T : Table s t}
  {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}

open Heredity (Rows Grades)
variable {m i k : M} {raw : M → M → M → Prop} {g : M → M}
  {R : Rows P raw}

def Seen (L : Series T h H l) (r : M) (C : M → M) :=
  ∃ i j, le i l ∧ Row T h j ∧ C = image T j (L.col i) ∧ lt (C r) s

theorem Trace.starts (e : Trace L n C D) (k : le r H) : Seen L r C := by
  obtain ⟨i,j,w,z,c,_⟩ := e.source
  exact ⟨i,j,le_trans (le_add_right _ _) z,w,c,e.start.bound k⟩

theorem Trace.ends (e : Trace L n C D) (k : le r H) : Seen L r D := by
  obtain ⟨i,j,w,z,_,d⟩ := e.source
  exact ⟨_,j,z,w,d,e.stop.bound k⟩

theorem Trace.split {p q : M} (e : Trace L (add p q) C D)
    (o : P.ok (C (num 0)) x) : ∃ F, Trace L p C F ∧ Trace L q F D := by
  obtain ⟨u,v,t,rfl,rfl,_,_⟩ := e.realize o
  obtain ⟨w,a,b⟩ := Point.split t
  exact ⟨w.col,Trace.ofStep a,Trace.ofStep b⟩

theorem twiceLe (h : le i k) : le (add i i) (add k k) :=
  le_trans (add_le_add_left h i) (add_le_add_right h k)

theorem twiceStep (i : M) : add (S i) (S i) = S (S (add i i)) := by
  rw [add_succ,succ_add]

#print axioms Trace.split
#print axioms twiceStep
end LTF.TOP3.Command.Relative
