import LTF.TOP2.LanguagePowerLink

/-!
# The three parameters retained by a comparison

The first two slots are arbitrary probes. A change to either
of them leaves both copies and their common domain intact.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
open LTF.TOP3.Command.Heredity.Unique (Alt)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}


def watch (g : Graded P raw rank s) (p : Env.Finite P b)
    (c : Chain T h H l X) (d R : M) (room : lt R H) :
    Test (Point.frame c.series (Env.slots (finite g p) d)) where
  holds w := ∃ a z y, Link g p R w.col a z y ∧ Env.At d b w.arg (num 4) a ∧
    Env.At d b w.arg (num 3) z ∧ Env.At d b w.arg (num 2) y
  stable := by
    rintro n w u step ⟨a,z,y,t,h₁,h₂,h₃⟩
    change Point.Step n w u at step
    rw [step.2.1]
    refine ⟨a,z,y,?_,h₁,h₂,h₃⟩
    rcases zero_le n with pos|e
    · exact t.later room (Point.forward step pos)
    rw [← e] at step
    rw [← Point.same step]
    exact t
  cov := by
    rintro w u ⟨j,row,col,arg⟩ ⟨a,z,y,t,h₁,h₂,h₃⟩
    have small := u.front.bound (le_of_lt room)
    have low := u.front.bound (zero_le _)
    rw [col] at small low
    rw [col,arg]
    exact ⟨P.push j a,P.push j z,P.push j y,t.shift row small,
      Env.moved (finite g p) w.valid row low h₁,
      Env.moved (finite g p) w.valid row low h₂,
      Env.moved (finite g p) w.valid row low h₃⟩

theorem ne {i j : Nat} (h : i ≠ j) : (num i : M) ≠ num j :=
  fun eq => h (num_inj.mp eq)

theorem edit {room : lt R H} (t : watch g p c d R room w)
    (e : Alt i w u) (ia : num 4 ≠ i) (iz : num 3 ≠ i) (iy : num 2 ≠ i) :
    watch g p c d R room u := by
  obtain ⟨a,z,y,k,h₁,h₂,h₃⟩ := t
  refine ⟨a,z,y,?_,(e.2.2 _ ia _).mp h₁,(e.2.2 _ iz _).mp h₂,(e.2.2 _ iy _).mp h₃⟩
  rw [← e.2.1]
  exact k

#print axioms watch
#print axioms edit
end LTF.TOP3.Command.Heredity.Expiry.Power
