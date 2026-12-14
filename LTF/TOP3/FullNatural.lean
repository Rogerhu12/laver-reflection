import LTF.TOP3.FullEmpty
import LTF.TOP3.FullDigits

/-! A variable may denote any representative of an old numeral.
Its comparison to that numeral survives every later time and row. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


open Names (omega beta)

def atNumber (w : Assign c g p d) (i n : M) :=
  Names.Ok s (w.col (num 0)) (beta n) ∧
    ∃ x, Env.At d b w.arg i x ∧ Full p raw (w.col (num 0)) x (beta n)

theorem atNumber.edit (e : atNumber w i n) (alt : Alt j w u)
    (ne : i ≠ j) : atNumber u i n := by
  obtain ⟨a,x,t,eq⟩ := e
  unfold atNumber
  rw [← alt.2.1]
  exact ⟨a,x,(alt.2.2 _ ne _).mp t,eq⟩

theorem atNumber.later (e : atNumber w i n) (step : Point.Step k w u) : atNumber u i n := by
  obtain ⟨a,x,t,eq⟩ := e
  have low : le (w.col (num 0)) (u.col (num 0)) := by
    rcases zero_le k with h|h
    · exact le_of_lt ((Point.forward step h).before (zero_le _) (zero_le _))
    rw [← h] at step
    rw [Point.same step]
    exact le_refl _
  have m := u.front.bound (zero_le _)
  have b := Numerical.raise g (p := p) (x := x) (n := n) ⟨a,eq⟩ low m
  exact ⟨b.1,x,by rw [step.2.1]; exact t,b.2⟩

def fixedNumber (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d i n : M) (pos : lt (num 0) h) :
    Test (Point.frame c.series (Env.slots (finite g p) d)) where
  holds w := atNumber w i n
  stable := fun step a => a.later step
  cov := by
    rintro w u ⟨j,row,col,arg⟩ ⟨a,x,t,eq⟩
    have sm : lt (T.action j (w.col (num 0))) s := by
      change lt (image T j w.col (num 0)) s
      rw [← col]
      exact u.front.bound (zero_le _)
    have moved := Numerical.move g pos w.front.start (p := p) (x := x) (n := n) ⟨a,eq⟩ row sm
    unfold atNumber
    rw [col,arg]
    exact ⟨moved.1,_,Env.moved (finite g p) w.valid row sm t,moved.2⟩

theorem numberAt (tbl : Certified c g p v d) (high : lt d H)
    (hc : lt (Names.holds j i) d) (m : atOld w i (omega M))
    (hit : (verdict c g p v high (Names.holds j i)).pos w) :
    ∃ n, atNumber w j n := by
  obtain ⟨x,a⟩ := Env.Good.get w.valid (Names.lhs (j := 1) i hc)
  obtain ⟨z,r,eq⟩ := (fullMem (w := w) tbl high hc a m.1).1.mp hit
  obtain ⟨o,mem⟩ := (g.base.entry m.2 _).mp r
  obtain ⟨n,rfl⟩ := Names.memOmega.mp mem
  exact ⟨n,o,x,a,eq⟩

#print axioms fixedNumber
#print axioms numberAt
end LTF.TOP3.Command.Heredity.Expiry