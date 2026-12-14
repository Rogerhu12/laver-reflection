import LTF.TOP3.UniquePremise

/-! Read the equality and edge conditions used by the uniqueness
argument from the very same table as the matrix. This table still
uses literal equality. -/
namespace LTF.TOP3.Command.Heredity.Unique
open LTF.A.Model LTF.LA2.Checker LTF.I.References LTF.B.HeadCheck
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look Relation Trace)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k x y z n m r l H d a : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Env.Finite P b} {raw : M → M → M → Prop}
  {R : Rows P raw} {K : Look P raw} {J : Scale L R K m}
  {w u v o : Point L (Env.slots p d)}
  {A B D : Test (Point.frame L (Env.slots p d))}
  {f : M → Sign (Point.frame L (Env.slots p d))}

variable {v₀ c X : M} {C : Chain T h H l X}
variable (table : Good L (Env.edit p d) (Env.atom L d b raw) v₀ d) (hi : lt d H)

theorem lowMatrix (low : lt (precondition a) d) :
    lt a d ∧ lt (equal (num 1) (extra a)) d := by
  have w := (exLow (argR (subLow low))).2
  have h := (exLow (conjLow w).2).2
  exact ⟨(conjLow w).1,argR (subLow (conjLow h).2)⟩

include table hi in
theorem readsAt (lo : le n m) (low : lt (precondition a) d) :
    Reads J n (CheckAt L p v₀ hi) (extra a) := by
  intro w x z a₁ a₂ yes
  obtain ⟨j,row,col⟩ := w.src
  have hc := (lowMatrix low).2
  have f := w.active (le_of_lt (affordable hi hc)) row col
  obtain ⟨t,u,v⟩ := (Env.eqAt table hc f).mp ((table.pos hi hc w row col).mp yes)
  have e := (Env.Good.unique w.valid a₁ u).trans (Env.Good.unique w.valid v a₂)
  rw [e]
  have first : Relative.Seen L (Relative.spanSize n) w.col :=
    ⟨w.time,j,w.bound,row,col,w.front.bound (J.low lo)⟩
  exact J.refl lo first (Env.Good.ok w.valid a₂)

include table hi in
theorem edgeAt (low : lt (precondition a) d) :
    EdgeRead p raw (CheckAt L p v₀ hi) a := by
  intro w x z a₁ a₂ e
  exact (positiveMem table hi (argL (subLow low)) a₁ a₂).mpr e

theorem extraOff (table : Good C.series (Env.edit p d) (Env.atom C.series d b raw) v₀ d)
    (hi : lt d H) (good : WF a) (low : lt (precondition a) d) :
    Unchanged (Test.top (Point.frame C.series (Env.slots p d)))
      ((Env.edit p d).under (extra a)) (CheckAt C.series p v₀ hi a) := by
  intro w u w₀ k u₀ yes
  exact Env.checkedOff (p := p) (c := C) (m := raw) table hi (lowMatrix low).1
    good (extraAbsent good) w₀ k u₀ yes

#print axioms readsAt
#print axioms extraOff
end LTF.TOP3.Command.Heredity.Unique
