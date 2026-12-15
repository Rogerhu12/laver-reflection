import LTF.TOP3.FullSigns
import LTF.TOP3.SquareTransfer

/-! Change a variable outside the matrix while retaining matched
representatives at all other places of the same assignment. -/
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


open LTF.TOP3.Run (width above)

variable (tbl : Certified c g p v d) (high : lt d H)
include tbl high

theorem fullOff (low : lt a d) (ok : WF a) (ge : le (width a) i) :
    Unchanged (Test.top (Point.frame c.series (Env.slots (finite g p) d)))
      ((Env.edit (finite g p) d).under i) (verdict c g p v high a) := by
  intro w u dw change du yes
  exact Env.positiveOffBy tbl high low
    (Env.noMentionBy (c := c) tbl high (Env.Square.lookup (α := alphabet c g p) tbl)
      i a low ok (Run.quiet (above ok ge))) dw change du yes

theorem fullSync (low : lt a d) (ok : WF a) (ge : le (width a) i) (small : lt i d)
    (time : w.time = u.time) (col : w.col = u.col)
    (rel : ∀ j x y, j ≠ i → Env.At d b w.arg j x → Env.At d b u.arg j y →
      Full p raw (w.col (num 0)) x y)
    (yes : (verdict c g p v high a).pos w) : (verdict c g p v high a).pos u := by
  obtain ⟨x,k⟩ := Env.Good.get w.valid small
  have ox := Env.Good.ok w.valid k
  have ox' : (slots g p).ok (u.col (num 0)) x := by rw [← col]; exact ox
  obtain ⟨e,valid,t,q⟩ := Env.install (finite g p) u.valid small ox'
  let z : Assign c g p d := ⟨u.col,u.time,e,u.bound,u.src,u.front,valid⟩
  have change : Alt i u z := ⟨rfl,rfl,t⟩
  apply fullOff tbl high low ok ge trivial (Unique.reverse change) trivial
  refine (Env.Square.align (α := alphabet c g p) tbl high low ok w z time col ?_).1.mp yes
  intro j y f h₁ h₂
  by_cases l : j = i
  · subst j
    rw [Env.Good.unique w.valid h₁ k,Env.Good.unique z.valid h₂ q]
    exact fullSelf g p (oldOk g ox)
  exact rel j y f l h₁ ((t j l _).mpr h₂)

#print axioms fullOff
#print axioms fullSync
end LTF.TOP3.Command.Heredity.Expiry