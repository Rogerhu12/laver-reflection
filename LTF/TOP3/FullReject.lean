import LTF.TOP3.FullTwin

/-! Positive replacement premise and a matrix instance on the
same table rule out negative membership after nineteen steps. -/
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


variable {R : M} {F : M → M}

theorem fullReject
    (rep : Represents g p (F H) (outputs (finite g p) raw A F H a₀ e) y)
    (hs : lt (S R) H) (hr : le r R) (hm : le (S (S (num 0))) R)
    (o : (slots g p).ok (F (num 0)) a₀)
    (old : (Env.slots (finite g p) d).ok (F (num 0)) e)
    (row : Row T h j) (edge : Edge T h H (image T j F) w.col)
    (size : le (T.action j (S (F H))) (w.col (num 0)))
    (arg : w.arg = (Env.slots (finite g p) d).push j e)
    (source : Env.At d b e (input a) a₀)
    (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (ok : WF a) (low : lt (precondition a) d)
    (body : ∀ u : Assign c g p d, A.holds u.arg u.col → (verdict c g p v hi a).pos u)
    (step : Point.Step (num 19) w w')
    (total : (verdict c g p v hi (precondition a)).pos w)
    (hit : Evaluated (finite g p) raw A w.col (P.push j a₀)
      ((Env.slots (finite g p) d).push j e) x z)
    (no : (contains g p).deny.holds (z,P.push j y) w.col) : False := by
  rw [numeral 18] at step
  obtain ⟨u,v₁,q,mov,path,_,keep,good,left,right,yes,bad⟩ :=
    fullTwo rep hs hr hm o old row edge size step hit no
  have size₀ := edge.src.bound (zero_le _)
  have fixed : u.arg = (Env.slots (finite g p) d).push j e := by
    refine Eq.trans (keep ?_) arg
    rw [arg]
    exact (Env.slots (finite g p) d).valid old row size₀
  have atA : Env.At d b u.arg (input a) (P.push j a₀) := by
    rw [fixed]
    exact Env.moved (finite g p) old row size₀ source
  rw [← fixed] at left right
  have l := le_trans hm (le_of_lt (lt_trans (lt_succ_self _) hs))
  exact fullAgainst l tbl logic ok low body atA left right
    (.inl ⟨_,good,yes,bad⟩) path ((verdict c g p v hi _).pos.cov mov total)

#print axioms fullReject
end LTF.TOP3.Command.Heredity.Expiry