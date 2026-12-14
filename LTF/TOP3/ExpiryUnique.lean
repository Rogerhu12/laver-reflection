import LTF.TOP3.UniquePremise
import LTF.TOP3.ExpiryConflict

/-! At a fixed comparison level the stored image cannot reject
an actual evaluation when the original uniqueness premise holds.
The premise is carried on its own assignment through compression. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through Seen Scale spanSize)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
variable {H L N d a E X f e U R : M} {F G : M → M}
  {A : Prefix (Env.slots (finite g p) d) r}
  {rows : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {c : Chain T h H L X} {J : Scale c.series rows K N}


open LTF.TOP3.Command.Heredity.Unique
variable {a₀ : M}
  {sig : M → Sign (Point.frame c.series (Env.slots (finite g p) d))}
  {w v' : Point c.series (Env.slots (finite g p) d)}

theorem noConflict (front : Front s h H F)
    (rep : Represents g p (F H) (outputs (finite g p) raw A F H a e) y)
    (coded : J.Readable) (lo : le n N)
    (hs : lt (S R) H) (hr : le r R) (hm : le (S (spanSize n)) R)
    (o : (slots g p).ok (F (num 0)) a)
    (old : (Env.slots (finite g p) d).ok (F (num 0)) e)
    (row : Row T h j) (edge : Edge T h H (image T j F) w.col)
    (size : le (T.action j (S (F H))) (w.col (num 0)))
    (arg : w.arg = (Env.slots (finite g p) d).push j e)
    (source : Env.At d b e (input a₀) a)
    (read : Reads J n sig (extra a₀))
    (atom : EdgeRead (finite g p) raw sig a₀)
    (logic : Logic d (Test.top _) sig (Env.edit (finite g p) d).under)
    (fresh : Unchanged (Test.top _) ((Env.edit (finite g p) d).under (extra a₀)) (sig a₀))
    (low : lt (precondition a₀) d)
    (body : ∀ u : Point c.series (Env.slots (finite g p) d),
      A.holds u.arg u.col → (sig a₀).pos u)
    (step : Point.Step (num 23) w v')
    (total : (sig (precondition a₀)).pos w)
    (hit : Evaluated (finite g p) raw A w.col (P.push j a)
      ((Env.slots (finite g p) d).push j e) x z)
    (no : (J.mem n).deny.holds (z,P.push j y) w.col) : False := by
  rw [numeral 22] at step
  obtain ⟨u,v,q,mov,path,_,keep,good,left,right,yes,bad⟩ :=
    twoAnswersOn front rep coded lo hs hr hm o old row edge size step hit no
  have size₀ := edge.src.bound (zero_le _)
  have fixed : u.arg = (Env.slots (finite g p) d).push j e := by
    refine Eq.trans (keep ?_) arg
    rw [arg]
    exact (Env.slots (finite g p) d).valid old row size₀
  have atA : Env.At d b u.arg (input a₀) (P.push j a) := by
    rw [fixed]
    exact Env.moved (finite g p) old row size₀ source
  rw [← fixed] at left right
  exact againstPremise lo read atom logic fresh low body atA left right
    (.inl ⟨_,good,yes,bad⟩) path ((sig _).pos.cov mov total)

#print axioms noConflict
end LTF.TOP3.Command.Heredity.Expiry
