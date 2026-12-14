import LTF.TOP3.ExpiryUnique
import LTF.TOP3.UniqueTape

/-! A concrete application to the assigned bits. The original
membership predicate interprets the antecedent. The rejected
conclusion here is a comparison against a stored representative. -/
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
open LTF.I.References LTF.B.HeadCheck LTF.LA2.Checker
variable {a₀ v₀ : M} {w v' : Point c.series (Env.slots (finite g p) d)}

theorem noConflictAt
    (hi : lt d H)
    (table : Good c.series (Env.edit (finite g p) d) (Env.atom c.series d b raw) v₀ d)
    (logic : Logic d (Test.top _) (CheckAt c.series (finite g p) v₀ hi)
      (Env.edit (finite g p) d).under)
    (low : lt (precondition a₀) d)
    (good : WF a₀)
    (front : Front s h H F)
    (rep : Represents g p (F H) (outputs (finite g p) raw
      (hull c.series (Env.slots (finite g p) d)
        (le_of_lt (affordable hi (lowMatrix low).1)) (Pos v₀ a₀)) F H a e) y)
    (coded : J.Readable) (lo : le n N)
    (hs : lt (S R) H) (hr : le (depth a₀) R) (hm : le (S (spanSize n)) R)
    (o : (slots g p).ok (F (num 0)) a)
    (old : (Env.slots (finite g p) d).ok (F (num 0)) e)
    (row : Row T h j) (edge : Edge T h H (image T j F) w.col)
    (size : le (T.action j (S (F H))) (w.col (num 0)))
    (arg : w.arg = (Env.slots (finite g p) d).push j e)
    (source : Env.At d b e (input a₀) a)
    (step : Point.Step (num 23) w v')
    (total : (CheckAt c.series (finite g p) v₀ hi (precondition a₀)).pos w)
    (hit : Evaluated (finite g p) raw
      (hull c.series (Env.slots (finite g p) d)
        (le_of_lt (affordable hi (lowMatrix low).1)) (Pos v₀ a₀))
      w.col (P.push j a) ((Env.slots (finite g p) d).push j e) x z)
    (no : (J.mem n).deny.holds (z,P.push j y) w.col) : False := by
  refine noConflict front rep coded lo hs hr hm o old row edge size arg source
    (Unique.readsAt (J := J) table hi lo low) (Unique.edgeAt table hi low) logic ?_ low ?_ step total hit no
  · intro w₀ u a₁ a₂ a₃ yes
    exact Unique.extraOff (C := c) table hi good low a₁ a₂ a₃ yes
  intro u yes
  unfold CheckAt
  rw [testPos _ _ _ hi (lowMatrix low).1]
  exact yes

#print axioms noConflictAt
end LTF.TOP3.Command.Heredity.Expiry
