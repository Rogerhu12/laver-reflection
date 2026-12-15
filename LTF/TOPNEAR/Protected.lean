import LTF.TOPNEAR.Reply

/-! No later digit, fresh name or map witness can overwrite a
Tarski test. The new assignment can have a very large code, but
each of its entries is bounded by the price. -/
namespace LTF.TOPJOIN.Near
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup existsLookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {e' : M}

theorem off (r : lt a d) (t : lt a j)
    (edit : Pinned.alter (Env.edit (finite g p) d) j w o) (fit : Fits f (S a)) :
    atEnv f w.point = atEnv f o.point := by
  refine atOff (fun i x look => lt_of_lt_of_le (fit _ _ look) (succ_le_of_lt r))
    (fun i _ x look => ?_) edit.2
  intro h
  subst x
  exact lt_irrefl _ (lt_of_lt_of_le (fit i j look) (succ_le_of_lt t))

theorem protectedAt (v : M) (hi : lt d H) (room : le (fresh k) d)
    (r : lt a k) (t : Pending a j) : Keeps (post c g p v hi a) j := by
  intro w o edit prior z i q e key eq
  have high := t.high
  have here := cheap r room
  have pos {q f} (fit : Fits f (S a)) (b : win v hi w q f) : win v hi o q f := by
    unfold win
    rw [← off here high edit fit]
    exact b
  have neg {q f} (fit : Fits f (S a)) (b : lose v hi w q f) : lose v hi o q f := by
    unfold lose
    rw [← off here high edit fit]
    exact b
  have old : Fits e a := by rw [eq]; exact oldFits z i q e
  have sm : lt (num 1) a := by rw [eq]; exact aboveOne z i q e
  have zlow : lt z a := by rw [eq]; exact rightLow z i q e
  have l := lt_succ_self a
  have low := old.raise l
  have one := lt_trans sm l
  have z' := lt_trans zlow l
  exact (prior z i q e key eq).map (pos low)
    (fun r x t => neg (entryFits one (low r x t) z')) (pos (entryFits one l z'))
    (fun _ h => neg (low.change l h))

#print axioms protectedAt
end LTF.TOPJOIN.Near
