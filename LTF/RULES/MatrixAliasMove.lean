import LTF.RULES.MatrixAliasAtoms

/-! A genuine equality sign transports a numeral representative to
the other argument. The transitivity proof uses two actual steps,
then keeps the same comparison index; no new representative is chosen. -/
namespace LTF.RULES.MatrixAliasMove
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize Trace)
open Heredity (Graded)
open Names (beta)
open MatrixAliases (Alias)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v j i x k n r : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {U : M → M → Prop}
  {J : Scale L (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {w z : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j}

theorem acrossEquality (book : Book J U)
    (lines : Lines L (Env.edit (Heredity.Expiry.finite g p) d)
      (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (low : lt (equal i x) d) (link : Index w k)
    (original : Alias J w k i n)
    (same : Positive B v (equal i x) w)
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (S (S r)) w z) :
    Alias J z k x n := by
  obtain ⟨a,atA,old,near⟩ := original
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  have xSmall : lt x d :=
    lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..))
      (snd_lt_pair ..)) low
  obtain ⟨a',atOther⟩ := valid.get xSmall
  have upper : le (S k) (S K) := Scale.incLe (indexBound link)
  have bound : le k (S K) :=
    le_trans (indexBound link) (le_of_lt (lt_succ_self _))
  have relation := (book.eqHere (w := w) lines low link atA atOther).mp same
  have lower := J.restrict upper (le_of_lt (lt_succ_self k))
    (sight (w := w) (J.low upper)) (valid.ok atA) (valid.ok atOther) relation
  have reverse := J.symm bound (sight (w := w) (J.low bound))
    (valid.ok atA) (valid.ok atOther) lower
  have trace := Trace.ofStep path.1
  have moved := J.after bound trace (valid.ok atOther) (valid.ok atA)
    (Heredity.Expiry.oldPresent g p old) reverse near
  exact ⟨a',by rw [path.1.2.1]; exact atOther,
    MatrixOldNames.oldLater path.1 old,moved⟩

#print axioms acrossEquality
end LTF.RULES.MatrixAliasMove
