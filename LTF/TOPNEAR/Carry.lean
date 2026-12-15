import LTF.TOPNEAR.AnyCode
import LTF.TOPNEAR.Cross

/-! First carry the old tuple along the two edges of a crossing,
then align it with a new tuple pointwise at the destination. -/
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

noncomputable def unshifted (cr : Pinned.Cross w o m r j) (e : M) :
    Assign c g p d :=
  ⟨o.point.col,o.point.time,(atEnv e w.point).arg,o.point.bound,o.point.src,o.point.front,
    (Env.slots (finite g p) d).extend (atEnv e w.point).valid
      (le_of_lt (rise cr)) (o.point.front.bound (zero_le _))⟩

theorem carryBad (cr : Pinned.Cross w o m r j)
    (bound : le r H) (height : le (S (depth q)) r) (low : lt q d)
    (bad : lose v hi w q e) :
    (verdict c g p v hi q).neg (unshifted cr e) := by
  let A := (hull c.series (Env.slots (finite g p) d) (le_of_lt (affordable hi low))
    (Pos v q)).deny
  change (tests c.series (Env.slots (finite g p) d) v hi q).neg (atEnv e w.point) at bad
  change (tests c.series (Env.slots (finite g p) d) v hi q).neg (unshifted cr e)
  rw [testNeg _ _ _ _ low] at bad ⊢
  exact cr.carry bound (atEnv e w.point).valid A height bad

def Sync (w o y₀ : Site c.series (finite g p) d) (e f : M) :=
  ∀ i x y, Env.At d b (atEnv e w.point).arg i x →
    Env.At d b (atEnv f y₀.point).arg i y →
    Full p raw (o.point.col (num 0)) x y

theorem carryChange (tbl : Certified c g p v d) (cr : Pinned.Cross w o m r j)
    (bound : le r H) (height : le (S (depth q)) r) (low : lt q d)
    (edit : Pinned.alter (Env.edit (finite g p) d) a o y₀)
    (sync : Sync w o y₀ e f) (bad : lose v hi w q e) :
    lose v hi y₀ q f :=
  (Env.Square.alignNegative (α := alphabet c g p) tbl hi low
    (unshifted cr e) (atEnv f y₀.point) edit.2.1 edit.2.2.1 sync).mp
      (carryBad cr bound height low bad)

#print axioms carryBad
#print axioms carryChange
end LTF.TOPJOIN.Near
