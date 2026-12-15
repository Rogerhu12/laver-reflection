import LTF.TOP3.ExpiryCopy

/-! Six places pay for the two stages of a Kuratowski pair and
two more places allow collection of its graph. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Graph
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v d f q x y z l r a c E : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

def plusTwo (u : M) := S (S u)
def plusSix (u : M) := plusTwo (plusTwo (plusTwo u))

theorem beforeTwo (x : M) : le x (plusTwo x) :=
  le_trans (le_of_lt (lt_succ_self _)) (le_of_lt (lt_succ_self _))

theorem monoTwo (l : le x y) : le (plusTwo x) (plusTwo y) :=
  add_le_add_right (add_le_add_right l _) _

theorem beforeSix (x : M) : le x (plusSix x) :=
  le_trans (beforeTwo _) (le_trans (beforeTwo _) (beforeTwo _))

theorem gapSix (a : le (plusSix x) u) (sm : lt (T.action j u) s) :
    le (plusSix (T.action j x)) (T.action j u) := by
  have h₂ := le_trans (beforeTwo (plusTwo (plusTwo x))) a
  have h₁ := le_trans (beforeTwo (plusTwo x)) h₂
  have k₁ := gap (W := x) (le_refl _) (lt_of_le_of_lt (T.act_mono h₁) sm)
  have k₂ := gap (W := plusTwo x) (le_refl _) (lt_of_le_of_lt (T.act_mono h₂) sm)
  exact le_trans (monoTwo (le_trans (monoTwo k₁) k₂)) (gap a sm)

structure Margin (T : Table s t) (h d f u E : M) : Prop where
  row : Row T h f
  base : le h d
  live : lt d s
  first : le (plusSix (T.action f d)) u
  second : le (plusTwo u) E
  room : lt (S E) s

namespace Margin
variable (m : Margin T h d f u E)
include m

theorem low : le h s := le_trans m.base (le_of_lt m.live)

theorem source : le d (T.action f d) := T.act_ge (le_of_lt m.live) f

theorem target : le (T.action f d) u := le_trans (beforeSix _) m.first

theorem bundle : le u E := le_trans (beforeTwo _) m.second

theorem targetBound : le (T.action f d) E := le_trans m.target m.bundle

theorem sourceBound : le d E := le_trans m.source m.targetBound

theorem baseBound : le h E := le_trans m.base m.sourceBound

theorem moved (_r : Row T h j) (sm : lt (T.action j (S E)) s) :
    Margin T h (T.action j d) (T.star j f) (T.action j u) (T.action j E) := by
  have t := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self E))) sm
  refine ⟨m.row.lift m.low j,le_trans m.base (T.act_ge (le_of_lt m.live) j),
    lt_of_le_of_lt (T.act_mono m.sourceBound) t,?_,gap m.second t,?_⟩
  · rw [T.act_intertwine]
    exact gapSix m.first (lt_of_le_of_lt (T.act_mono m.bundle) t)
  exact lt_of_le_of_lt (succ_le_of_lt (T.act_strict t (lt_succ_self _))) sm

end Margin
#print axioms Margin.moved
end LTF.TOP3.Command.Heredity.Expiry.Graph
