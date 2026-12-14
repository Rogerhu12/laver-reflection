import LTF.TOP3.LookDown

/-! Assemble the observation and separate any two numeral codes,
using just one more edge than the length of the shorter path. -/
namespace LTF.TOP3.Command.Relative.Look
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Original)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop} {rank : M → M}

open Names (beta Ok Fits fits_iff ordFits)

def construct (p : Env.Finite P b) (R : Rows P raw) (R₀ : Down P raw)
    (rank : M → M) (base : Original P raw rank) (support : Support P raw rank) :
    Look P raw where
  test := path raw
  graph := pathGraph R
  zero := fun _ => pathZero ..
  step := fun _ => pathStep
  move := fun o w l a => pathMove p R o w l a
  up := fun o l t a => pathUp p R o l t a
  down := fun o l t f a => pathDown (p := p) (R := R) (R₀ := R₀)
    (base := base) (support := support) o l t f a

theorem betaGap (K : Look P raw) (base : Original P raw rank) (pos : lt (num 0) h)
    (b : le h u) (a : Ok s u (beta n)) (l : lt m n) :
    K.gap u (beta n) (beta m) := by
  have t := betaBelow a l
  have q := succ_le_of_lt l
  have f := fits_iff.mpr (lt_of_le_of_lt q (fits_iff.mp a.2.ordBound.2))
  refine ⟨S m,f,(K.betaTest base a _).mpr q,?_⟩
  intro j w sm hit
  rw [base.step t w sm,Names.betaPush pos (lt_of_le_of_lt b a.1) w m] at hit
  have ok : Ok s (T.action j u) (beta m) :=
    ⟨sm,t.2.mono (T.act_ge (le_of_lt a.1) _) (T.act_ge (le_of_lt a.1) _)⟩
  exact not_lt_of_le ((K.betaTest base ok _).mp hit) (lt_succ_self _)

#print axioms construct
#print axioms betaGap
end LTF.TOP3.Command.Relative.Look
