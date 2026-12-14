import LTF.TOP3.LookNumeral
import LTF.TOP3.LookPush
import LTF.TOP3.RelativeLower

/-! A newly visible child of an old ordinal can be replaced by
a numeral at the requested chain length. Positive-grade parents
already had all their children at their own earlier support. -/
namespace LTF.TOP3.Command.Relative.Look
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Original)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop} {rank : M → M}

open Names (beta Ok Fits fits_iff ordFits)

def Support (P : Slots T h M) (raw : M → M → M → Prop) (rank : M → M) :=
  ∀ {u y}, P.ok u y → lt (num 0) (rank y) →
    ∃ t, lt t u ∧ ∀ v x, P.ok v y → raw v x y → P.ok t x

variable (p : Env.Finite P b) (R : Rows P raw) (R₀ : Down P raw)
  (base : Original P raw rank) (support : Support P raw rank)

include base support
theorem earlyOrLimit (o : P.ok u x) (l : le u v) (t : lt v s) (e : raw v y x) :
    P.ok u y ∨ ∃ i k, x = H6.Names.ord i k ∧ lt (num 0) i ∧ Ok s u x := by
  have a := P.extend o l t
  rcases zero_le (rank x) with h|h
  · obtain ⟨d,f,g⟩ := support o h
    exact .inl (P.extend (g v y a e) (le_of_lt f) (lt_of_le_of_lt l t))
  have z := base.first.mp ⟨o,h.symm⟩
  have e' := ((base.entry (base.first.mp ⟨a,h.symm⟩) y).mp e).2
  exact (Names.oldOrLarge z.2).imp (fun b => (base.first.mpr ⟨z.1,b y e'⟩).1)
    (fun ⟨i,k,t,j⟩ => ⟨i,k,t,j,z⟩)

include p R R₀

theorem pathDown (o : P.ok u x) (l : le u v) (t : lt v s)
    (f : Fits u n) (a : path raw v x n) : path raw u x n := by
  let Q := fun n => ∀ x, P.ok u x → Fits u n → path raw v x n → path raw u x n
  have d : Definable Q := by
    unfold Definable Q
    repeat' first
      | apply app₂ p.dom
      | apply app₂ Names.fitsDef
      | apply dpPath R
      | apply dp_all
      | apply dp_imp
      | apply dt_var
      | apply dt_const
  suffices Q n from this x o f a
  apply induction_on n d
  · exact fun _ _ _ _ => pathZero _ _ _
  intro i ih x g b test
  have fit : Fits u i := fits_iff.mpr (lt_trans (lt_succ_self _) (fits_iff.mp b))
  obtain ⟨y,e,k⟩ := pathStep.mp test
  rcases earlyOrLimit base support g l t e with oy|⟨j,r,rfl,h,old⟩
  · exact pathStep.mpr ⟨y,R₀ oy g l t e,ih y oy fit k⟩
  have ok : Ok s u (beta i) :=
    ⟨old.1,ordFits _ (lt_trans h old.2.ordBound.1) fit⟩
  exact pathStep.mpr ⟨_,(base.entry old _).mpr ⟨ok,H6.Names.comparable.mpr (.inl h)⟩,
    (betaPath R base ok i).mpr (le_refl _)⟩

#print axioms pathDown
end LTF.TOP3.Command.Relative.Look
