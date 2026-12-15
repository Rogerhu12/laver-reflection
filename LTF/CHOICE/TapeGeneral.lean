import LTF.CHOICE.TapeAgreement

/-! Internal generalization removes the agreement assumption for
provable formulas. At round i, only free names at or above i require
agreement. A single generalization suffices for the successor step. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.H6
open LTF.H6.Aliases (Adds)
open LTF.RULES.Key (Graph Index freeKey boundKey)
open LTF.LA2.Checker (Subst)
variable {s u v z e f d : M}
open LTF.DESCENT.World (Occurs)
open LTF.H6.Diagonal (Lookup)
open LTF.RULES.KeyDegree (Degree)

def Rest (s n p e : M) := ∀ i, le n i → Occurs i p → Matches s e i

theorem restDef (s : M) : Definable₄ (fun n p e (_ : M) => Rest s n p e) := by
  unfold Definable₄ Rest
  apply dp_all
  apply dp_imp
  · unfold le
    definable
  exact dp_imp (app₂ occursDef (dt_var 0) (dt_var 2))
    (app₂ (matchesDef s) (dt_var 3) (dt_var 0))

def General (s n : M) := ∀ p e, WF p → Built p → Rest s n p e → T s p e

theorem generalDef (s : M) : Definable (General s) := by
  unfold Definable General
  apply dp_all
  apply dp_all
  apply dp_imp (app₁ RULES.NormImages.wfDefined (dt_var 1))
  apply dp_imp (app₁ builtDefinable (dt_var 1))
  have rest := app₄ (restDef s) (dt_var (2 : Fin 3)) (dt_var 1) (dt_var 0) (dt_const (num 0))
  exact dp_imp rest
    (app₂ (truthDef s) (dt_var 1) (dt_var 0))

theorem general (hs : Consistent s) (n : M) : General s n := by
  apply induction_on n (generalDef s)
  · intro p e w d r
    exact (truthLemma hs w (fun i f => r i (zero_le i) f)).mp (proof hs (formed w) d)
  intro i ih p e w d r
  have a : Rest s i (universal i p) e := by
    intro j l f
    obtain ⟨ne,t⟩ := freeAllIff.mp f
    exact r j (succ_le_of_lt (l.resolve_right ne)) t
  have hit := ih _ e (wfAllIntro i w) (builtGen i d) a
  obtain ⟨z,hz⟩ := Diagonal.existsLookup e i
  exact (T.all hs w i e).mp hit z e ⟨hz,fun _ _ _ h => h⟩

theorem valid (hs : Consistent s) (w : WF p) (d : Built p) : (table hs).raw.Valid p := by
  intro e
  apply (atWF hs w e).mpr
  apply general hs p p e w d
  intro i l f
  exact (not_lt_of_le l (freeNameSmall w f)).elim

#print axioms valid
end LTF.CHOICE.Henkin
