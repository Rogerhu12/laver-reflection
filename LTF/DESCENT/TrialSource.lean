import LTF.DESCENT.TrialRoots
import LTF.DESCENT.TrialPrograms
import LTF.DESCENT.UnionLiteral

/-! A common reading for four fixed roots and the actual two scheme
programs. Matrix and assignment codes are unrestricted PA elements.
Extensionality, power, foundation and embedding are not used here. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model
open LTF.TOP3.Command LTF.TOP3.Command.Heredity.Expiry
variable {M : Type} [Ops M] [IsPA M]

open LTF.B.HeadCheck LTF.B.Raw.ZACode
open LTF.TOP2.Branch (base)

theorem programDef (a : B.Raw.A) : Definable₂ (program (M := M) a) := by
  unfold Definable₂ program
  exact app₂ (R := Runs a) (LTF.RULES.RawRec.runDef a) (dt_pair (dt_var 1) (dt_var 0)) (dt_const (num 1))

theorem sourceDef : Definable₂ (Source (M := M)) :=
  dp_or (programDef (fixed .empty)) (dp_or (programDef (fixed .pair))
    (dp_or (programDef (fixed .infinity)) (dp_or (programDef (fixed .union))
      (dp_or (programDef (scheme 7 sepA)) (programDef (scheme 8 replA))))))

theorem paysSource : Pays (Source (M := M)) := by
  intro s t h H l X b d v T P raw rank g p c hi tbl logic pos mark q z low src
  rcases src with empty|pairs|inf|join|sep|repl
  · exact ZF.pay .empty 4 (by decide) low empty (fullEmpty tbl logic (lt_trans zero_lt_one pos))
  · exact ZF.pay .pair 11 (by decide) low pairs (fullPairs tbl logic mark)
  · exact ZF.pay .infinity 17 (by decide) low inf (fullInfinity tbl logic pos)
  · exact Flat.unionPaid tbl logic mark low join
  · exact separationPaid tbl logic mark low sep
  exact replacementPaid tbl logic mark low repl

theorem modelWith {fs : List B.Fm} {cost : Nat} (paid : Added.Paid fs cost)
    (ρ : Fin 8 → M) (bad : SatCtx (base ρ) I.Schedule.bad) :
    ∃ V : M → Prop, Definable V ∧ Truth V ∧ Atomic V ∧
      (∀ q z, Source q z → ∀ e, V (pair q e)) ∧ (∀ x y, R V x y → ¬ R V y x) ∧
      ∀ f ∈ fs, ∀ e, V (pair (num f.code) e) :=
  fromTrials sourceDef paysSource paid ρ bad

theorem model (ρ : Fin 8 → M) (bad : SatCtx (base ρ) I.Schedule.bad) :
    ∃ V : M → Prop, Definable V ∧ Truth V ∧ Atomic V ∧
      ∀ q z, Source q z → ∀ e, V (pair q e) := by
  have empty : Added.Paid [] 0 := by
    intro M _ _ s t h b k v d H X l T P raw rank g p c hi tbl logic height budget f hf
    cases hf
  obtain ⟨V,d,t,a,h,_⟩ := modelWith empty ρ bad
  exact ⟨V,d,t,a,h⟩

#print axioms modelWith

#print axioms model
end LTF.DESCENT.Trial
