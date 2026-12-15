import LTF.DESCENT.ReadPack
import LTF.DESCENT.ReadGraph

/-! All source tuples have evaluation cells. Reading their truth in
the world is needed only on tuples carried by finite certificates. -/
namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.RULES.LongTrial.Number
open LTF.TOPQUOT (Table Kit)
open LTF.I.Translate.Internal (high)
variable {M X : Type} [Ops M] [IsPA M] {D : Table M} {L : Kit D.raw} {A : D.Arithmetic}
open LTF.I.Translate LTF.I.Translate.Internal
open LTF.I.Translate.PAInd LTF.I.Translate.Source
namespace Bridge
variable (T : Bridge L A)

def blank : LTF.I.Translate.Internal.Reading M :=
  ⟨fun _ _ _ _ => True,fun _ _ _ => True,fun _ => True⟩

theorem blankLaws : BoundedReading.MatrixLaws (blank (M := M)) := by
  constructor
  all_goals try unfold LTF.I.Translate.Internal.Operation
  all_goals intros <;> exact True.intro

private theorem trivialDef {n : Nat} : DP (M := M) (n := n) (fun _ => True) := by
  simpa using (dp_eq (n := n) (dt_const (num 0 : M)) (dt_const (num 0 : M)))

theorem blankCoded : Coded (blank (M := M)) :=
  ⟨trivialDef,trivialDef,trivialDef,trivialDef⟩

def Eval (c e x : M) : Prop :=
  T.Eventually fun _ u => ∀ a, Tuple (J u) e a → ∃ v, J u x v ∧ Evaluates c a v

def TermAt (c d j z p : M) : Prop :=
  Val blank c d j z p ∧ ∀ e, Names L A e d → Fresh d j z →
    ∃ x, L.Digit A x ∧ T.Eval c e x ∧ Graph L.world p e d z x

def Matrix (c d p : M) : Prop :=
  Mat blank c d p ∧ ∀ e, Names L A e d → Claim L.world p e d (T.F c e)

def invariant : PAInd.Inv M :=
  ⟨T.TermAt,T.Matrix,fun _ _ _ _ => True,fun _ _ => True⟩

private theorem tupleDefined : Definable₄ (fun (u _ e a : M) => Tuple (J u) e a) := by
  apply tupleDef (R := fun u _ => J u)
  unfold Definable₄ J
  exact dp_bit (dt_var 0) (dt_pair (dt_var 2) (dt_var 3))

theorem evalDef : Definable₄ (fun c e x (_ : M) => T.Eval c e x) := by
  unfold Definable₄ Eval Eventually
  apply dp_ex
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact dp_lt (dt_var 2) (dt_var 1)
  apply dp_imp
  · exact app₂ T.uDef (dt_var 1) (dt_var 0)
  apply dp_all
  apply dp_imp
  · exact app₄ tupleDefined (dt_var 1) (dt_const (num 0)) (dt_var 5) (dt_var 0)
  apply dp_ex
  apply dp_and
  · exact dp_bit (dt_var 2) (dt_pair (dt_var 7) (dt_var 0))
  unfold Evaluates
  apply dp_ex
  exact dp_tb (dt_var 0) (dt_var 6) (dt_var 2) (dt_var 1)

theorem invDefined : Defined T.invariant := by
  have base := BoundedReading.boundedDefined (blankCoded (M := M))
  refine ⟨?_,?_,trivialDef,trivialDef⟩
  · change DP (fun e : Fin 6 → M => T.TermAt (e 4) (e 3) (e 2) (e 1) (e 0))
    unfold TermAt
    refine dp_and base.term ?_
    apply dp_all
    apply dp_imp
    · exact app₂ (namesDef L A) (dt_var 0) (dt_var 4)
    apply dp_imp
    · unfold Fresh high le
      definable
    apply dp_ex
    apply dp_and
    · exact app₁ (digitDef L A) (dt_var 0)
    apply dp_and
    · exact app₄ T.evalDef (dt_var 6) (dt_var 1) (dt_var 0) (dt_const (num 0))
    unfold Graph
    apply dp_all
    apply dp_imp
    · exact app₄ (layoutDef L.world) (dt_var 2) (dt_var 6) (dt_var 0) (dt_const (num 0))
    exact dp_iff (app₂ L.world.readsDef (dt_var 3) (dt_var 0))
      (app₄ (slotDef L.world) (dt_var 0) (dt_var 4) (dt_var 1) (dt_const (num 0)))
  · change DP (fun e : Fin 4 → M => T.Matrix (e 2) (e 1) (e 0))
    unfold Matrix
    refine dp_and base.matrix ?_
    apply dp_all
    apply dp_imp
    · exact app₂ (namesDef L A) (dt_var 0) (dt_var 2)
    unfold Claim
    apply dp_all
    apply dp_imp
    · exact app₄ (layoutDef L.world) (dt_var 1) (dt_var 3) (dt_var 0) (dt_const (num 0))
    exact dp_iff (app₂ L.world.readsDef (dt_var 2) (dt_var 0))
      (app₂ T.fDef (dt_var 4) (dt_var 1))

#print axioms invDefined
end Bridge
end LTF.DESCENT.Readout
