import LTF.H6.FreeLogic
import LTF.RULES.BinderAllInst
import LTF.LA2.Checker

/-! The distribution family required by the actual raw checker has
formation certificates for both arguments. This is a new interface;
the broader existing one-binder DistLaw is unchanged. -/
namespace LTF.RULES.CheckedRules
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF Safe Subst Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {cut t a b j c o : M}

def CheckedDistLaw (cut t : M) :=
  ∀ j a b, WF a → WF b → Absent j a →
    lt (DistGeneral.code j a b) cut → bit t (DistGeneral.code j a b)

theorem defined : Definable₂ (CheckedDistLaw (M := M)) := by
  unfold Definable₂ CheckedDistLaw Absent DistGeneral.code atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply app₂ (RawRec.runDef (M := M) B.Raw.free)
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_imp
    | apply dp_all

/-- This concerns one actual Boolean table. It asserts no original
global negative sign for the false implication or its consequent. -/
theorem falseImp (laws : Free.Laws cut t) (small : lt (atom 3 a b) cut)
    (denied : ¬ bit t (atom 3 a b)) : bit t a ∧ ¬ bit t b := by
  have arrow := (laws _ small a).2 b rfl
  constructor
  · apply Classical.byContradiction
    intro no
    exact denied (arrow.mpr (fun yes => (no yes).elim))
  · intro yes
    exact denied (arrow.mpr (fun _ => yes))

theorem falseDistribution (laws : Free.Laws cut t)
    (small : lt (DistGeneral.code j a b) cut)
    (denied : ¬ bit t (DistGeneral.code j a b)) :
    bit t (atom 4 j (atom 3 a b)) ∧ bit t a ∧ ¬ bit t (atom 4 j b) := by
  have innerSmall : lt (atom 3 a (atom 4 j b)) cut :=
    lt_trans (Choice.rightSmall 3 (atom 4 j (atom 3 a b))
      (atom 3 a (atom 4 j b))) small
  have first := falseImp laws small denied
  have second := falseImp laws innerSmall first.2
  exact ⟨first.1,second.1,second.2⟩

private theorem tautology (laws : Free.Laws cut t) (small : lt c cut)
    (taut : Free.Tautology c) : bit t c :=
  taut t (fun d low => laws d (lt_of_lt_of_le low (succ_le_of_lt small)))

/-- All seven alternatives of the same raw logical checker use the
same table. The reflexivity input is an actual atomic reading, and
the other four known schemes are evaluated propositionally. -/
theorem logical (laws : Free.Laws cut t)
    (inst : KeyTruth.InstLaw cut t) (dist : CheckedDistLaw cut t)
    (equality : EqualityCompletion.Law cut t)
    (reflexive : ∀ x, lt (atom 0 x x) cut → bit t (atom 0 x x))
    (checked : LA2.Checker.Cases o c) (small : lt c cut) : bit t c := by
  cases checked with
  | k a b _ _ => exact tautology laws small (Free.tautK a b)
  | s a b c _ _ _ => exact tautology laws small (Free.tautS a b c)
  | contra a b _ _ => exact tautology laws small (Free.tautContra a b)
  | inst x y a d wf safe sub => exact inst x y a d small wf safe sub
  | dist x a b wa wb absent => exact dist x a b wa wb absent small
  | refl x => exact reflexive x small
  | repl x y a d wf safe sub => exact equality x y a d small wf safe sub

#print axioms defined
#print axioms falseDistribution
#print axioms logical
end LTF.RULES.CheckedRules
