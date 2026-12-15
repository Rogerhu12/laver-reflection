import LTF.RULES.SelfLogicCode
import LTF.RULES.InstFailure

/-! The self-instantiation completion is a partial repair. Its
positive universal leaves are still exactly the original ones.
Consequently this auxiliary reading alone is not closed under
generalization. This boundary must be addressed before replacing
the shared H6 reading. -/
namespace LTF.RULES.SelfLogic
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names selector)
open Choice (chart atomT)
variable {M : Type} [Ops M] [IsPA M]
variable {h c e : M}

/-- A canonical saturated completion witnesses that no positive
leaf is added by the self-instantiation constraints alone. -/
theorem originalLeaf (admitted : Assignment.Admissible (names h) e)
    (leaf : Free.Leaf c) (positive : Positive h c e) :
    Free.Positive (names h) (chart selector) c e := by
  obtain ⟨p,s,cut,live,forced⟩ := positive
  intro b
  obtain ⟨u,v,source,old⟩ := live (Copy.budget e cut b)
  obtain ⟨r,d,mask,keep,closed⟩ :=
    SelfSaturation.saturate (bound := cut) admitted source
  obtain ⟨t,table,canonical⟩ :=
    CanonicalCompletion.existsTable (cut := cut) (e := e) mask
  have law : SelfExtension.Law cut t := by
    intro i a small yes
    have hit := (canonical _ small ⟨i,a,.inr (.inr rfl)⟩).mp yes
    exact (closed i a (le_of_lt small) hit t
      (table.atCode (lt_trans (Choice.rightSmall 4 i a) small))).mpr trivial
  have original : Compatible p s cut e t :=
    ⟨(table.pull keep).pull old,law⟩
  have marked : mark r c e :=
    (canonical c forced.1 leaf).mp ((forced.2 t original).mpr trivial)
  exact ⟨r,d,mask,Free.byPositive marked⟩

theorem leafIff (admitted : Assignment.Admissible (names h) e)
    (leaf : Free.Leaf c) :
    Positive h c e ↔ Free.Positive (names h) (chart selector) c e :=
  ⟨originalLeaf admitted leaf,ofOriginal⟩

theorem universalIff (h i a : M) :
    Valid h (atom 4 i a) ↔ Free.Valid (names h) (chart selector) (atom 4 i a) := by
  constructor
  · intro positive e admitted
    exact originalLeaf admitted ⟨i,a,.inr (.inr rfl)⟩ (positive e admitted)
  · exact ofOriginalValid

theorem counterBody :
    Valid (num 0 : M) (num InstFailure.formula.code) := by
  rw [InstFailure.formulaCode]
  exact selfInstValid (num 0) (num 1) InstFailure.denial

/-- Generalizing the unchanged checked counterexample would imply
its refuted validity in the old semantics. -/
theorem noUniversal (i : M) :
    ¬ Valid (num 0 : M) (atom 4 i (num InstFailure.formula.code)) := by
  intro positive
  exact InstFailure.fails (Free.eliminate ((universalIff _ _ _).mp positive))

theorem notGeneralization :
    ¬ (∀ a i : M, Valid (num 0) a → Valid (num 0) (atom 4 i a)) := by
  intro close
  exact noUniversal (num 0 : M)
    (close (num InstFailure.formula.code) (num 0) counterBody)

theorem noUniversalPA {n : Nat} (i : Term n) :
    Proof [] (.neg (validF (.num 0) (atomT 4 i (.num InstFailure.formula.code)))) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,sat_valid,Choice.val_atom]
  exact noUniversal (val ρ i)

#print axioms originalLeaf
#print axioms universalIff
#print axioms noUniversalPA
#print axioms notGeneralization
end LTF.RULES.SelfLogic
