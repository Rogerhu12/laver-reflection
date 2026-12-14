import LTF.RULES.RankTailTruncatedTable
import LTF.RULES.RankTailWindows
import LTF.RULES.MultiArchiveMax

/-! Actual raw logical rows at one major degree and one source point.
The query window is read from the internal plan. Least failure is
selected in this precise window predicate; lower-rank validity is
used at a later body query only with explicit window containment. -/
namespace LTF.RULES.RankTail.MajorWindow
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h plan r top c e : M}

def ValidAt (P : M → Prop) (h r c e : M) :=
  Assignment.Admissible (names h) e →
    (∀ x y a d, c = KeyTruth.instCode x a d →
      WF a → Safe x y a → Subst x y a d →
      Degree (atom 4 x a) r → Truncate.Read P c e) ∧
    (∀ i a b, c = DistGeneral.code i a b →
      WF a → WF b → Absent i a →
      Degree (atom 4 i (atom 3 a b)) r → Truncate.Read P c e) ∧
    (∀ i a, c = atom 4 i a → WF a → Degree (atom 4 i a) r →
      Truncate.Read P c e → Truncate.Read P a e)

def Valid (P : M → Prop) (h plan r : M) :=
  ∀ c e window, Lookup plan r window → lt (pair c e) window →
    ValidAt P h r c e

private theorem atomDef {n : Nat} {a b : (Fin n → M) → M}
    (tag : Nat) (da : DT a) (db : DT b) :
    DT (fun ρ => atom tag (a ρ) (b ρ)) :=
  dt_pair (dt_const (num tag))
    (dt_pair da (dt_pair db (dt_const (num 0))))

private theorem safeDef {n : Nat} {x y a : (Fin n → M) → M}
    (dx : DT x) (dy : DT y) (da : DT a) :
    DP (fun ρ => Safe (x ρ) (y ρ) (a ρ)) :=
  app₂ (RawRec.runDef (M := M) B.Raw.safe)
    (dt_pair dx (dt_pair dy da)) (dt_const (num 1))

private theorem substDef {n : Nat} {x y a d : (Fin n → M) → M}
    (dx : DT x) (dy : DT y) (da : DT a) (dd : DT d) :
    DP (fun ρ => Subst (x ρ) (y ρ) (a ρ) (d ρ)) :=
  app₂ (RawRec.runDef (M := M) B.Raw.subst)
    (dt_pair dx (dt_pair dy da)) dd

private theorem absentDef {n : Nat} {x a : (Fin n → M) → M}
    (dx : DT x) (da : DT a) :
    DP (fun ρ => Absent (x ρ) (a ρ)) := by
  unfold Absent
  exact app₂ (RawRec.runDef (M := M) B.Raw.free)
    (dt_pair dx da) (dt_const (num 0))

private theorem admittedDefined (h : M) :
    Definable (Assignment.Admissible (names h)) := by
  unfold Definable Assignment.Admissible
  apply dp_all
  apply dp_all
  exact dp_imp (Assignment.dpLookup (dt_var 2) (dt_var 1) (dt_var 0))
    (app₁ (Tower.defined h) (dt_var 0))

theorem atDefined (predicate : Definable P) (h : M) :
    Definable₄ (fun r c e (_ : M) => ValidAt P h r c e) := by
  unfold Definable₄ ValidAt
  apply dp_imp (app₁ (admittedDefined h) (dt_var 2))
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    have head : DT (fun ρ : Fin 8 → M => atom 4 (ρ 3) (ρ 1)) :=
      atomDef 4 (dt_var 3) (dt_var 1)
    exact dp_imp (dp_eq (dt_var 5) (atomDef 3 head (dt_var 0)))
      (dp_imp (app₁ NormImages.wfDefined (dt_var 1))
        (dp_imp (safeDef (dt_var 3) (dt_var 2) (dt_var 1))
          (dp_imp (substDef (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0))
            (dp_imp (app₂ KeyDegree.defined head (dt_var 4))
              (app₂ (Truncate.defined predicate) (dt_var 5) (dt_var 6))))))
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_all
    have head : DT (fun ρ : Fin 7 → M => atom 4 (ρ 2) (atom 3 (ρ 1) (ρ 0))) :=
      atomDef 4 (dt_var 2) (atomDef 3 (dt_var 1) (dt_var 0))
    have code : DT (fun ρ : Fin 7 → M => DistGeneral.code (ρ 2) (ρ 1) (ρ 0)) :=
      atomDef 3 head (atomDef 3 (dt_var 1) (atomDef 4 (dt_var 2) (dt_var 0)))
    exact dp_imp (dp_eq (dt_var 4) code)
      (dp_imp (app₁ NormImages.wfDefined (dt_var 1))
        (dp_imp (app₁ NormImages.wfDefined (dt_var 0))
          (dp_imp (absentDef (dt_var 2) (dt_var 1))
            (dp_imp (app₂ KeyDegree.defined head (dt_var 3))
              (app₂ (Truncate.defined predicate) (dt_var 4) (dt_var 5))))))
  · apply dp_all
    apply dp_all
    have head : DT (fun ρ : Fin 6 → M => atom 4 (ρ 1) (ρ 0)) :=
      atomDef 4 (dt_var 1) (dt_var 0)
    exact dp_imp (dp_eq (dt_var 3) head)
      (dp_imp (app₁ NormImages.wfDefined (dt_var 0))
        (dp_imp (app₂ KeyDegree.defined head (dt_var 2))
          (dp_imp (app₂ (Truncate.defined predicate) (dt_var 3) (dt_var 4))
            (app₂ (Truncate.defined predicate) (dt_var 0) (dt_var 4)))))

theorem defined (predicate : Definable P) (h plan : M) :
    Definable (Valid P h plan) := by
  unfold Definable Valid
  apply dp_all
  apply dp_all
  apply dp_all
  exact dp_imp (Assignment.dpLookup (dt_const plan) (dt_var 3) (dt_var 0))
    (dp_imp (dp_lt (dt_pair (dt_var 2) (dt_var 1)) (dt_var 0))
      (app₄ (R := fun r c e (_ : M) => ValidAt P h r c e)
        (atDefined predicate h) (dt_var 3) (dt_var 2) (dt_var 1) (dt_const (num 0))))

/-- Leastness ranges only over the actual rank-indexed windows. -/
theorem firstFailure (predicate : Definable P)
    (small : lt r top) (bad : ¬ Valid P h plan r) :
    ∃ q, lt q top ∧ ¬ Valid P h plan q ∧
      ∀ j, lt j q → Valid P h plan j := by
  have negative : Definable (fun q => ¬ Valid P h plan q) := by
    unfold Definable
    exact dp_not (app₁ (defined predicate h plan) (dt_var 0))
  obtain ⟨q,failed,least⟩ := Names.least negative r bad
  have before : le q r := le_of_not_lt (fun earlier => least r earlier bad)
  refine ⟨q,lt_of_le_of_lt before small,failed,?_⟩
  intro j lower
  apply Classical.byContradiction
  exact fun denied => least j lower denied

/-- The raw row code is at most the body code, not its degree.
Containment in every needed lower window remains explicit. -/
theorem lowAt
    (earlier : ∀ q, lt q r → Valid P h plan q)
    (covered : ∀ q, lt q r → ∀ window, Lookup plan q window →
      lt (pair c e) window)
    (admitted : Assignment.Admissible (names h) e) :
    Truncate.LowInstances P e r (S c) ∧
      Truncate.LowDistribution P e r (S c) ∧ Truncate.LowSelf P e r (S c) := by
  have rows (q code : M) (lower : lt q r) (small : lt code (S c)) :
      ValidAt P h q code e := by
    obtain ⟨window,rowAt⟩ := Diagonal.existsLookup plan q
    exact earlier q lower code e window rowAt
      (MultiArchiveMax.pointSmall (lt_succ.mp small) (covered q lower window rowAt))
  refine ⟨?_,?_,?_⟩
  · intro x y a d q small wf safe sub rank lower
    exact ((rows q _ lower small) admitted).1 x y a d rfl wf safe sub rank
  · intro i a b q wa wb absent small rank lower
    exact ((rows q _ lower small) admitted).2.1 i a b rfl wa wb absent rank
  · intro i a q wf small rank lower yes
    exact ((rows q _ lower small) admitted).2.2 i a rfl wf rank yes

theorem lowAtBelow {limit : M}
    (earlier : ∀ q, lt q limit → Valid P h plan q)
    (within : le r limit)
    (covered : ∀ q, lt q r → ∀ window, Lookup plan q window →
      lt (pair c e) window)
    (admitted : Assignment.Admissible (names h) e) :
    Truncate.LowInstances P e r (S c) ∧
      Truncate.LowDistribution P e r (S c) ∧ Truncate.LowSelf P e r (S c) :=
  lowAt (fun q lower => earlier q (lt_of_lt_of_le lower within)) covered admitted

#print axioms atDefined
#print axioms defined
#print axioms firstFailure
#print axioms lowAt
end LTF.RULES.RankTail.MajorWindow
