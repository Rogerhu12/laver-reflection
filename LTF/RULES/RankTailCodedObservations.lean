import LTF.RULES.RankTailCodedCandidate
import LTF.RULES.RankTailMajorWindow
import LTF.RULES.Definable3

/-! The observations of a coded candidate are the actual three raw
rule families at each degree window, followed by its universal-key
truths at that same degree. All predicates are uniform in the code. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (negCode)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]

private theorem lawsDefined : Definable₂ (Free.Laws (M := M)) := by
  unfold Definable₂ Free.Laws negCode atom
  repeat' first
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

private theorem tableUniform :
    Definable₃ (fun z k t : M => BooleanValue.Table (Terminal z) k t) := by
  unfold Definable₃ BooleanValue.Table
  apply dp_and (app₂ lawsDefined (dt_var 1) (dt_var 2))
  apply dp_all
  exact dp_imp (dp_lt (dt_var 0) (dt_var 2))
    (dp_imp (app₁ BooleanValue.terminalDef (dt_var 0))
      (dp_iff (dp_bit (dt_var 3) (dt_var 0))
        (app₂ terminalUniform (dt_var 1) (dt_var 0))))

theorem readUniform :
    Definable₃ (fun z c e : M => Truncate.Read (Terminal z) c e) := by
  unfold Definable₃ Truncate.Read BooleanValue.Truth
  apply dp_ex
  apply dp_and
  · exact app₄ Key.defGraph (dt_const (num 0))
      (dt_var 3) (dt_var 2) (dt_var 0)
  · apply dp_ex
    exact dp_and
      (app₃ tableUniform (dt_var 2)
        (dt_add (dt_var 1) (dt_const (num 1))) (dt_var 0))
      (dp_bit (dt_var 0) (dt_var 1))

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

theorem atUniform (h : M) :
    Definable₄ (fun z r c e : M => MajorWindow.ValidAt (Terminal z) h r c e) := by
  unfold Definable₄ MajorWindow.ValidAt
  apply dp_imp (app₁ (admittedDefined h) (dt_var 3))
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    have head : DT (fun ρ : Fin 8 → M => atom 4 (ρ 3) (ρ 1)) :=
      atomDef 4 (dt_var 3) (dt_var 1)
    exact dp_imp (dp_eq (dt_var 6) (atomDef 3 head (dt_var 0)))
      (dp_imp (app₁ NormImages.wfDefined (dt_var 1))
        (dp_imp (safeDef (dt_var 3) (dt_var 2) (dt_var 1))
          (dp_imp (substDef (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0))
            (dp_imp (app₂ KeyDegree.defined head (dt_var 5))
              (app₃ readUniform (dt_var 4) (dt_var 6) (dt_var 7))))))
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_all
    have head : DT (fun ρ : Fin 7 → M => atom 4 (ρ 2) (atom 3 (ρ 1) (ρ 0))) :=
      atomDef 4 (dt_var 2) (atomDef 3 (dt_var 1) (dt_var 0))
    have code : DT (fun ρ : Fin 7 → M => DistGeneral.code (ρ 2) (ρ 1) (ρ 0)) :=
      atomDef 3 head (atomDef 3 (dt_var 1) (atomDef 4 (dt_var 2) (dt_var 0)))
    exact dp_imp (dp_eq (dt_var 5) code)
      (dp_imp (app₁ NormImages.wfDefined (dt_var 1))
        (dp_imp (app₁ NormImages.wfDefined (dt_var 0))
          (dp_imp (absentDef (dt_var 2) (dt_var 1))
            (dp_imp (app₂ KeyDegree.defined head (dt_var 4))
              (app₃ readUniform (dt_var 3) (dt_var 5) (dt_var 6))))))
  · apply dp_all
    apply dp_all
    have head : DT (fun ρ : Fin 6 → M => atom 4 (ρ 1) (ρ 0)) :=
      atomDef 4 (dt_var 1) (dt_var 0)
    exact dp_imp (dp_eq (dt_var 4) head)
      (dp_imp (app₁ NormImages.wfDefined (dt_var 0))
        (dp_imp (app₂ KeyDegree.defined head (dt_var 3))
          (dp_imp (app₃ readUniform (dt_var 2) (dt_var 4) (dt_var 5))
            (app₃ readUniform (dt_var 2) (dt_var 0) (dt_var 5)))))

theorem validUniform (h plan : M) :
    Definable₂ (fun z r : M => MajorWindow.Valid (Terminal z) h plan r) := by
  unfold Definable₂ MajorWindow.Valid
  apply dp_all
  apply dp_all
  apply dp_all
  exact dp_imp (Assignment.dpLookup (dt_const plan) (dt_var 4) (dt_var 0))
    (dp_imp (dp_lt (dt_pair (dt_var 2) (dt_var 1)) (dt_var 0))
      (app₄ (atUniform h) (dt_var 3) (dt_var 4) (dt_var 2) (dt_var 1)))

def UniversalAt (r key : M) :=
  Truncate.Universal key ∧ ∃ c e, WF c ∧
    Key.Graph (num 0) e c key ∧ Degree c r

theorem universalAtDefined : Definable₂ (UniversalAt (M := M)) := by
  unfold Definable₂ UniversalAt
  apply dp_and (app₁ Truncate.universalDefined (dt_var 1))
  apply dp_ex
  apply dp_ex
  exact dp_and (app₁ NormImages.wfDefined (dt_var 1))
    (dp_and (app₄ Key.defGraph (dt_const (num 0))
      (dt_var 0) (dt_var 1) (dt_var 3))
      (app₂ KeyDegree.defined (dt_var 1) (dt_var 2)))

def Observation (h plan z index : M) :=
  ∃ r col, index = pair r col ∧
    ((col = num 0 ∧ MajorWindow.Valid (Terminal z) h plan r) ∨
      ∃ key, col = S key ∧ UniversalAt r key ∧ Terminal z key)

theorem observationDefined (h plan : M) :
    Definable₂ (Observation (M := M) h plan) := by
  unfold Definable₂ Observation
  apply dp_ex
  apply dp_ex
  apply dp_and (dp_eq (dt_var 3) (dt_pair (dt_var 1) (dt_var 0)))
  apply dp_or
  · exact dp_and (dp_eq (dt_var 0) (dt_const (num 0)))
      (app₂ (validUniform h plan) (dt_var 2) (dt_var 1))
  · apply dp_ex
    exact dp_and (dp_eq (dt_var 1)
      (dt_add (dt_var 0) (dt_const (num 1))))
      (dp_and (app₂ universalAtDefined (dt_var 2) (dt_var 0))
        (app₂ terminalUniform (dt_var 3) (dt_var 0)))

variable {h plan z r col key : M}

theorem observationAtPair :
    Observation h plan z (pair r col) ↔
      (col = num 0 ∧ MajorWindow.Valid (Terminal z) h plan r) ∨
        ∃ key, col = S key ∧ UniversalAt r key ∧ Terminal z key := by
  constructor
  · rintro ⟨q,d,equal,yes⟩
    obtain ⟨sameR,sameC⟩ := pair_inj equal
    subst q d
    exact yes
  · exact fun yes => ⟨r,col,rfl,yes⟩

theorem observationRules :
    Observation h plan z (pair r (num 0)) ↔
      MajorWindow.Valid (Terminal z) h plan r := by
  rw [observationAtPair]
  constructor
  · rintro (⟨_,yes⟩ | ⟨key,equal,_,_⟩)
    · exact yes
    · exact (succ_ne_zero key equal.symm).elim
  · exact fun yes => .inl ⟨rfl,yes⟩

theorem observationKey :
    Observation h plan z (pair r (S key)) ↔
      UniversalAt r key ∧ Terminal z key := by
  rw [observationAtPair]
  constructor
  · rintro (⟨equal,_⟩ | ⟨other,equal,degree,yes⟩)
    · exact (succ_ne_zero key equal).elim
    · have same : key = other := succ_inj equal
      subst other
      exact ⟨degree,yes⟩
  · exact fun yes => .inr ⟨key,rfl,yes⟩

#print axioms readUniform
#print axioms atUniform
#print axioms observationDefined
#print axioms observationRules
#print axioms observationKey
end LTF.RULES.RankTail.Coded
