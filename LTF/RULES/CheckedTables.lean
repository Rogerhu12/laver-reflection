import LTF.RULES.ArchiveTable
import LTF.RULES.ExtendibleTables

/-! A concrete downward-closed family of original-support tables
satisfying all actual raw logical laws. Its nonemptiness is proved by
the single archive construction, not included as a field or hypothesis. -/
namespace LTF.RULES.CheckedTables
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {p s e k l t h : M}

def ReflexiveLaw (k t : M) := ∀ x, lt (atom 0 x x) k → bit t (atom 0 x x)

def Family (p s e k t : M) :=
  Free.Compatible p s k e t ∧
  KeyTruth.InstLaw k t ∧ CheckedRules.CheckedDistLaw k t ∧
  EqualityCompletion.Law k t ∧ ArchiveTable.CheckedSelfLaw k t ∧ ReflexiveLaw k t

theorem originalDefined (p s e : M) :
    Definable₂ (fun k t => Free.Compatible p s k e t) := by
  unfold Definable₂ Free.Compatible Free.Laws negCode atom
  repeat' first
    | apply dp_mark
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

private theorem atomDef {n : Nat} {a b : (Fin n → M) → M}
    (tag : Nat) (da : DT a) (db : DT b) :
    DT (fun ρ => atom tag (a ρ) (b ρ)) :=
  dt_pair (dt_const (num tag))
    (dt_pair da (dt_pair db (dt_const (num 0))))

private theorem safeDef {n : Nat} {x y a : (Fin n → M) → M}
    (dx : DT x) (dy : DT y) (da : DT a) :
    DP (fun ρ => LA2.Checker.Safe (x ρ) (y ρ) (a ρ)) :=
  app₂ (RawRec.runDef (M := M) B.Raw.safe)
    (dt_pair dx (dt_pair dy da)) (dt_const (num 1))

private theorem substDef {n : Nat} {x y a d : (Fin n → M) → M}
    (dx : DT x) (dy : DT y) (da : DT a) (dd : DT d) :
    DP (fun ρ => LA2.Checker.Subst (x ρ) (y ρ) (a ρ) (d ρ)) :=
  app₂ (RawRec.runDef (M := M) B.Raw.subst)
    (dt_pair dx (dt_pair dy da)) dd

theorem instDefined : Definable₂ (KeyTruth.InstLaw (M := M)) := by
  unfold Definable₂ KeyTruth.InstLaw
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  have code : DT (fun ρ : Fin 6 → M => KeyTruth.instCode (ρ 3) (ρ 1) (ρ 0)) :=
    atomDef 3 (atomDef 4 (dt_var 3) (dt_var 1)) (dt_var 0)
  exact dp_imp (dp_lt code (dt_var 4))
    (dp_imp (app₁ NormImages.wfDefined (dt_var 1))
      (dp_imp (safeDef (dt_var 3) (dt_var 2) (dt_var 1))
        (dp_imp (substDef (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0))
          (dp_bit (dt_var 5) code))))

theorem equalityDefined : Definable₂ (EqualityCompletion.Law (M := M)) := by
  unfold Definable₂ EqualityCompletion.Law
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  have code : DT (fun ρ : Fin 6 → M => Norm.substitution (ρ 3) (ρ 2) (ρ 1) (ρ 0)) :=
    atomDef 3 (atomDef 0 (dt_var 3) (dt_var 2))
      (atomDef 3 (dt_var 1) (dt_var 0))
  exact dp_imp (dp_lt code (dt_var 4))
    (dp_imp (app₁ NormImages.wfDefined (dt_var 1))
      (dp_imp (safeDef (dt_var 3) (dt_var 2) (dt_var 1))
        (dp_imp (substDef (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0))
          (dp_bit (dt_var 5) code))))

theorem selfDefined : Definable₂ (ArchiveTable.CheckedSelfLaw (M := M)) := by
  unfold Definable₂ ArchiveTable.CheckedSelfLaw atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_imp
    | apply dp_all

theorem reflexiveDefined : Definable₂ (ReflexiveLaw (M := M)) := by
  unfold Definable₂ ReflexiveLaw atom
  repeat' first
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_imp
    | apply dp_all

theorem defined (p s e : M) : Definable₂ (Family p s e) := by
  unfold Definable₂ Family
  apply dp_and
  · exact app₂ (originalDefined p s e) (dt_var 0) (dt_var 1)
  apply dp_and
  · exact app₂ instDefined (dt_var 0) (dt_var 1)
  apply dp_and
  · exact app₂ CheckedRules.defined (dt_var 0) (dt_var 1)
  apply dp_and
  · exact app₂ equalityDefined (dt_var 0) (dt_var 1)
  apply dp_and
  · exact app₂ selfDefined (dt_var 0) (dt_var 1)
  · exact app₂ reflexiveDefined (dt_var 0) (dt_var 1)

theorem Family.restrict (table : Family p s e k t) (small : le l k) :
    Family p s e l t := by
  refine ⟨table.1.restrict small,?_,?_,?_,?_,?_⟩
  · intro x y a d low wf safe run
    exact table.2.1 x y a d (lt_of_lt_of_le low small) wf safe run
  · intro x a b wa wb absent low
    exact table.2.2.1 x a b wa wb absent (lt_of_lt_of_le low small)
  · intro x y a d low wf safe run
    exact table.2.2.2.1 x y a d (lt_of_lt_of_le low small) wf safe run
  · intro x a wf low yes
    exact table.2.2.2.2.1 x a wf (lt_of_lt_of_le low small) yes
  · intro x low
    exact table.2.2.2.2.2 x (lt_of_lt_of_le low small)

theorem Family.pull {a b : M} (table : Family p s e k t)
    (keep : Free.Includes a b p s) : Family a b e k t :=
  ⟨table.1.pull keep,table.2⟩

theorem closed : ExtendibleTables.Closed (Family p s e) :=
  fun small table => table.restrict small

theorem Family.logical {o c : M} (table : Family p s e k t)
    (checked : LA2.Checker.Cases o c) (small : lt c k) : bit t c :=
  CheckedRules.logical table.1.1 table.2.1 table.2.2.1 table.2.2.2.1
    table.2.2.2.2.2 checked small

/-- The same archive-produced table supplies all six components,
including all atomic reflexivity instances in this prefix. -/
theorem inhabited (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, Family p s e cut t := by
  obtain ⟨t,original,inst,dist,equality,self,logical⟩ :=
    ArchiveTable.checked old admitted cut
  exact ⟨t,original,inst,dist,equality,self,
    fun x small => logical _ _ (LA2.Checker.Cases.refl x) small⟩

/-- The selected table has genuine continuations at every later
internal cutoff. No arbitrary law table is claimed to extend. -/
theorem complete (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, Family p s e cut t ∧
      ExtendibleTables.Extendible (Family p s e) cut t :=
  ExtendibleTables.complete (defined p s e) closed (inhabited old admitted) cut

theorem extendPrefix (stable : ExtendibleTables.Extendible (Family p s e) k t) (cut : M) :
    ∃ u, Family p s e cut u ∧ ExtendibleTables.Prefix k t u ∧
      ExtendibleTables.Extendible (Family p s e) cut u :=
  ExtendibleTables.Extendible.extend (defined p s e) closed stable cut

#print axioms defined
#print axioms inhabited
#print axioms complete
#print axioms extendPrefix
end LTF.RULES.CheckedTables
