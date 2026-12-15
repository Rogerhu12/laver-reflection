import LTF.RULES.RankTailCodedCandidate
import LTF.RULES.RankTailTable
import LTF.RULES.MultiArchiveMax

/-! Encode a real coherent finite table with genuine atomic values.
Atomic correctness is explicit, not inferred from unmarked entries. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (negCode)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s cut t bound z c e key : M}

def TableAtoms (h cut t : M) :=
  ∀ i j e x y, Assignment.Admissible (names h) e →
    Lookup e i x → Lookup e j y →
    (lt (pair (atom 0 i j) e) cut → (mark t (atom 0 i j) e ↔ x = y)) ∧
    (lt (pair (atom 1 i j) e) cut → (mark t (atom 1 i j) e ↔ Names.mem x y))

def UniversalHit (h cut t key : M) :=
  ∃ i a e, lt (pair (atom 4 i a) e) cut ∧ WF a ∧
    Assignment.Admissible (names h) e ∧
    Key.Graph (num 0) e (atom 4 i a) key ∧ mark t (atom 4 i a) e

theorem hitDefined (h cut t : M) : Definable (UniversalHit h cut t) := by
  unfold Definable UniversalHit atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_ex

private theorem tableNegative {a : M}
    (table : GlobalFiniteTable h p s cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair (negCode a) e) cut) :
    mark t (negCode a) e ↔ ¬ mark t a e := by
  obtain ⟨v,family,matching⟩ := table.1 (negCode a) e admitted small
  have top := lt_succ_self (negCode a)
  have child := lt_trans (Choice.negSmall a) top
  exact (matching _ top).symm.trans
    (((family.1.1 _ top a).1 rfl).trans (not_congr (matching a child)))

private theorem tableImplication {a b : M}
    (table : GlobalFiniteTable h p s cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair (atom 3 a b) e) cut) :
    mark t (atom 3 a b) e ↔ (mark t a e → mark t b e) := by
  obtain ⟨v,family,matching⟩ := table.1 (atom 3 a b) e admitted small
  have top := lt_succ_self (atom 3 a b)
  have left := lt_trans (Choice.leftSmall 3 a b) top
  have right := lt_trans (Choice.rightSmall 3 a b) top
  exact (matching _ top).symm.trans
    (((family.1.1 _ top a).2 b rfl).trans
      (imp_congr (matching a left) (matching b right)))

theorem universalTable {i a : M}
    (table : GlobalFiniteTable h p s cut t)
    (bits : ∀ key, bit z key ↔ UniversalHit h cut t key)
    (formed : WF a) (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair (atom 4 i a) e) cut) :
    Truncate.Read (Terminal z) (atom 4 i a) e ↔ mark t (atom 4 i a) e := by
  obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
  have universal := Truncate.universalKey graph
  rw [readLeaf ⟨i,a,.inr (.inr rfl)⟩ graph]
  constructor
  · rintro (atomic | ⟨_,yes⟩)
    · exact (atomicNotUniversal atomic universal).elim
    · obtain ⟨j,b,f,otherSmall,otherWF,otherAdmitted,otherGraph,hit⟩ :=
        (bits key).mp yes
      exact (table.2 (atom 4 j b) f (atom 4 i a) e key
        otherSmall small (RawTree.wfAllIntro j otherWF) (RawTree.wfAllIntro i formed)
        otherAdmitted admitted otherGraph graph).mp hit
  · exact fun yes => .inr ⟨universal,(bits key).mpr
      ⟨i,a,e,small,formed,admitted,graph,yes⟩⟩

theorem tableAgreement
    (table : GlobalFiniteTable h p s cut t) (atoms : TableAtoms h cut t)
    (bits : ∀ key, bit z key ↔ UniversalHit h cut t key)
    (formed : WF c) (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) :
    Truncate.Read (Terminal z) c e ↔ mark t c e := by
  let R := fun c : M => ∀ e, WF c →
    Assignment.Admissible (names h) e → lt (pair c e) cut →
      (Truncate.Read (Terminal z) c e ↔ mark t c e)
  have defined : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_imp
    · exact app₁ NormImages.wfDefined (dt_var 1)
    apply dp_imp
    · exact SelfInner.admittedDef (dt_const h) (dt_var 0)
    apply dp_imp
    · exact dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_const cut)
    exact dp_iff
      (app₂ (Truncate.defined (terminalDefined z)) (dt_var 1) (dt_var 0))
      (dp_mark (dt_const t) (dt_var 1) (dt_var 0))
  suffices R c from this e formed admitted small
  apply strong_induction_on c defined
  intro c ih e formed admitted small
  obtain ⟨i,j,kind⟩ := RawTree.wfCases formed
  rcases kind with rfl | rfl | ⟨rfl,wf⟩ | ⟨rfl,wi,wj⟩ | ⟨rfl,wf⟩
  · obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    exact (equality z left right).trans ((atoms i j e x y admitted left right).1 small).symm
  · obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    exact (membership z left right).trans ((atoms i j e x y admitted left right).2 small).symm
  · have child := MultiArchiveMax.pointSmall (.inl (Choice.negSmall i)) small
    exact (Truncate.negation (terminalDefined z) i e).trans
      ((not_congr (ih i (Choice.negSmall i) e wf admitted child)).trans
        (tableNegative table admitted small).symm)
  · have left := MultiArchiveMax.pointSmall (.inl (Choice.leftSmall 3 i j)) small
    have right := MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 3 i j)) small
    exact (Truncate.implication (terminalDefined z) i j e).trans
      ((imp_congr (ih i (Choice.leftSmall 3 i j) e wi admitted left)
        (ih j (Choice.rightSmall 3 i j) e wj admitted right)).trans
        (tableImplication table admitted small).symm)
  · exact universalTable table bits wf admitted small

/-- The key bound can be fixed before choosing the table. -/
theorem encodeAtBound
    (keys : ∀ c e key, lt (pair c e) cut →
      Key.Graph (num 0) e c key → lt key bound)
    (table : GlobalFiniteTable h p s cut t) (atoms : TableAtoms h cut t) :
    ∃ z, lt z (pow (num 2) bound) ∧
      (∀ key, bit z key ↔ UniversalHit h cut t key) ∧
      ∀ c e, WF c → Assignment.Admissible (names h) e →
        lt (pair c e) cut →
        (Truncate.Read (Terminal z) c e ↔ mark t c e) := by
  obtain ⟨z,small,bits⟩ := boundedCode (hitDefined h cut t) bound (by
    rintro key ⟨i,a,e,point,_,_,graph,_⟩
    exact keys (atom 4 i a) e key point graph)
  exact ⟨z,small,bits,fun c e formed admitted point =>
    tableAgreement table atoms bits formed admitted point⟩

theorem encodeTable (table : GlobalFiniteTable h p s cut t) (atoms : TableAtoms h cut t) :
    ∃ bound z, lt z (pow (num 2) bound) ∧
      ∀ c e, WF c → Assignment.Admissible (names h) e →
        lt (pair c e) cut →
        (Truncate.Read (Terminal z) c e ↔ mark t c e) := by
  obtain ⟨bound,keys⟩ := Key.pointBound cut
  obtain ⟨z,small,_,matching⟩ := encodeAtBound keys table atoms
  exact ⟨bound,z,small,matching⟩

#print axioms hitDefined
#print axioms universalTable
#print axioms tableAgreement
#print axioms encodeAtBound
#print axioms encodeTable
end LTF.RULES.RankTail.Coded
