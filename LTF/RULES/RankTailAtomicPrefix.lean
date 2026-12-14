import LTF.RULES.RankTailTableCode
import LTF.RULES.RankTailPersistent
import LTF.RULES.RankTailAtomic

/-! Correct atomic signs for an entire internal source-pair prefix.
The same finite support is a mask at every challenge. Its normalized
atomic degrees are 7 and 14, even for nonstandard variable names.
Merging this support makes atomic correctness of a joint table a
consequence of its assertions, rather than an extra assumption. -/
namespace LTF.RULES.RankTail.AtomicPrefix
open Laver.Arith (Term)
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h b r cut p s u v c e t : M}

def Atomic (c : M) :=
  ∃ i j, c = atom 0 i j ∨ c = atom 1 i j

def Value (c e : M) :=
  Truncate.Read (Coded.Terminal (num 0)) c e

def Signs (cut p s : M) :=
  (∀ c e, mark p c e ↔ lt (pair c e) cut ∧ Atomic c ∧ Value c e) ∧
  (∀ c e, mark s c e ↔ lt (pair c e) cut ∧ Atomic c ∧ ¬ Value c e)

def Covers (cut p s : M) :=
  ∀ c e, lt (pair c e) cut → Atomic c →
    (Value c e → mark p c e) ∧ (¬ Value c e → mark s c e)

theorem atomicDefined : Definable (Atomic (M := M)) := by
  unfold Definable Atomic atom
  apply dp_ex
  apply dp_ex
  apply dp_or
  · exact dp_eq (dt_var 2) (dt_pair (dt_const (num 0))
      (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))
  · exact dp_eq (dt_var 2) (dt_pair (dt_const (num 1))
      (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))

theorem valueDefined : Definable₂ (Value (M := M)) :=
  Truncate.defined (Coded.terminalDefined (num 0))

private theorem encode {P : M → M → Prop} (defined : Definable₂ P)
    (cut : M) (bounded : ∀ c e, P c e → lt (pair c e) cut) :
    ∃ p, ∀ c e, mark p c e ↔ P c e := by
  let Q := fun index : M => ∃ c e, index = pair c e ∧ P c e
  have definable : Definable Q := by
    unfold Definable Q
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (app₂ defined (dt_var 1) (dt_var 0))
  obtain ⟨p,bits,_⟩ := Names.code_of definable cut (by
    rintro index ⟨c,e,rfl,property⟩
    exact bounded c e property)
  refine ⟨p,?_⟩
  intro c e
  change bit p (pair c e) ↔ P c e
  rw [bits]
  constructor
  · rintro ⟨d,f,equal,property⟩
    obtain ⟨sameCode,sameEnv⟩ := pair_inj equal
    simpa only [← sameCode,← sameEnv] using property
  · exact fun property => ⟨c,e,rfl,property⟩

theorem collect (cut : M) : ∃ p s, Signs cut p s := by
  have positive : Definable₂ (fun c e : M =>
      lt (pair c e) cut ∧ Atomic c ∧ Value c e) := by
    unfold Definable₂
    exact dp_and (dp_lt (dt_pair (dt_var 0) (dt_var 1)) (dt_const cut))
      (dp_and (app₁ atomicDefined (dt_var 0))
        (app₂ valueDefined (dt_var 0) (dt_var 1)))
  have negative : Definable₂ (fun c e : M =>
      lt (pair c e) cut ∧ Atomic c ∧ ¬ Value c e) := by
    unfold Definable₂
    exact dp_and (dp_lt (dt_pair (dt_var 0) (dt_var 1)) (dt_const cut))
      (dp_and (app₁ atomicDefined (dt_var 0))
        (dp_not (app₂ valueDefined (dt_var 0) (dt_var 1))))
  obtain ⟨p,yes⟩ := encode positive cut (fun _ _ hit => hit.1)
  obtain ⟨s,no⟩ := encode negative cut (fun _ _ hit => hit.1)
  exact ⟨p,s,yes,no⟩

theorem Signs.covers (source : Signs cut p s) : Covers cut p s :=
  fun c e small shape => ⟨fun yes => (source.1 c e).mpr ⟨small,shape,yes⟩,
    fun no => (source.2 c e).mpr ⟨small,shape,no⟩⟩

theorem Covers.mono (source : Covers cut p s) (keep : Free.Includes p s u v) :
    Covers cut u v :=
  fun c e small shape => ⟨fun yes => keep.1 c e ((source c e small shape).1 yes),
    fun no => keep.2 c e ((source c e small shape).2 no)⟩

theorem Signs.atomic (source : Signs cut p s) : AtomicSupport p s :=
  fun c e hit => hit.elim (fun yes => ((source.1 c e).mp yes).2.1)
    (fun no => ((source.2 c e).mp no).2.1)

theorem Signs.mask (source : Signs cut p s) (h b : M) : Mask h b p s := by
  intro c e hit
  have shape := source.atomic c e hit
  have formed : LA2.Checker.WF c := by
    obtain ⟨i,j,equal | equal⟩ := shape
    · exact equal.symm ▸ RawTree.wfEqIntro i j
    · exact equal.symm ▸ RawTree.wfMemIntro i j
  have leaf : Free.Leaf c := by
    obtain ⟨i,j,equal | equal⟩ := shape
    · exact ⟨i,j,.inl equal⟩
    · exact ⟨i,j,.inr (.inl equal)⟩
  refine ⟨formed,leaf,?_,?_⟩
  · intro i j x y left right
    constructor
    · intro equal
      have reading : Value c e ↔ x = y := by
        rw [equal]
        exact Coded.equality (num 0) left right
      exact ⟨fun yes => reading.mp (((source.1 c e).mp yes).2.2),
        fun no same => ((source.2 c e).mp no).2.2 (reading.mpr same)⟩
    · intro equal
      have reading : Value c e ↔ Names.mem x y := by
        rw [equal]
        exact Coded.membership (num 0) left right
      exact ⟨fun yes => reading.mp (((source.1 c e).mp yes).2.2),
        fun no member => ((source.2 c e).mp no).2.2 (reading.mpr member)⟩
  · intro i a degree universal
    obtain ⟨x,y,equal | equal⟩ := shape
    · have clash : (0 : Nat) = 4 :=
        num_inj.mp (pair_inj (equal.symm.trans universal)).1
      cases clash
    · have clash : (1 : Nat) = 4 :=
        num_inj.mp (pair_inj (equal.symm.trans universal)).1
      cases clash

private theorem firstNil (i : M) : Aliases.First (num 0) (num 0) i (num 0) := by
  refine ⟨.inr ⟨?_,?_,num 1,Assignment.nilValue i,Assignment.nilValue (num 0)⟩,?_⟩
  · exact fun hit => not_lt_zero _ (Names.bit_lt hit)
  · exact fun hit => not_lt_zero _ (Names.bit_lt hit)
  · intro k impossible
    exact (not_lt_zero _ impossible).elim

private theorem eqNumeral : atom 0 (num 0) (num 0) = (num 7 : M) :=
  sound (A.Outer.norm (Choice.atomT 0 (.num 0) (.num 0) : Term 0)) Fin.elim0

private theorem memNumeral : atom 1 (num 0) (num 0) = (num 14 : M) :=
  sound (A.Outer.norm (Choice.atomT 1 (.num 0) (.num 0) : Term 0)) Fin.elim0

theorem equalityDegree (i j : M) : Degree (atom 0 i j) (num 7) := by
  have graph : Degree (atom 0 i j) (atom 0 (num 0) (num 0)) :=
    Norm.record (Norm.empty (num 0))
      (.inr ⟨i,j,num 0,num 0,.inl ⟨firstNil i,firstNil j,.inl ⟨rfl,rfl⟩⟩⟩)
  rwa [eqNumeral] at graph

theorem membershipDegree (i j : M) : Degree (atom 1 i j) (num 14) := by
  have graph : Degree (atom 1 i j) (atom 1 (num 0) (num 0)) :=
    Norm.record (Norm.empty (num 0))
      (.inr ⟨i,j,num 0,num 0,.inl ⟨firstNil i,firstNil j,.inr ⟨rfl,rfl⟩⟩⟩)
  rwa [memNumeral] at graph

theorem family (shape : Atomic c) : RankSlice.Family (num 16) c := by
  obtain ⟨i,j,equal | equal⟩ := shape
  · subst c
    exact ⟨RawTree.wfEqIntro i j,num 7,equalityDegree i j,
      sound (A.Outer.ltNum (n := 0) (Γ := []) (by decide : 7 < 16)) Fin.elim0⟩
  · subst c
    exact ⟨RawTree.wfMemIntro i j,num 14,membershipDegree i j,
      sound (A.Outer.ltNum (n := 0) (Γ := []) (by decide : 14 < 16)) Fin.elim0⟩

theorem Signs.closed (source : Signs cut p s) (large : le (num 16) r) :
    RankPersistent.Closed r p s :=
  fun c e hit => (family (source.atomic c e hit)).mono large

theorem Signs.ranked (source : Signs cut p s) (h : M) (large : le (num 16) r) :
    RankedLive h r p s := by
  intro b
  exact ⟨p,s,source.mask h b,⟨fun _ _ hit => hit,fun _ _ hit => hit⟩,
    source.closed large⟩

/-- Atomic signs are added to the fixed seed, then retained by every
later actual response. No joint table is chosen in this construction. -/
theorem attachRanked (source : RankedLive h r p s)
    (large : le (num 16) r) (cut : M) :
    ∃ u v, RankedLive h r u v ∧ Free.Includes p s u v ∧ Covers cut u v := by
  obtain ⟨a,d,atoms⟩ := collect cut
  obtain ⟨u,v,live,old,new⟩ := source.merge (atoms.ranked h large)
  exact ⟨u,v,live,old,atoms.covers.mono new⟩

/-- An actual response can be enlarged without imposing a rank bound
on its parent rows. The atomic assertions survive its later body slice. -/
theorem attachMask (source : Mask h b p s) (cut : M) :
    ∃ u v, Mask h b u v ∧ Free.Includes p s u v ∧ Covers cut u v := by
  obtain ⟨a,d,atoms⟩ := collect cut
  obtain ⟨u,v,mask,old,new⟩ :=
    _root_.LTF.RULES.RankTail.merge source (atoms.mask h b)
  exact ⟨u,v,mask,old,atoms.covers.mono new⟩

theorem Covers.slice (source : Covers cut p s)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (large : le (num 16) r) : Covers cut u v := by
  intro c e small shape
  have member := (family shape).mono large
  have old := source c e small shape
  exact ⟨fun yes => left.keeps member (old.1 yes),
    fun no => right.keeps member (old.2 no)⟩

theorem Covers.read (source : Covers cut p s)
    (table : GlobalFiniteTable h p s cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) (shape : Atomic c) :
    mark t c e ↔ Value c e := by
  have signs := table.asserts admitted small
  have asserted := source c e small shape
  constructor
  · intro hit
    apply Classical.byContradiction
    intro falseValue
    exact signs.2 (asserted.2 falseValue) hit
  · exact fun value => signs.1 (asserted.1 value)

/-- This is exactly the atomic premise of the finite table encoder.
Both true and false atomic cases follow from actual marked assertions. -/
theorem Covers.tableAtoms (source : Covers cut p s)
    (table : GlobalFiniteTable h p s cut t) : Coded.TableAtoms h cut t := by
  intro i j e x y admitted left right
  constructor
  · intro small
    exact (source.read table admitted small ⟨i,j,.inl rfl⟩).trans
      (Coded.equality (num 0) left right)
  · intro small
    exact (source.read table admitted small ⟨i,j,.inr rfl⟩).trans
      (Coded.membership (num 0) left right)

#print axioms collect
#print axioms equalityDegree
#print axioms membershipDegree
#print axioms Signs.ranked
#print axioms attachRanked
#print axioms attachMask
#print axioms Covers.tableAtoms
end LTF.RULES.RankTail.AtomicPrefix
