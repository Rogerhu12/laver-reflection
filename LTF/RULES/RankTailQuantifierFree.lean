import LTF.RULES.RankTailActualTruth
import LTF.RULES.RankTailGen
import LTF.RULES.DistRank

/-! A genuine rank cut for quantifier-free response bodies. The
internal Boolean certificate Hull 16 has only atomic leaves. Its
value is therefore fixed by actual lookup and membership, even when
the complete Boolean code has arbitrarily large degree.

An eventual response in one actual atomic family is read back to
this fixed value. Finite atomic supports then construct a real
strict-tail universal certificate. The construction does not claim
that adding the certificate preserves a previously chosen prefix. -/
namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode Next)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
open AtomicPrefix (Atomic Value)
variable {M : Type} [Ops M] [IsPA M]
variable {h r ceiling i a b c e cut row p s t k old seedP seedS : M}
variable {F : M → M → Prop}

/-- This is an internal finite Boolean visit certificate, not a
standard-syntax predicate or an external recursion on formulas. -/
def Form (c : M) := RankBoolean.Hull (num 16) c

theorem defined : Definable (Form (M := M)) :=
  RankBoolean.defined (num 16)

theorem formed (member : Form c) : WF c :=
  RankBoolean.formed member

theorem leafAtomic (member : Form c) (leaf : Free.Leaf c) : Atomic c := by
  obtain ⟨i,a,equal | equal | equal⟩ := leaf
  · exact ⟨i,a,.inl equal⟩
  · exact ⟨i,a,.inr equal⟩
  · obtain ⟨_,q,degree,small⟩ := RankBoolean.leafFamily member
      ⟨i,a,.inr (.inr equal)⟩
    have lower := universalDegreeLower (equal ▸ degree)
    exact (lt_irrefl (num 16) (lt_of_le_of_lt lower small)).elim

/-- Any Boolean table that reads the actual atoms has the same value
on every quantifier-free code in its prefix. No universal law or
completion hypothesis is used here. -/
theorem localRead (laws : Free.Laws cut row)
    (atoms : ∀ d, Atomic d → lt d cut → (bit row d ↔ Value d e))
    (member : Form c) (small : lt c cut) :
    bit row c ↔ Value c e := by
  let P := fun d : M => Form d → lt d cut → (bit row d ↔ Value d e)
  have dp : Definable P := by
    unfold Definable P
    exact dp_imp (app₁ defined (dt_var 0))
      (dp_imp (dp_lt (dt_var 0) (dt_const cut))
        (dp_iff (dp_bit (dt_const row) (dt_var 0))
          (app₂ AtomicPrefix.valueDefined (dt_var 0) (dt_const e))))
  suffices P c from this member small
  apply strong_induction_on c dp
  intro d ih member small
  obtain ⟨x,y,kind⟩ := RawTree.wfCases (formed member)
  rcases kind with rfl | rfl | ⟨rfl,wx⟩ | ⟨rfl,wx,wy⟩ | ⟨rfl,wy⟩
  · exact atoms _ ⟨x,y,.inl rfl⟩ small
  · exact atoms _ ⟨x,y,.inr rfl⟩ small
  · have child : Form x := RankBoolean.negative member
    exact ((laws _ small x).1 rfl).trans
      ((not_congr (ih x (Choice.negSmall x) child
        (lt_trans (Choice.negSmall x) small))).trans
        (Truncate.negation (Coded.terminalDefined (num 0)) x e).symm)
  · have children := RankBoolean.implication member
    exact ((laws _ small x).2 y rfl).trans
      ((imp_congr
        (ih x (Choice.leftSmall 3 x y) children.1
          (lt_trans (Choice.leftSmall 3 x y) small))
        (ih y (Choice.rightSmall 3 x y) children.2
          (lt_trans (Choice.rightSmall 3 x y) small))).trans
        (Truncate.implication (Coded.terminalDefined (num 0)) x y e).symm)
  · obtain ⟨u,v,equal | equal⟩ :=
      leafAtomic member ⟨x,y,.inr (.inr rfl)⟩
    · have clash : (4 : Nat) = 0 := num_inj.mp (pair_inj equal).1
      omega
    · have clash : (4 : Nat) = 1 := num_inj.mp (pair_inj equal).1
      omega

/-- The atomic support is genuinely finite and fixes both signs.
It forces the Boolean value in every actual local checked table. -/
theorem atomicForce (member : Form c)
    (covers : AtomicPrefix.Covers (S (pair c e)) p s) :
    LocalForces p s c e (Value c e) := by
  intro row table
  apply localRead table.1.1 _ member (lt_succ_self c)
  intro d shape small
  have point : lt (pair d e) (S (pair c e)) :=
    MultiArchiveMax.pointSmall (lt_succ.mp small) (lt_succ_self (pair c e))
  have asserted := covers d e point shape
  have actual := table.1.2 d small
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact actual.2 (asserted.2 no) yes
  · exact fun yes => actual.1 (asserted.1 yes)

theorem actualRead
    (table : GlobalFiniteTable h p s cut t)
    (atoms : AtomicResponses.AtomicTable h cut t)
    (member : Form c)
    (typed : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) : mark t c e ↔ Value c e := by
  obtain ⟨row,localTable,matching⟩ := table.1 c e typed small
  apply (matching c (lt_succ_self c)).symm.trans
  apply localRead localTable.1.1 _ member (lt_succ_self c)
  intro d shape lower
  have point := MultiArchiveMax.pointSmall (lt_succ.mp lower) small
  exact (matching d lower).trans (atoms d e shape typed point)

/-- Eventual truth is consumed in exactly the supplied family. Its
stable prefix supplies a real sufficiently large member; no change
of family or vacuous response is used. -/
theorem eventualValue
    (actual : ∀ bound table, F bound table →
      AtomicResponses.Family h ceiling seedP seedS bound table)
    (stable : ExtendibleTables.Extendible F k old)
    (response : RelativeResponses.EventuallyTrue F k old c e)
    (member : Form c)
    (typed : Assignment.Admissible (names h) e) : Value c e := by
  obtain ⟨threshold,ready⟩ := response
  let query := S (pair c e)
  let bound := add k (add threshold query)
  have historyRoom : le k bound := le_add_right k (add threshold query)
  have rest : le (add threshold query) bound := le_add_left k (add threshold query)
  have thresholdRoom : le threshold bound :=
    le_trans (le_add_right threshold query) rest
  have point : lt (pair c e) bound :=
    lt_of_lt_of_le (lt_succ_self _) (le_trans (le_add_left threshold query) rest)
  obtain ⟨table,good,matching⟩ := stable bound historyRoom
  have family := actual bound table good
  obtain ⟨p,s,u,v,_,_,_,_,joint⟩ := family.1
  exact (actualRead joint family.2 member typed point).mp
    (ready bound table thresholdRoom good matching)

/-- Every true response is represented by actual atomic masks below
the parent degree. The universal mark is fixed across all challenges. -/
theorem universalFromValues (member : Form a)
    (rank : Degree (atom 4 i a) r)
    (responses : ∀ value updated, names h value → Next e i value updated →
      Value a updated) :
    ∃ p, RankedLive h (S r) p (num 0) ∧ mark p (atom 4 i a) e ∧
      LocalForces p (num 0) (atom 4 i a) e True := by
  have good (value : M) (domain : names h value)
      (updated : M) (next : Next e i value updated) (challenge : M) :
      ∃ p s, Mask h challenge p s ∧ RankPersistent.Closed r p s ∧
        LocalForces p s a updated True := by
    obtain ⟨p,s,signs⟩ := AtomicPrefix.collect (S (pair a updated))
    have forcing := atomicForce member signs.covers
    refine ⟨p,s,signs.mask h challenge,
      signs.closed (universalDegreeLower rank),?_⟩
    intro row table
    exact (forcing row table).trans
      (iff_of_true (responses value updated domain next) trivial)
  obtain ⟨p,_,marked,forced,ranked⟩ := genLower (formed member) rank good
  exact ⟨p,ranked,marked,forced⟩

/-- Quantifier-free bodies admit the missing response-to-certificate
rank cut. The resulting support is new; no old prefix extension is
silently asserted. -/
theorem respondsParent
    (actual : ∀ bound table, F bound table →
      AtomicResponses.Family h ceiling seedP seedS bound table)
    (stable : ExtendibleTables.Extendible F k old)
    (response : RelativeResponses.Responds F h k old i a e)
    (member : Form a) (rank : Degree (atom 4 i a) r)
    (typed : Assignment.Admissible (names h) e) :
    ∃ p, RankedLive h (S r) p (num 0) ∧ mark p (atom 4 i a) e ∧
      LocalForces p (num 0) (atom 4 i a) e True := by
  apply universalFromValues member rank
  intro value updated domain next
  exact eventualValue actual stable (response value updated domain next)
    member (Assignment.preserves typed domain next.1)

/-- A genuine positive distribution parent and a true fresh guard in
one stable actual family produce a real lower-degree target source
when the target body is quantifier-free. The guard itself may contain
quantifiers and its full degree need not be below the target degree. -/
theorem distributionParent
    (actual : ∀ bound table, F bound table →
      AtomicResponses.Family h ceiling seedP seedS bound table)
    (stable : ExtendibleTables.Extendible F k old)
    (parent : mark seedP (atom 4 i (atom 3 a b)) e)
    (major : Degree (atom 4 i (atom 3 a b)) r) (room : le r ceiling)
    (wa : WF a) (absent : Absent i a) (member : Form b)
    (typed : Assignment.Admissible (names h) e)
    (point : lt (pair a e) k) (condition : mark old a e) :
    ∃ p, RankedLive h r p (num 0) ∧ mark p (atom 4 i b) e ∧
      LocalForces p (num 0) (atom 3 a (atom 4 i b)) e True := by
  have parentResponse : RelativeResponses.Responds F h k old i (atom 3 a b) e := by
    intro value updated domain next
    obtain ⟨bound,ready⟩ :=
      AtomicResponses.parentRespondsBelow
        (h := h) (r := ceiling) (seedP := seedP) (seedS := seedS)
        (k := k) (t := old) parent major room typed value updated domain next
    exact ⟨bound,fun cut table large good matching =>
      ready cut table large (actual cut table good) matching⟩
  have response := RelativeResponses.Responds.drop actual parentResponse
    wa absent typed point condition
  obtain ⟨q,rank⟩ := KeyDegree.total (atom 4 i b)
  obtain ⟨p,ranked,marked,_⟩ :=
    respondsParent actual stable response member rank typed
  have lower : le (S q) r := succ_le_of_lt (DistRank.targetBelow major rank)
  have target : RankedLive h r p (num 0) := by
    intro challenge
    obtain ⟨u,v,mask,keep,closed⟩ := ranked challenge
    exact ⟨u,v,mask,keep,fun c f hit => (closed c f hit).mono lower⟩
  refine ⟨p,target,marked,?_⟩
  intro table compatible
  have top := lt_succ_self (atom 3 a (atom 4 i b))
  have right := lt_trans (Choice.rightSmall 3 a (atom 4 i b)) top
  have yes := (compatible.1.2 (atom 4 i b) right).1 marked
  exact iff_of_true ((compatible.1.imp top).mpr (fun _ => yes)) trivial

#print axioms localRead
#print axioms atomicForce
#print axioms actualRead
#print axioms universalFromValues
#print axioms respondsParent
#print axioms distributionParent
end LTF.RULES.RankTail.QuantifierFree
