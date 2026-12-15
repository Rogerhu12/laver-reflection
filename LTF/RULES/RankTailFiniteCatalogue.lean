import LTF.RULES.RankTailFiniteCut
import LTF.RULES.RankTailTruncatedTable
import LTF.RULES.RankTailTable
import LTF.RULES.MultiArchiveMax

/-! An actual finite catalogue of the raw universal clauses.
A valuation satisfying this internally coded catalogue, the literal
support signs and atomic equality constructs a full GlobalFiniteTable.
The completion premise is not hidden in the catalogue definition. -/
namespace LTF.RULES.RankTail.FiniteCut
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s r cut rows k e c : M}

def Catalogue (cut rows : M) :=
  ∀ head tail env, At rows head tail env ↔
    lt head cut ∧ lt tail cut ∧ lt env cut ∧ Clause head tail

/-- The catalogue is a genuine finite triple code, with no supplied
enumeration or truth table. -/
theorem catalogue (cut : M) : ∃ rows, Catalogue cut rows := by
  let R := fun z : M => ∃ head tail env,
    z = pair head (pair tail env) ∧
      lt head cut ∧ lt tail cut ∧ lt env cut ∧ Clause head tail
  have defined : Definable R := by
    unfold Definable R
    repeat' first
      | apply app₂ clauseDefined
      | apply dp_lt
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_and
      | apply dp_ex
  obtain ⟨rows,reads,_⟩ := Names.code_of defined (pair cut (pair cut cut)) (by
    rintro z ⟨head,tail,env,rfl,hh,ht,he,_⟩
    exact pair_lt_pair hh (pair_lt_pair ht he))
  refine ⟨rows,?_⟩
  intro head tail env
  constructor
  · intro yes
    obtain ⟨a,b,f,equal,ha,hb,hf,law⟩ :=
      (reads (pair head (pair tail env))).mp yes
    have first := pair_inj equal
    have rest := pair_inj first.2
    simpa only [first.1,rest.1,rest.2] using (And.intro ha ⟨hb,hf,law⟩)
  · intro yes
    exact (reads (pair head (pair tail env))).mpr ⟨head,tail,env,rfl,yes⟩

theorem Catalogue.valid (catalog : Catalogue cut rows) : Valid rows :=
  fun head tail env hit => ((catalog head tail env).mp hit).2.2.2

/-- Consume the actual raw catalogue at a local code cutoff.
Structural degree is only used later by strict truncation. -/
theorem Catalogue.lowLaws (catalog : Catalogue cut rows)
    (predicate : Definable P) (satisfied : Satisfied P rows)
    (room : le k cut) (environment : lt e cut) :
    Truncate.LowInstances P e r k ∧
      Truncate.LowDistribution P e r k ∧ Truncate.LowSelf P e r k := by
  refine ⟨?_,?_,?_⟩
  · intro x y a d q small wf safe sub _ _
    have headSmall : lt (atom 4 x a) cut :=
      lt_of_lt_of_le
        (lt_trans (Choice.leftSmall 3 (atom 4 x a) d) small) room
    have tailSmall : lt d cut :=
      lt_of_lt_of_le
        (lt_trans (Choice.rightSmall 3 (atom 4 x a) d) small) room
    have hit := (catalog (atom 4 x a) d e).mpr
      ⟨headSmall,tailSmall,environment,.inl ⟨x,y,a,rfl,wf,safe,sub⟩⟩
    exact (Patch.implication predicate (atom 4 x a) d e).mpr
      (satisfied _ _ _ hit)
  · intro i a b q wa wb fresh small _ _
    have headSmall : lt (atom 4 i (atom 3 a b)) cut :=
      lt_of_lt_of_le
        (lt_trans (Choice.leftSmall 3 (atom 4 i (atom 3 a b))
          (atom 3 a (atom 4 i b))) small) room
    have tailSmall : lt (atom 3 a (atom 4 i b)) cut :=
      lt_of_lt_of_le
        (lt_trans (Choice.rightSmall 3 (atom 4 i (atom 3 a b))
          (atom 3 a (atom 4 i b))) small) room
    have hit := (catalog (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr
      ⟨headSmall,tailSmall,environment,
        .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,fresh⟩)⟩
    exact (Patch.implication predicate (atom 4 i (atom 3 a b))
      (atom 3 a (atom 4 i b)) e).mpr (satisfied _ _ _ hit)
  · intro i a q wf small _ _ yes
    have headSmall : lt (atom 4 i a) cut := lt_of_lt_of_le small room
    have tailSmall : lt a cut := lt_trans (Choice.rightSmall 4 i a) headSmall
    have hit := (catalog (atom 4 i a) a e).mpr
      ⟨headSmall,tailSmall,environment,.inr (.inr ⟨i,a,rfl,rfl,wf⟩)⟩
    exact satisfied _ _ _ hit yes

/-- This explicitly constructs the pair-coded table and every local
checked projection. The full three raw rule families, substitution,
reflexivity and value-key coherence are included in the result. -/
theorem Catalogue.toJoint (catalog : Catalogue cut rows)
    (predicate : Definable P) (satisfied : Satisfied P rows)
    (atomic : ∀ e, Truncate.AtomicAt P e)
    (closed : RankPersistent.Closed r p s)
    (signs : ∀ c e, Assignment.Admissible (names h) e →
      lt (pair c e) cut →
      (mark p c e → Read P c e) ∧ (mark s c e → ¬ Read P c e)) :
    ∃ t, GlobalFiniteTable h p s cut t := by
  let R := fun z : M => lt z cut ∧
    ∃ c e, z = pair c e ∧ Truncate.Read (Truncate.Terminal P r) c e
  have defined : Definable R := by
    unfold Definable R
    apply dp_and
    · exact dp_lt (dt_var 0) (dt_const cut)
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (app₂ (Truncate.defined (Truncate.terminalDefined predicate r))
        (dt_var 1) (dt_var 0))
  obtain ⟨t,reads,_⟩ := Names.code_of defined cut (fun _ yes => yes.1)
  have marked (c e : M) :
      mark t c e ↔ lt (pair c e) cut ∧
        Truncate.Read (Truncate.Terminal P r) c e := by
    constructor
    · intro yes
      obtain ⟨small,a,f,equal,value⟩ := (reads (pair c e)).mp yes
      have parts := pair_inj equal
      refine ⟨small,?_⟩
      simpa only [parts.1,parts.2] using value
    · rintro ⟨small,value⟩
      exact (reads (pair c e)).mpr ⟨small,c,e,rfl,value⟩
  refine ⟨t,?_,?_⟩
  · intro c e admitted small
    have room : le (S c) cut :=
      succ_le_of_lt (lt_trans (fst_lt_pair c e) small)
    have environment : lt e cut := lt_trans (snd_lt_pair c e) small
    obtain ⟨instances,distributions,own⟩ :=
      catalog.lowLaws predicate satisfied room environment (r := r)
    have localSigns : ∀ d, lt d (S c) →
        (mark p d e → Truncate.Read P d e) ∧
        (mark s d e → ¬ Truncate.Read P d e) := by
      intro d below
      exact signs d e admitted
        (MultiArchiveMax.pointSmall (lt_succ.mp below) small)
    obtain ⟨a,family,matching,_⟩ :=
      Truncate.complete predicate (atomic e) instances distributions own closed localSigns
    refine ⟨a,family,?_⟩
    intro d below
    have point := MultiArchiveMax.pointSmall (lt_succ.mp below) small
    exact ⟨fun yes => (marked d e).mpr ⟨point,(matching d below).mp yes⟩,
      fun yes => (matching d below).mpr ((marked d e).mp yes).2⟩
  · intro c e d f key left right _ _ _ _ first second
    have same : Truncate.Read (Truncate.Terminal P r) c e ↔
        Truncate.Read (Truncate.Terminal P r) d f :=
      (Truncate.readAt first).trans (Truncate.readAt second).symm
    exact ⟨fun yes => (marked d f).mpr ⟨right,same.mp ((marked c e).mp yes).2⟩,
      fun yes => (marked c e).mpr ⟨left,same.mpr ((marked d f).mp yes).2⟩⟩

#print axioms catalogue
#print axioms Catalogue.lowLaws
#print axioms Catalogue.toJoint
end LTF.RULES.RankTail.FiniteCut
