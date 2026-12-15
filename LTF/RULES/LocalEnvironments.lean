import LTF.RULES.EnvironmentFinite
import LTF.RULES.PartialBound

/-! Formula-local common assignments. Each formula has its own group
of source environments, and only that group's free-variable agreement
is used. A single internal finite graph records all chosen targets;
no agreement between groups is asserted. -/
namespace LTF.RULES.LocalEnvironments
open LTF.A.Model LTF.H6
open Assignment (Admissible)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h request cut c e f g out : M}

def Good (h request cut c g : M) :=
  Admissible (names h) g ∧
    ∀ e, mark request c e →
      EnvironmentOrder.Relation cut e g ∧ DistAgreement.Agree c e g

def Graph (h request cut c g : M) :=
  Good h request cut c g ∧ ∀ f, lt f g → ¬ Good h request cut c f

def Targets (h request cut out : M) :=
  ∀ c g, mark out c g ↔ (∃ e, mark request c e) ∧ Graph h request cut c g

theorem goodDefined (h request cut : M) : Definable₂ (Good h request cut) := by
  unfold Definable₂ Good
  apply dp_and
  · exact SelfInner.admittedDef (dt_const h) (dt_var 1)
  apply dp_all
  exact dp_imp (dp_mark (dt_const request) (dt_var 1) (dt_var 0))
    (dp_and
      (app₃ EnvironmentOrder.relationDefined (dt_const cut) (dt_var 0) (dt_var 2))
      (app₃ AgreementSigns.agreeDefined (dt_var 1) (dt_var 0) (dt_var 2)))

theorem graphDefined (h request cut : M) : Definable₂ (Graph h request cut) := by
  unfold Definable₂ Graph
  apply dp_and
  · exact app₂ (goodDefined h request cut) (dt_var 0) (dt_var 1)
  apply dp_all
  exact dp_imp (dp_lt (dt_var 0) (dt_var 2))
    (dp_not (app₂ (goodDefined h request cut) (dt_var 1) (dt_var 0)))

private theorem environments (request c : M) :
    ∃ code, ∀ e, bit code e ↔ mark request c e := by
  have defined : Definable (fun e : M => mark request c e) := by
    unfold Definable
    exact dp_mark (dt_const request) (dt_const c) (dt_var 0)
  obtain ⟨code,reads,_⟩ := Names.code_of defined request (by
    intro e hit
    exact lt_trans (snd_lt_pair c e) (Names.bit_lt hit))
  exact ⟨code,reads⟩

theorem goodExists
    (typed : ∀ c e, mark request c e → Admissible (names h) e)
    (formed : ∀ c e, mark request c e → WF c ∧ lt c cut)
    (agreement : ∀ c e f, mark request c e → mark request c f →
      DistAgreement.Agree c e f) (c : M) :
    ∃ g, Good h request cut c g := by
  by_cases used : ∃ e, mark request c e
  · obtain ⟨base,hit⟩ := used
    obtain ⟨code,reads⟩ := environments request c
    obtain ⟨g,admitted,relations,agree⟩ := EnvironmentFinite.common h code cut
      (fun e member => typed c e ((reads e).mp member))
    have wf := formed c base hit
    refine ⟨g,admitted,?_⟩
    intro e source
    have member := (reads e).mpr source
    exact ⟨relations e member,
      agree c wf.1 wf.2
        (fun e f left right => agreement c e f ((reads e).mp left) ((reads f).mp right))
        e member⟩
  · exact ⟨num 0,Assignment.admissibleNil (Assignment.defaultDomain h),
      fun e hit => (used ⟨e,hit⟩).elim⟩

theorem total
    (typed : ∀ c e, mark request c e → Admissible (names h) e)
    (formed : ∀ c e, mark request c e → WF c ∧ lt c cut)
    (agreement : ∀ c e f, mark request c e → mark request c f →
      DistAgreement.Agree c e f) (c : M) :
    ∃ g, Graph h request cut c g := by
  obtain ⟨g,good⟩ := goodExists typed formed agreement c
  have defined : Definable (Good h request cut c) := by
    unfold Definable
    exact app₂ (goodDefined h request cut) (dt_const c) (dt_var 0)
  exact Names.least defined g good

theorem Graph.unique {a b : M}
    (left : Graph h request cut c a) (right : Graph h request cut c b) : a = b := by
  rcases lt_trichotomy a b with less | eq | less
  · exact (right.2 a less left.1).elim
  · exact eq
  · exact (left.2 b less right.1).elim

theorem targets (h request cut : M) : ∃ out, Targets h request cut out := by
  obtain ⟨bound,small⟩ := CodeMap.partialBounded
    (graphDefined h request cut) (fun left right => Graph.unique left right) request
  let P := fun z : M => ∃ c g, z = pair c g ∧
    (∃ e, mark request c e) ∧ Graph h request cut c g
  have defined : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_ex
    apply dp_and
    · exact dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0))
    apply dp_and
    · apply dp_ex
      exact dp_mark (dt_const request) (dt_var 2) (dt_var 0)
    · exact app₂ (graphDefined h request cut) (dt_var 1) (dt_var 0)
  obtain ⟨out,reads,_⟩ := Names.code_of defined (pair request bound) (by
    rintro z ⟨c,g,rfl,⟨e,hit⟩,graph⟩
    have low := lt_trans (fst_lt_pair c e) (Names.bit_lt hit)
    exact pair_lt_pair low (small c g low graph))
  refine ⟨out,?_⟩
  intro c g
  change bit out (pair c g) ↔ _
  rw [reads]
  constructor
  · rintro ⟨a,b,eq,used,graph⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨used,graph⟩
  · rintro ⟨used,graph⟩
    exact ⟨c,g,rfl,used,graph⟩

/-- One finite target graph serves all requested formulas, with a
separate common environment for each formula's agreeing sources. -/
theorem build
    (typed : ∀ c e, mark request c e → Admissible (names h) e)
    (formed : ∀ c e, mark request c e → WF c ∧ lt c cut)
    (agreement : ∀ c e f, mark request c e → mark request c f →
      DistAgreement.Agree c e f) :
    ∃ out, Targets h request cut out ∧
      ∀ c e, mark request c e →
        ∃ g, mark out c g ∧ Good h request cut c g := by
  obtain ⟨out,table⟩ := targets h request cut
  refine ⟨out,table,?_⟩
  intro c e hit
  obtain ⟨g,graph⟩ := total typed formed agreement c
  exact ⟨g,(table c g).mpr ⟨⟨e,hit⟩,graph⟩,graph.1⟩

theorem Good.signs (good : Good h request cut c g) (hit : mark request c e)
    (formed : WF c) (small : lt c cut) :
    (Free.Positive (names h) (chart selector) c e →
      Free.Positive (names h) (chart selector) c g) ∧
    (Free.Negative (names h) (chart selector) c e →
      Free.Negative (names h) (chart selector) c g) :=
  AgreementSigns.preserve formed small (good.2 e hit).1 (good.2 e hit).2

theorem Good.keys {u v : M}
    (good : Good h request cut c g) (hit : mark request c e) (formed : WF c)
    (source : Key.Graph (num 0) e c u) (target : Key.Graph (num 0) g c v) : u = v :=
  Key.agreement formed (fun _ => Iff.rfl)
    (fun i _ free z => (good.2 e hit).2 i free z) source target

#print axioms total
#print axioms targets
#print axioms build
#print axioms Good.signs
#print axioms Good.keys
end LTF.RULES.LocalEnvironments
