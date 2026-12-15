import LTF.RULES.RankTailCutMaximum
import LTF.RULES.BitOrder

/-! A canonical residual cut with a genuinely smaller arithmetic
code. Exact global bit membership excludes junk positions, which
the public triple-only Split relation alone does not exclude. -/
namespace LTF.RULES.RankTail.FiniteCut
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {chosen rows kept goals head tail env index : M}

def Retained (chosen rows index : M) :=
  ∃ head tail env, index = pair head (pair tail env) ∧
    At rows head tail env ∧ ¬ Key.Graph (num 0) env head chosen

structure ExactSplit (chosen rows kept goals : M) : Prop where
  splitting : Split chosen rows kept goals
  bits : ∀ index, bit kept index ↔ Retained chosen rows index

theorem retainedDefined (chosen rows : M) : Definable (Retained chosen rows) := by
  unfold Definable Retained At
  repeat' first
    | apply app₄ Key.defGraph
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_not
    | apply dp_and
    | apply dp_ex

theorem retainedAt :
    Retained chosen rows (pair head (pair tail env)) ↔
      At rows head tail env ∧ ¬ Key.Graph (num 0) env head chosen := by
  constructor
  · rintro ⟨otherHead,otherTail,otherEnv,equal,old,other⟩
    have first := pair_inj equal
    have second := pair_inj first.2
    simpa only [first.1,second.1,second.2] using (And.intro old other)
  · exact fun yes => ⟨head,tail,env,rfl,yes⟩

/-- The existing split supplies the same goal image. Its residual
is recoded with a global exact-membership certificate. -/
theorem splitExact (chosen rows : M) :
    ∃ kept goals, ExactSplit chosen rows kept goals := by
  obtain ⟨previous,goals,splitting⟩ := split chosen rows
  obtain ⟨kept,bits,_⟩ := Names.code_of (retainedDefined chosen rows) rows (by
    rintro index ⟨head,tail,env,rfl,hit,_⟩
    exact Names.bit_lt hit)
  refine ⟨kept,goals,⟨?_,bits⟩⟩
  constructor
  · intro head tail env
    exact (bits (pair head (pair tail env))).trans retainedAt
  · exact splitting.2

theorem ExactSplit.subset (certificate : ExactSplit chosen rows kept goals)
    (hit : bit kept index) : bit rows index := by
  obtain ⟨head,tail,env,equal,old,_⟩ := (certificate.bits index).mp hit
  rw [equal]
  exact old

theorem ExactSplit.decreases (certificate : ExactSplit chosen rows kept goals)
    (hit : At rows head tail env)
    (same : Key.Graph (num 0) env head chosen) : lt kept rows := by
  apply BitOrder.strictSubset (fun index hit => certificate.subset hit) hit
  intro retained
  exact ((certificate.splitting.1 head tail env).mp retained).2 same

/-- Both the maximum degree and the strictly smaller residual are
chosen from the actual finite row object. -/
theorem highestStep (valid : Valid rows)
    (inhabited : ∃ head tail env, At rows head tail env) :
    ∃ r head tail env chosen kept goals,
      At rows head tail env ∧ KeyDegree.Degree head r ∧ AtMost r rows ∧
      Key.Graph (num 0) env head chosen ∧
      ExactSplit chosen rows kept goals ∧ lt kept rows := by
  obtain ⟨r,head,tail,env,hit,rank,bounded⟩ := highest valid inhabited
  obtain ⟨chosen,graph⟩ := Key.total env head (num 0)
  obtain ⟨kept,goals,certificate⟩ := splitExact chosen rows
  exact ⟨r,head,tail,env,chosen,kept,goals,
    hit,rank,bounded,graph,certificate,certificate.decreases hit graph⟩

#print axioms splitExact
#print axioms ExactSplit.decreases
#print axioms highestStep
end LTF.RULES.RankTail.FiniteCut
