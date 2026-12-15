import LTF.RULES.RankTailRefutationQueries
import LTF.RULES.RankTailRefutationCompletion
import LTF.RULES.RankTailRefutationPrescribed

/-! Fix the entire original constraint-query prefix and its key
bound before the actual cofinal source graph. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open ResponsePrefixes (Valued Visible)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base columns levels q chosen : M}

theorem preparedAt
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels old)
    (lower : lt q levels) (small : lt chosen columns)
    (atDegree : Coded.UniversalAt q chosen)
    (denied : ¬ Valued h k old chosen)
    (visible : Visible h k chosen)
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) l base) :
    ∃ goalCut rows queryCut keyCut graph,
      Queries rows goalCut k queryCut ∧ le l queryCut ∧
      FiniteCut.Catalogue goalCut rows ∧ le columns keyCut ∧
      (∀ c e key, lt (pair c e) queryCut →
        Key.Graph (num 0) e c key → lt key keyCut) ∧
      lt graph (graphBound goalCut rows columns q keyCut) ∧
      CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph := by
  have bigger : le r (add r (S q)) := le_add_right r (S q)
  have inside : lt q (add r (S q)) :=
    lt_of_lt_of_le (lt_succ_self q) (le_add_left r (S q))
  obtain ⟨bound,reject⟩ :=
    blocked best lower small atDegree denied visible bigger inside
  obtain ⟨rows,catalog⟩ := FiniteCut.catalogue bound
  obtain ⟨queryCut,largeBox⟩ := queries rows bound (add k l)
  have box : Queries rows bound k queryCut :=
    ⟨largeBox.1,le_trans (le_add_right k l) largeBox.2.1,largeBox.2.2⟩
  have conditionRoom : le l queryCut :=
    le_trans (le_add_left k l) largeBox.2.1
  obtain ⟨rawBound,rawKeys⟩ := Key.pointBound queryCut
  let keyCut := add columns rawBound
  have keys : ∀ c e key, lt (pair c e) queryCut →
      Key.Graph (num 0) e c key → lt key keyCut :=
    fun c e key point graph =>
      lt_of_lt_of_le (rawKeys c e key point graph) (le_add_left columns rawBound)
  obtain ⟨graph,bounded,actual⟩ := stabilizeCofinalAt stable
    (fun later p s u v enough source keep left right =>
      build keyCut (fun z _ =>
        reject bound (le_refl bound) rows catalog later p s u v
          source enough keep left right z))
  exact ⟨bound,rows,queryCut,keyCut,graph,box,conditionRoom,catalog,
    le_add_right columns rawBound,keys,bounded,actual⟩

variable {rows goalCut queryCut keyCut graph p s : M}

/-- One actual later response supplies all old-reading premises of
the finite cut. Its table and source assertions are not chosen
independently of the fixed failure certificate. -/
theorem CofinalAt.encodedResponse
    (cofinal : CofinalAt h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut graph)
    (sources : Sources graph p s)
    (box : Queries rows goalCut k queryCut)
    (valid : FiniteCut.Valid rows)
    (keys : ∀ c e key, lt (pair c e) queryCut →
      Key.Graph (num 0) e c key → lt key keyCut)
    (requested : M) :
    ∃ later fresh z,
      le requested later ∧ le queryCut later ∧
      AtomicResponses.Family h r seedP seedS later fresh ∧
      ExtendibleTables.Prefix l base fresh ∧
      lt z (pow (num 2) keyCut) ∧
      Signs h p s goalCut z ∧ Checked h rows z ∧
      ∀ c e, LTF.LA2.Checker.WF c →
        Assignment.Admissible (Tower.names h) e →
        lt (pair c e) queryCut →
        (Truncate.Read (Coded.Terminal z) c e ↔ mark fresh c e) := by
  obtain ⟨later,fresh,positive,negative,u,v,after,_,source,keep,left,right,
    table,atoms,matching,certificate⟩ := cofinal (add requested queryCut)
  have enough : le queryCut later :=
    le_trans (le_add_left requested queryCut) after
  have formed : ∀ c e, mark p c e ∨ mark s c e → LTF.LA2.Checker.WF c :=
    fun c e hit => (cofinal.usedRanked sources).live.formed hit
  obtain ⟨z,small,signs,checked,reading⟩ :=
    encodeQueries keys (table.restrict enough) (atoms.restrict enough)
      formed (certificate.usedIncludes sources) box valid
  exact ⟨later,fresh,z,le_trans (le_add_right requested queryCut) after,enough,
    ⟨⟨positive,negative,u,v,source,keep,left,right,table⟩,atoms⟩,
    matching,small,signs,checked,reading⟩

#print axioms preparedAt
#print axioms CofinalAt.encodedResponse
end LTF.RULES.RankTail.FiniteRefutation
