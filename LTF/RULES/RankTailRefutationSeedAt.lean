import LTF.RULES.RankTailRefutationSeed

/-! Fixed graph extraction with separate priority and continuation
prefixes. The graph retains its original k/old constraints, while
later response tables preserve the possibly larger l/base history.
The original one-prefix interfaces remain unchanged. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph a d : M}

/-- All cutoffs and the finite graph are fixed; the actual response
mask and joint table can change with the requested challenge. -/
def CofinalAt (h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph : M) :=
  ∀ requested, ∃ later fresh p s u v,
    le requested later ∧ le l later ∧
    Mask h later p s ∧ Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v later fresh ∧
    AtomicResponses.AtomicTable h later fresh ∧
    ExtendibleTables.Prefix l base fresh ∧
    Certificate h u v rows goalCut k columns q chosen old keyCut graph

theorem CofinalAt.ofOriginal
    (cofinal : Cofinal h r seedP seedS k old rows goalCut columns q chosen keyCut graph) :
    CofinalAt h r seedP seedS k old k old rows goalCut columns q chosen keyCut graph :=
  cofinal

theorem CofinalAt.toOriginal
    (cofinal : CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph)
    (inside : le k l) (history : ExtendibleTables.Prefix k old base) :
    Cofinal h r seedP seedS k old rows goalCut columns q chosen keyCut graph := by
  intro requested
  obtain ⟨later,fresh,p,s,u,v,large,above,source,keep,left,right,table,
    atoms,matching,certificate⟩ := cofinal requested
  exact ⟨later,fresh,p,s,u,v,large,le_trans inside above,source,keep,left,right,
    table,atoms,history.trans (matching.restrict inside),certificate⟩

theorem CofinalAt.usedRanked
    (cofinal : CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph)
    (sources : Sources graph a d) : RankedLive h r a d := by
  intro challenge
  obtain ⟨later,fresh,p,s,u,v,large,_,source,_,left,right,_,_,_,certificate⟩ :=
    cofinal challenge
  exact ⟨u,v,weakenBound (source.clip left right) large,
    certificate.usedIncludes sources,RankPersistent.closed left right⟩

theorem CofinalAt.usedCertificate
    (cofinal : CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph)
    (sources : Sources graph a d) :
    Certificate h a d rows goalCut k columns q chosen old keyCut graph := by
  obtain ⟨later,fresh,p,s,u,v,_,_,_,_,_,_,_,_,_,certificate⟩ :=
    cofinal (num 0)
  exact certificate.retarget sources

theorem CofinalAt.usedAdmitted
    (cofinal : CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph)
    (sources : Sources graph a d) :
    ∀ c e, mark a c e ∨ mark d c e →
      lt (pair c e) goalCut ∧ Assignment.Admissible (Tower.names h) e := by
  obtain ⟨later,fresh,p,s,u,v,_,_,_,_,_,_,_,_,_,certificate⟩ :=
    cofinal (num 0)
  intro c e hit
  rcases hit with positive | negative
  · have actual := certificate.usedPositive ((sources.1 c e).mp positive)
    exact ⟨actual.1,actual.2.1⟩
  · have actual := certificate.usedNegative ((sources.2 c e).mp negative)
    exact ⟨actual.1,actual.2.1⟩

theorem CofinalAt.live
    (cofinal : CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph) :
    Live h seedP seedS := by
  intro challenge
  obtain ⟨later,fresh,p,s,u,v,large,_,source,keep,_,_,_,_,_,_⟩ :=
    cofinal challenge
  exact ⟨p,s,weakenBound source large,keep⟩

/-- Downward restriction of each genuine later atomic Family is
enough. No persistent-extension property of the later table is used. -/
theorem CofinalAt.stable
    (cofinal : CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph) :
    ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) l base := by
  intro requested _
  obtain ⟨later,fresh,p,s,u,v,large,_,source,keep,left,right,table,atoms,matching,_⟩ :=
    cofinal requested
  have family : AtomicResponses.Family h r seedP seedS later fresh :=
    ⟨⟨p,s,u,v,source,keep,left,right,table⟩,atoms⟩
  exact ⟨fresh,family.restrict large,matching⟩

/-- Literal unions with the sources read from the fixed graph keep
the same cofinal responses, hence the same extendible atomic prefix.
The new source codes are chosen once, before later query bounds. -/
theorem CofinalAt.attach
    (cofinal : CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph)
    (sources : Sources graph a d) :
    ∃ positive negative,
      (∀ c e, mark positive c e ↔ mark seedP c e ∨ mark a c e) ∧
      (∀ c e, mark negative c e ↔ mark seedS c e ∨ mark d c e) ∧
      CofinalAt h r positive negative k old l base rows goalCut columns q chosen keyCut graph ∧
      Live h positive negative ∧
      ExtendibleTables.Extendible
        (AtomicResponses.Family h r positive negative) l base := by
  obtain ⟨positive,positiveBits⟩ := Join.combine seedP a
  obtain ⟨negative,negativeBits⟩ := Join.combine seedS d
  have actual : CofinalAt h r positive negative k old l base rows goalCut
      columns q chosen keyCut graph := by
    intro requested
    obtain ⟨later,fresh,p,s,u,v,large,above,source,keep,left,right,table,
      atoms,matching,certificate⟩ := cofinal requested
    have used := certificate.usedIncludes sources
    have included : Free.Includes positive negative p s := by
      constructor
      · intro c e hit
        exact ((positiveBits c e).mp hit).elim
          (fun original => keep.1 c e original)
          (fun selected => left.forget (used.1 c e selected))
      · intro c e hit
        exact ((negativeBits c e).mp hit).elim
          (fun original => keep.2 c e original)
          (fun selected => right.forget (used.2 c e selected))
    exact ⟨later,fresh,p,s,u,v,large,above,source,included,
      left,right,table,atoms,matching,certificate⟩
  exact ⟨positive,negative,positiveBits,negativeBits,actual,actual.live,actual.stable⟩

/-- Extraction and adjoining are performed once. The complete
refutation then has fixed bounded genuine sources, while later
actual responses keep those same sources and the same prefix. -/
theorem CofinalAt.freeze
    (cofinal : CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph) :
    ∃ a d positive negative,
      lt a (pow (num 2) goalCut) ∧ lt d (pow (num 2) goalCut) ∧
      Sources graph a d ∧ RankedLive h r a d ∧
      Certificate h a d rows goalCut k columns q chosen old keyCut graph ∧
      (∀ c e, mark positive c e ↔ mark seedP c e ∨ mark a c e) ∧
      (∀ c e, mark negative c e ↔ mark seedS c e ∨ mark d c e) ∧
      CofinalAt h r positive negative k old l base rows goalCut columns q chosen keyCut graph ∧
      Live h positive negative ∧
      ExtendibleTables.Extendible
        (AtomicResponses.Family h r positive negative) l base := by
  obtain ⟨later,fresh,p,s,u,v,_,_,_,_,_,_,_,_,_,certificate⟩ :=
    cofinal (num 0)
  obtain ⟨a,d,smallA,smallD,sources⟩ := collectSources certificate
  obtain ⟨positive,negative,positiveBits,negativeBits,actual,live,stable⟩ :=
    cofinal.attach sources
  exact ⟨a,d,positive,negative,smallA,smallD,sources,
    cofinal.usedRanked sources,certificate.retarget sources,
    positiveBits,negativeBits,actual,live,stable⟩

#print axioms CofinalAt.usedRanked
#print axioms CofinalAt.usedCertificate
#print axioms CofinalAt.stable
#print axioms CofinalAt.attach
#print axioms CofinalAt.freeze
end LTF.RULES.RankTail.FiniteRefutation
