import LTF.RULES.RankTailPinnedResponses
import LTF.RULES.RankTailRefutationSeedAt

/-! Continuations are selected inside the same saturated response
family. Forgetting it is allowed in the forward direction to an
actual atomic response, without claiming the reverse implication. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut limit graph a d : M}

theorem Family.history {requested table : M}
    (source : Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested table) :
    ExtendibleTables.Prefix l base table := by
  obtain ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,left,right,
    joint,atoms,history,record,positive,negative,ready,safe⟩ := source
  exact history

theorem Family.atomic {requested table : M}
    (source : Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested table) :
    AtomicResponses.Family h r seedP seedS requested table := by
  obtain ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,left,right,
    joint,atoms,history,record,positive,negative,ready,safe⟩ := source
  exact ⟨⟨p,s,u,v,weakenBound mask large,keep,left,right,joint.restrict large⟩,
    atoms.restrict large⟩

theorem Family.own {requested table : M}
    (source : Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested table) :
    OwnResponses.OwnReady h requested chosen table := by
  obtain ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,left,right,
    joint,atoms,history,record,positive,negative,ready,safe⟩ := source
  exact ready

theorem Family.certificate {requested table : M}
    (source : Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested table) (room : le goalCut limit) :
    Certificate h a d rows goalCut k columns q chosen old keyCut graph := by
  obtain ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,left,right,
    joint,atoms,history,record,positive,negative,ready,safe⟩ := source
  exact (Record.certificate record).project positive negative room

theorem ranked
    (every : ∀ requested, ∃ table,
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d requested table) : RankedLive h r a d := by
  apply WindowProjection.rankedFromResponses
  intro challenge
  obtain ⟨table,actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,left,right,
    joint,atoms,history,record,positive,negative,ready,safe⟩ := every challenge
  exact ⟨actual,p,s,u,v,large,mask,left,right,positive,negative⟩

theorem cofinal
    (every : ∀ requested, ∃ table,
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d requested table) :
    CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph := by
  intro requested
  obtain ⟨table,actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,left,right,
    joint,atoms,history,record,positive,negative,ready,safe⟩ := every requested
  exact ⟨actual,table,p,s,u,v,large,above,mask,keep,left,right,joint,atoms,
    history,Record.certificate record⟩

/-- Extension is retained inside this actual subfamily. An arbitrary
atomic continuation is not substituted for such an extension. -/
theorem stable
    (every : ∀ requested, ∃ table,
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d requested table) :
    ExtendibleTables.Extendible
      (Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d) l base := by
  intro requested _
  obtain ⟨table,good⟩ := every requested
  exact ⟨table,good,good.history⟩

theorem toAtomic {prefixCut table : M}
    (source : ExtendibleTables.Extendible
      (Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d) prefixCut table) :
    ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) prefixCut table :=
  source.map (fun _ _ good => good.atomic)

theorem continueAt {prefixCut current : M}
    (source : ExtendibleTables.Extendible
      (Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d) prefixCut current)
    (requested : M) :
    ∃ cut table,
      le requested cut ∧ le prefixCut cut ∧
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d cut table ∧
      ExtendibleTables.Prefix prefixCut current table ∧
      ExtendibleTables.Extendible
        (Family h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d) cut table := by
  let cut := add prefixCut requested
  obtain ⟨table,good,matching,continued⟩ := source.extend
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d)
    (familyClosed h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) cut
  exact ⟨cut,table,le_add_left prefixCut requested,le_add_right prefixCut requested,
    good,matching,continued⟩

theorem Family.attach {positive negative requested table : M}
    (positiveBits : ∀ c e, mark positive c e ↔ mark seedP c e ∨ mark a c e)
    (negativeBits : ∀ c e, mark negative c e ↔ mark seedS c e ∨ mark d c e)
    (source : Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested table) :
    Family h r positive negative k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested table := by
  obtain ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,left,right,
    joint,atoms,history,record,positiveCut,negativeCut,ready,safe⟩ := source
  have included : Free.Includes positive negative p s := by
    constructor
    · intro c e hit
      exact ((positiveBits c e).mp hit).elim
        (fun original => keep.1 c e original)
        (fun fixed => left.forget (positiveCut.forget fixed))
    · intro c e hit
      exact ((negativeBits c e).mp hit).elim
        (fun original => keep.2 c e original)
        (fun fixed => right.forget (negativeCut.forget fixed))
  exact ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,included,left,right,
    joint,atoms,history,record,positiveCut,negativeCut,ready,safe⟩

/-- Adjoining both complete projections preserves every own-clause
response and every bounded safety statement in the very same later
mask and table. These fields are not reconstructed afterwards. -/
theorem attach
    (every : ∀ requested, ∃ table,
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d requested table) :
    ∃ positive negative,
      (∀ c e, mark positive c e ↔ mark seedP c e ∨ mark a c e) ∧
      (∀ c e, mark negative c e ↔ mark seedS c e ∨ mark d c e) ∧
      (∀ requested, ∃ table,
        Family h r positive negative k old l base rows goalCut columns q chosen
          keyCut limit graph a d requested table) ∧
      Live h positive negative ∧
      ExtendibleTables.Extendible
        (Family h r positive negative k old l base rows goalCut columns q chosen
          keyCut limit graph a d) l base := by
  obtain ⟨positive,positiveBits⟩ := Join.combine seedP a
  obtain ⟨negative,negativeBits⟩ := Join.combine seedS d
  have actual : ∀ requested, ∃ table,
      Family h r positive negative k old l base rows goalCut columns q chosen
        keyCut limit graph a d requested table := by
    intro requested
    obtain ⟨table,good⟩ := every requested
    exact ⟨table,Family.attach positiveBits negativeBits good⟩
  exact ⟨positive,negative,positiveBits,negativeBits,actual,(cofinal actual).live,
    stable actual⟩

/-- The actual factory supplies a nonempty family before its
extendible prefixes are selected. No completion assumption about
a new mask is introduced here. -/
theorem complete
    (responses : OwnResponses.Cofinal h r seedP seedS l base chosen)
    (certificates : ∀ later p s u v : M,
      le goalCut later → Mask h later p s → Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      ∃ graph, Certificate h u v rows goalCut k columns q chosen old keyCut graph)
    (room : le goalCut limit) :
    ∃ graph a d,
      lt graph (graphBound goalCut rows columns q keyCut) ∧
      lt a (pow (num 2) limit) ∧ lt d (pow (num 2) limit) ∧
      RankedLive h r a d ∧
      Certificate h a d rows goalCut k columns q chosen old keyCut graph ∧
      (∀ requested, ∃ table,
        Family h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d requested table) ∧
      ExtendibleTables.Extendible
        (Family h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d) l base := by
  obtain ⟨graph,a,d,smallGraph,smallA,smallD,every⟩ := fix responses certificates
  obtain ⟨table,good⟩ := every (num 0)
  exact ⟨graph,a,d,smallGraph,smallA,smallD,ranked every,good.certificate room,
    every,stable every⟩

#print axioms Family.atomic
#print axioms ranked
#print axioms cofinal
#print axioms stable
#print axioms continueAt
#print axioms attach
#print axioms complete
end LTF.RULES.RankTail.FiniteRefutation.Pinned
