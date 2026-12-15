import LTF.RULES.RankTailPinnedFamily
import LTF.RULES.RankTailRelativeResponse

/-! Actual counter continuations in the pinned family. The certificate,
both complete projections, and all simultaneous own-row responses
remain in the same family after a counter prefix is selected. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Tower (names)
open Choice (Next)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph a d historyCut history i body env : M}

/-- The historical prefix may grow while the pinned family and all
its finite coefficients stay unchanged. -/
abbrev EventuallyTrue
    (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
      limit graph a d historyCut history c e : M) :=
  RelativeResponses.EventuallyTrue
    (Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) historyCut history c e

abbrev Responds
    (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
      limit graph a d historyCut history i body env : M) :=
  RelativeResponses.Responds
    (Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) h historyCut history i body env

theorem eventuallyDefined
    (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
      limit graph a d historyCut history : M) :
    Definable₂ (EventuallyTrue h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph a d historyCut history) :=
  RelativeResponses.eventuallyDefined
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) historyCut history

theorem responseUniform
    (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
      limit graph a d historyCut history : M) :
    Definable₃ (Responds h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph a d historyCut history) :=
  RelativeResponses.responseUniform
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) h historyCut history

theorem respondsDefined
    (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
      limit graph a d historyCut history i : M) :
    Definable₂ (Responds h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph a d historyCut history i) :=
  RelativeResponses.respondsDefined
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) h historyCut history i

/-- Every atomic response remains true in this actual subfamily.
There is no claim that failure in the subfamily transfers outwards. -/
theorem EventuallyTrue.ofAtomic
    (source : AtomicResponses.EventuallyTrue h r seedP seedS
      historyCut history body env) :
    EventuallyTrue h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d historyCut history body env := by
  obtain ⟨bound,ready⟩ := source
  exact ⟨bound,fun cut table large good matching =>
    ready cut table large good.atomic matching⟩

theorem Responds.ofAtomic
    (source : AtomicResponses.Responds h r seedP seedS
      historyCut history i body env) :
    Responds h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d historyCut history i body env :=
  fun value updated domain next =>
    EventuallyTrue.ofAtomic (source value updated domain next)

/-- The returned table is an actual member of the same pinned
family, and its entire longer prefix remains extendible there. -/
theorem counterPrefix
    (failed : ¬ EventuallyTrue h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph a d historyCut history body env)
    (requested : M) :
    ∃ cut table, le requested cut ∧ le historyCut cut ∧
      lt (pair body env) cut ∧
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d cut table ∧
      ExtendibleTables.Prefix historyCut history table ∧
      ¬ mark table body env ∧
      ExtendibleTables.Extendible
        (Family h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d) cut table :=
  RelativeResponses.counterPrefix
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d)
    (familyClosed h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) failed requested

/-- One fixed actual value and least update have counter prefixes
above every request. All previous history and the fixed certificate
and support projections survive each such choice. -/
theorem notResponds
    (failed : ¬ Responds h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph a d historyCut history i body env) :
    ∃ value updated, names h value ∧ Next env i value updated ∧
      ∀ requested, ∃ cut table, le requested cut ∧ le historyCut cut ∧
        lt (pair body updated) cut ∧
        Family h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d cut table ∧
        ExtendibleTables.Prefix historyCut history table ∧
        ¬ mark table body updated ∧
        ExtendibleTables.Extendible
          (Family h r seedP seedS k old l base rows goalCut columns q chosen
            keyCut limit graph a d) cut table :=
  RelativeResponses.notResponds
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d)
    (familyClosed h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) failed

#print axioms responseUniform
#print axioms Responds.ofAtomic
#print axioms counterPrefix
#print axioms notResponds
end LTF.RULES.RankTail.FiniteRefutation.Pinned
