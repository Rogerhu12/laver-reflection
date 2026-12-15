import LTF.RULES.RankTailQuantifierFreeCounter
import LTF.RULES.RankTailQuantifierFreeBatch
import LTF.RULES.RankTailNegative

/-! A false height-zero universal with a quantifier-free body has a
genuine permitted counter. Its one fixed update has a fixed finite
atomic support at every challenge. Adding the parent therefore gives
an actual negative singleton, without a joint-table hypothesis. -/
namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next chart)
open Tower (names selector)
open KeyDegree (Degree)
open AtomicPrefix (Value)
variable {M : Type} [Ops M] [IsPA M]
variable {i body env r : M}

/-- The witness is selected once. If the original semantic counter
is outside the selector, its entire atomic diagram is replaced by
the small genuine bottom-domain diagram. -/
theorem counterFromNotAllValues (member : Form body)
    (admitted : Assignment.Admissible (names (num 0)) env)
    (denied : ¬ AllValues (num 0) i body env) :
    ∃ value updated, names (num 0) value ∧
      chart selector i body env value ∧ Next env i value updated ∧
      ¬ Value body updated := by
  have counter : ∃ value updated, names (num 0) value ∧
      Next env i value updated ∧ ¬ Value body updated := by
    apply Classical.byContradiction
    intro none
    apply denied
    intro value updated domain next
    exact Classical.byContradiction
      (fun no => none ⟨value,updated,domain,next,no⟩)
  obtain ⟨value,updated,domain,next,no⟩ := counter
  by_cases allowed : chart selector i body env value
  · exact ⟨value,updated,domain,allowed,next,no⟩
  · obtain ⟨replacement,newUpdate,typed,newNext,newDenied,selected⟩ :=
      smallCounterAtZero (Coded.terminalDefined (num 0)) member admitted domain next
        allowed (Coded.atomicAt (num 0)) (codedMembership (num 0)) no
    exact ⟨replacement,newUpdate,typed,selected,newNext,newDenied⟩

/-- The counter and its whole atomic support are fixed before any
challenge is supplied. The Signs field itself gives a Mask for every
challenge, and the parent degree strictly contains every atom. -/
theorem negativeWitness (member : Form body)
    (rank : Degree (atom 4 i body) r)
    (admitted : Assignment.Admissible (names (num 0)) env)
    (denied : ¬ AllValues (num 0) i body env) :
    ∃ value updated p s, names (num 0) value ∧
      chart selector i body env value ∧ Next env i value updated ∧
      ¬ Value body updated ∧ AtomicPrefix.Signs (S (pair body updated)) p s ∧
      RankPersistent.Closed r p s ∧ LocalForces p s body updated False := by
  obtain ⟨value,updated,domain,allowed,next,no⟩ :=
    counterFromNotAllValues member admitted denied
  obtain ⟨p,s,signs⟩ := AtomicPrefix.collect (S (pair body updated))
  have forced := atomicForce member signs.covers
  refine ⟨value,updated,p,s,domain,allowed,next,no,signs,
    signs.closed (universalDegreeLower rank),?_⟩
  intro row table
  exact (forced row table).trans (iff_of_false no (fun impossible => impossible))

/-- The returned support is a genuine pure negative universal seed
with all challenge extensions confined below the next parent rank. -/
theorem negativeUniversalFromValues (member : Form body)
    (rank : Degree (atom 4 i body) r)
    (admitted : Assignment.Admissible (names (num 0)) env)
    (denied : ¬ AllValues (num 0) i body env) :
    ∃ support, RankedLive (num 0) (S r) (num 0) support ∧
      mark support (atom 4 i body) env ∧
      LocalForces (num 0) support (atom 4 i body) env False := by
  obtain ⟨value,updated,p,s,domain,allowed,next,_,signs,closed,forced⟩ :=
    negativeWitness member rank admitted denied
  have bodyCertificate : ∀ challenge, ∃ p s,
      Mask (num 0) challenge p s ∧ RankPersistent.Closed r p s ∧
      LocalForces p s body updated False :=
    fun challenge => ⟨p,s,signs.mask (num 0) challenge,closed,forced⟩
  obtain ⟨support,_,marked,parent,persistent⟩ :=
    negativeLower (formed member) rank domain allowed next bodyCertificate
  exact ⟨support,persistent,marked,parent⟩

#print axioms counterFromNotAllValues
#print axioms negativeWitness
#print axioms negativeUniversalFromValues
end LTF.RULES.RankTail.QuantifierFree
