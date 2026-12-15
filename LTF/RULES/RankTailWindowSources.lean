import LTF.RULES.RankTailQueryWindows
import LTF.RULES.RankTailHigherCounter
import LTF.RULES.MultiArchiveMax

/-! Protected source keys at their actual degree windows.
The code of the later mask response is never used as a bound.
A source is retained only with its own degree, actual lookup window,
and source-pair location; same-key aliases retain that same degree. -/
namespace LTF.RULES.RankTail.Windows
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p plan top key c e q window i a r u f body : M}

def Source (h p plan top key : M) :=
  ∃ c e q window, mark p c e ∧ WF c ∧
    Assignment.Admissible (names h) e ∧ Degree c q ∧ lt q top ∧
    Lookup plan q window ∧ lt (pair c e) window ∧
    Key.Graph (num 0) e c key

theorem sourceDefined (h p plan top : M) :
    Definable (Source h p plan top) := by
  unfold Definable Source
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₂ KeyDegree.defined
    | apply Assignment.dpLookup
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_ex

theorem sourceAt (marked : mark p c e) (formed : WF c)
    (admitted : Assignment.Admissible (names h) e)
    (degree : Degree c q) (lower : lt q top)
    (read : Lookup plan q window) (small : lt (pair c e) window)
    (graph : Key.Graph (num 0) e c key) : Source h p plan top key :=
  ⟨c,e,q,window,marked,formed,admitted,degree,lower,read,small,graph⟩

/-- A higher failed rule with this key retrieves a real source at
the failed major's own degree window, independently of p's code. -/
theorem universalSource (source : Source h p plan top key)
    (aliasGraph : Key.Graph (num 0) e (atom 4 i a) key)
    (degree : Degree (atom 4 i a) r) :
    ∃ body env window,
      mark p (atom 4 i body) env ∧ WF body ∧
      Assignment.Admissible (names h) env ∧
      Degree (atom 4 i body) r ∧ lt r top ∧
      Lookup plan r window ∧ lt (pair (atom 4 i body) env) window ∧
      Key.Graph (num 0) env (atom 4 i body) key := by
  obtain ⟨c,env,q,window,marked,formed,admitted,rank,lower,read,small,graph⟩ := source
  obtain ⟨scope,protectedBody,shape,_,_⟩ := aliasGraph.all
  have shaped : Key.Graph (num 0) env c
      (atom 4 (Key.boundKey i) protectedBody) := shape ▸ graph
  obtain ⟨body,sourceScope,code,_,_⟩ := shaped.outputAll
  subst c
  have same : q = r := Key.measureCoincide formed graph aliasGraph rank degree
  exact ⟨body,env,window,marked,NormImages.wfAll formed,admitted,
    same ▸ rank,same ▸ lower,same ▸ read,small,graph⟩

/-- Every actual positive slice mark needed by a body query belongs
to the protected source family once that query lies in each strict
lower-degree window. No bound on the extension-mask code is used. -/
theorem sliceSource (slice : RankSlice.Slice p r u)
    (inside : le r top) (marked : mark u c f)
    (admitted : Assignment.Admissible (names h) f)
    (code : lt c (S body))
    (query : ∀ q, lt q r → ∀ window, Lookup plan q window →
      lt (pair body f) window)
    (graph : Key.Graph (num 0) f c key) : Source h p plan top key := by
  obtain ⟨formed,q,degree,lower⟩ := slice.member marked
  obtain ⟨window,read⟩ := Diagonal.existsLookup plan q
  exact sourceAt (slice.forget marked) formed admitted degree
    (lt_of_lt_of_le lower inside) read
    (MultiArchiveMax.pointSmall (lt_succ.mp code) (query q lower window read)) graph

theorem bounded {seed n start bottom : M}
    (built : Plan (Cover seed) n start plan) (within : le top n)
    (first : Lookup plan (num 0) bottom) (source : Source h p plan top key) :
    ∃ c e, mark p c e ∧ lt (pair c e) bottom ∧
      Key.Graph (num 0) e c key := by
  obtain ⟨c,e,q,window,marked,_,_,_,lower,read,small,graph⟩ := source
  have enough : le q n := le_trans (.inl lower) within
  have room := built.belowFirst enough read first
  exact ⟨c,e,marked,lt_of_lt_of_le small room,graph⟩

#print axioms sourceDefined
#print axioms universalSource
#print axioms sliceSource
#print axioms bounded
end LTF.RULES.RankTail.Windows
