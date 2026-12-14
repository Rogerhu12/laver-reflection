import LTF.RULES.RankTailBatchPatch

/-! Complete bounded projections of actual strict-degree slices.
Only their source-pair bits are projected. A projection is not asserted
to be a Mask; exact window sources and actual slice signs are recovered
from the original response and its genuine slices. -/
namespace LTF.RULES.RankTail.WindowProjection
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h limit p s u v a d c e r top plan n start seed key : M}

def Cut (limit source out : M) :=
  ∀ c e, mark out c e ↔ mark source c e ∧ lt (pair c e) limit

theorem cutDefined (limit : M) : Definable₂ (Cut limit (M := M)) := by
  unfold Definable₂ Cut
  apply dp_all
  apply dp_all
  exact dp_iff (dp_mark (dt_var 3) (dt_var 1) (dt_var 0))
    (dp_and (dp_mark (dt_var 2) (dt_var 1) (dt_var 0))
      (dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_const limit)))

/-- Both the projection interval and its full bit-code bound precede
the later response Mask. No bound on that Mask's code is required. -/
theorem cut (limit source : M) :
    ∃ out, lt out (pow (num 2) limit) ∧ Cut limit source out := by
  let P := fun index : M => bit source index ∧ lt index limit
  have defined : Definable P := by
    unfold Definable P
    exact dp_and (dp_bit (dt_const source) (dt_var 0))
      (dp_lt (dt_var 0) (dt_const limit))
  obtain ⟨out,small,records⟩ := Coded.boundedCode defined limit
    (fun _ yes => yes.2)
  exact ⟨out,small,fun c e => records (pair c e)⟩

theorem Cut.forget (part : Cut limit p a) (hit : mark a c e) : mark p c e :=
  ((part c e).mp hit).1

theorem Cut.small (part : Cut limit p a) (hit : mark a c e) :
    lt (pair c e) limit := ((part c e).mp hit).2

theorem Cut.keeps (part : Cut limit p a)
    (small : lt (pair c e) limit) (hit : mark p c e) : mark a c e :=
  (part c e).mpr ⟨hit,small⟩

theorem includes (left : Cut limit p a) (right : Cut limit s d) :
    Free.Includes a d p s :=
  ⟨fun _ _ hit => left.forget hit,fun _ _ hit => right.forget hit⟩

theorem ranked (source : RankedLive h r p s)
    (left : Cut limit p a) (right : Cut limit s d) : RankedLive h r a d :=
  source.mono (includes left right)

/-- Cofinal genuine sliced responses establish persistence of the
two fixed projections. Neither projected code is treated as a Mask. -/
theorem rankedFromResponses
    (every : ∀ challenge, ∃ later p s u v,
      le challenge later ∧ Mask h later p s ∧
      RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      Cut limit u a ∧ Cut limit v d) : RankedLive h r a d := by
  intro challenge
  obtain ⟨later,p,s,u,v,large,source,left,right,positive,negative⟩ := every challenge
  exact ⟨u,v,weakenBound (source.clip left right) large,
    includes positive negative,RankPersistent.closed left right⟩

/-- The bottom window contains every relevant source at every
smaller degree. The strict slice and complete projection therefore
retain exactly the original window-source predicate, at all keys. -/
theorem sourceIff
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : le top n) (sliceRoom : le top r)
    (bottom : Lookup plan (num 0) limit)
    (slice : RankSlice.Slice p r u) (part : Cut limit u a) :
    Windows.Source h p plan top key ↔ Windows.Source h a plan top key := by
  constructor
  · rintro ⟨c,e,q,window,marked,formed,typed,degree,lower,read,small,graph⟩
    have windowRoom := built.belowFirst (le_trans (.inl lower) inside) read bottom
    have bounded := lt_of_lt_of_le small windowRoom
    have member : RankSlice.Family r c :=
      ⟨formed,q,degree,lt_of_lt_of_le lower sliceRoom⟩
    exact ⟨c,e,q,window,part.keeps bounded (slice.keeps member marked),
      formed,typed,degree,lower,read,small,graph⟩
  · rintro ⟨c,e,q,window,marked,formed,typed,degree,lower,read,small,graph⟩
    exact ⟨c,e,q,window,slice.forget (part.forget marked),
      formed,typed,degree,lower,read,small,graph⟩

theorem candidateIff {bound z : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : le top n) (sliceRoom : le top r)
    (bottom : Lookup plan (num 0) limit)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (positive : Cut limit u a) (negative : Cut limit v d) :
    Coded.Candidate h p s plan top bound z ↔ Coded.Candidate h a d plan top bound z := by
  have yes (key : M) := sourceIff (h := h) (key := key)
    built inside sliceRoom bottom left positive
  have no (key : M) := sourceIff (h := h) (key := key)
    built inside sliceRoom bottom right negative
  constructor
  · intro candidate
    exact ⟨candidate.1,fun key hit => candidate.2.1 key ((yes key).mpr hit),
      fun key hit => candidate.2.2 key ((no key).mpr hit)⟩
  · intro candidate
    exact ⟨candidate.1,fun key hit => candidate.2.1 key ((yes key).mp hit),
      fun key hit => candidate.2.2 key ((no key).mp hit)⟩

/-- A fixed projected positive code gives exactly the actual
response's protected batch reading. This is the equality needed to
keep all old patched guards while the actual Mask changes. -/
theorem terminalEquality {P : M → Prop} {degree batch : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : le top n) (sliceRoom : le top r)
    (bottom : Lookup plan (num 0) limit)
    (slice : RankSlice.Slice p r u) (part : Cut limit u a) :
    BatchPatch.Terminal P h p plan top degree batch =
      BatchPatch.Terminal P h a plan top degree batch := by
  funext key
  apply propext
  have same := sourceIff (h := h) (key := key)
    built inside sliceRoom bottom slice part
  exact or_congr
    (and_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl same))) Iff.rfl

/-- The candidate need only be stated on the fixed projection codes.
All signs required by a real lower query follow on the original
Mask's actual slices. No validity claim about the projections is used. -/
theorem sliceSigns
    {challenge bound z boundary localP localS body env : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : le top n) (sliceRoom : le top r)
    (bottom : Lookup plan (num 0) limit)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (positive : Cut limit u a) (negative : Cut limit v d)
    (candidate : Coded.Candidate h a d plan top bound z)
    (source : Mask h challenge p s)
    (localLeft : RankSlice.Slice p boundary localP)
    (localRight : RankSlice.Slice s boundary localS)
    (below : le boundary top)
    (typed : Assignment.Admissible (names h) env)
    (covered : ∀ q, lt q boundary → ∀ window, Lookup plan q window →
      lt (pair body env) window) :
    RowRead.Signs (Coded.Terminal z) localP localS env (S body) := by
  have actual : Coded.Candidate h p s plan top bound z :=
    (candidateIff built inside sliceRoom bottom left right positive negative).mpr candidate
  exact actual.sliceSigns source localLeft localRight below typed covered

#print axioms cutDefined
#print axioms cut
#print axioms sourceIff
#print axioms candidateIff
#print axioms terminalEquality
#print axioms sliceSigns
end LTF.RULES.RankTail.WindowProjection
