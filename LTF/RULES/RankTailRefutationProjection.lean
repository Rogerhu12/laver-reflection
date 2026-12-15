import LTF.RULES.RankTailWindowProjection
import LTF.RULES.RankTailRefutationSources

/-! A complete point projection preserves every constraint in the
fixed goal catalogue, and hence the whole least-failure graph.
The projection interval can be the larger fixed bottom window. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open WindowProjection (Cut)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s a d limit rows cut k columns q chosen old z index keyCut graph : M}

theorem Failure.project
    (positive : Cut limit p a) (negative : Cut limit s d)
    (room : le cut limit)
    (failed : Failure h p s rows cut k columns q chosen old z index) :
    Failure h a d rows cut k columns q chosen old z index := by
  rcases failed with yes | no | other
  · obtain ⟨c,e,equal,small,typed,marked,denied⟩ := yes
    exact .inl ⟨c,e,equal,small,typed,
      positive.keeps (lt_of_lt_of_le small room) marked,denied⟩
  · obtain ⟨c,e,equal,small,typed,marked,read⟩ := no
    exact .inr (.inl ⟨c,e,equal,small,typed,
      negative.keeps (lt_of_lt_of_le small room) marked,read⟩)
  · exact .inr (.inr other)

theorem failureProjection
    (positive : Cut limit p a) (negative : Cut limit s d)
    (room : le cut limit) :
    Failure h p s rows cut k columns q chosen old z index ↔
      Failure h a d rows cut k columns q chosen old z index :=
  ⟨Failure.project positive negative room,
    Failure.mono (WindowProjection.includes positive negative)⟩

theorem firstProjection
    (positive : Cut limit p a) (negative : Cut limit s d)
    (room : le cut limit) :
    First h p s rows cut k columns q chosen old z index ↔
      First h a d rows cut k columns q chosen old z index := by
  constructor
  · intro first
    exact ⟨Failure.project positive negative room first.1,fun earlier smaller failed =>
      first.2 earlier smaller
        (Failure.mono (WindowProjection.includes positive negative) failed)⟩
  · intro first
    exact ⟨Failure.mono (WindowProjection.includes positive negative) first.1,
      fun earlier smaller failed => first.2 earlier smaller
        (Failure.project positive negative room failed)⟩

/-- Leastness, completeness, and the numerical graph bound are all
retained. This is the same fixed certificate on the projected sources,
not a newly chosen failure graph. -/
theorem Certificate.project
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (positive : Cut limit p a) (negative : Cut limit s d)
    (room : le cut limit) :
    Certificate h a d rows cut k columns q chosen old keyCut graph := by
  refine ⟨certificate.bounded,?_,certificate.total⟩
  intro entry
  constructor
  · intro hit
    obtain ⟨z,index,equal,small,first⟩ := (certificate.encoded entry).mp hit
    exact ⟨z,index,equal,small,(firstProjection positive negative room).mp first⟩
  · rintro ⟨z,index,equal,small,first⟩
    exact (certificate.encoded entry).mpr
      ⟨z,index,equal,small,(firstProjection positive negative room).mpr first⟩

#print axioms Failure.project
#print axioms firstProjection
#print axioms Certificate.project
end LTF.RULES.RankTail.FiniteRefutation
