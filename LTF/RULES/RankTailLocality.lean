import LTF.RULES.RankTailDef

/-! Exact locality at a given code and assignment. Logical laws
remain the same; only assertions actually read by the local cutoff
must be carried to the new support. -/
namespace LTF.RULES.RankTail.Locality
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {p s u v c e r k t : M} {P : Prop}

theorem family (table : CheckedTables.Family u v e k t)
    (keep : ∀ d, lt d k →
      (mark p d e → mark u d e) ∧ (mark s d e → mark v d e)) :
    CheckedTables.Family p s e k t := by
  refine ⟨⟨table.1.1,?_⟩,table.2⟩
  intro d low
  exact ⟨fun hit => (table.1.2 d low).1 ((keep d low).1 hit),
    fun hit => (table.1.2 d low).2 ((keep d low).2 hit)⟩

theorem localForces (forced : LocalForces p s c e P)
    (keep : ∀ d, lt d (S c) →
      (mark p d e → mark u d e) ∧ (mark s d e → mark v d e)) :
    LocalForces u v c e P :=
  fun t table => forced t (family table keep)

/-- The exact rank filters are formed on both supports. It is enough
to retain every low-code source assertion in that one strict family,
at this actual query assignment. -/
theorem tailForces (forced : TailForces p s r c e P)
    (keep : ∀ d, lt d (S c) → RankSlice.Family r d →
      (mark p d e → mark u d e) ∧ (mark s d e → mark v d e)) :
    TailForces u v r c e P := by
  obtain ⟨a,b,left,right,body⟩ := forced
  obtain ⟨a',newLeft⟩ := RankSlice.clip u r
  obtain ⟨b',newRight⟩ := RankSlice.clip v r
  refine ⟨a',b',newLeft,newRight,localForces body ?_⟩
  intro d small
  constructor
  · intro hit
    have member := left.member hit
    exact newLeft.keeps member ((keep d small member).1 (left.forget hit))
  · intro hit
    have member := right.member hit
    exact newRight.keeps member ((keep d small member).2 (right.forget hit))

#print axioms family
#print axioms localForces
#print axioms tailForces
end LTF.RULES.RankTail.Locality
