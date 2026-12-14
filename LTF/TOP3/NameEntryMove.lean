import LTF.TOP3.NameOrderReflect

/-! Positive and negative transport of literal ordered pairs
and graph entries at the bounded names of an actual row. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}

theorem moveOrdered (l : lt (num 0) h) (a : Ok s u x) (b : Ok s u y) (c : Ok s u z)
    (r : Row T h j) (m : lt (T.action j u) s) :
    G.OP mem y z x ↔ G.OP mem (push s t j y) (push s t j z) (push s t j x) := by
  refine ⟨?_,orderedReflect T l a b c r m⟩
  intro yes
  have old := opBounded a.2 yes
  obtain ⟨A,B,aa,bb,cc⟩ := yes
  have oa : Ok s u A := ⟨a.1,old _ ((cc A).mpr (.inl rfl))⟩
  have ob : Ok s u B := ⟨a.1,old _ ((cc B).mpr (.inr rfl))⟩
  exact ⟨_,_,Pairing.moves aa l b b oa r m,Pairing.moves bb l b c ob r m,
    Pairing.moves cc l oa ob a r m⟩

theorem moveEntry (l : lt (num 0) h) (a : Ok s u x) (b : Ok s u y) (c : Ok s u z)
    (r : Row T h j) (m : lt (T.action j u) s) :
    G.Reads mem x y z ↔ G.Reads mem (push s t j x) (push s t j y) (push s t j z) := by
  refine ⟨?_,entryReflect T l a b c r m⟩
  intro yes
  have old := graphBounded a.2 yes
  obtain ⟨A,me,op⟩ := yes
  have oa : Ok s u A := ⟨a.1,old _ me⟩
  exact ⟨_,(respects l oa a r m).2.mp me,(moveOrdered l oa b c r m).mp op⟩

#print axioms moveOrdered
#print axioms moveEntry
end LTF.TOP3.Command.Names
