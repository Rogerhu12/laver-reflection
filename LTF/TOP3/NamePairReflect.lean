import LTF.TOP3.NameDouble
import LTF.H6.FiniteGraph

/-! A moved ordered pair cannot be assembled from new ordinal
predecessors. An ordered pair is never an ordinal, so both the pair
and any name containing it admit inverse images of all members. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}

theorem boundedReflect (l : lt (num 0) h) (a : Ok s u x) (r : Row T h j)
    (m : lt (T.action j u) s) (b : Bounded (T.action j u) (push s t j x)) :
    Bounded u x := by
  rcases oldOrLarge a.2 with q|⟨i,k,rfl,pos⟩
  · exact q
  have f := faithful l (lt_of_le_of_lt (zero_le _) a.1) r
  have z := ordMove f.base (width (T.action j u))
  have q := (moveMem f (actOrder T r.small) z (action l a r m).1).mp
    (H6.Names.comparable.mpr (.inl pos))
  exact (fresh _ (b _ q)).elim

theorem Pairing.reflects (l : lt (num 0) h) (a : Ok s u x) (b : Ok s u y)
    (c : Ok s u z) (r : Row T h j) (m : lt (T.action j u) s)
    (g : Pairing (push s t j x) (push s t j y) (push s t j z)) : Pairing x y z := by
  have old := boundedReflect l c r m
    (g.bounded (action l a r m).2.2 (action l b r m).2.2)
  intro w
  constructor
  · intro t
    have o : Ok s u w := ⟨a.1,old _ t⟩
    have e := (g _).mp ((respects l o c r m).2.mp t)
    exact e.imp (respects l o a r m).1.mpr (respects l o b r m).1.mpr
  rintro (rfl|rfl)
  · exact (respects l a c r m).2.mpr ((g _).mpr (.inl rfl))
  · exact (respects l b c r m).2.mpr ((g _).mpr (.inr rfl))

theorem opNotOrd (g : G.OP mem x y (ord i k)) : False := by
  obtain ⟨a,b,c,d,e⟩ := g
  have m := H6.Names.ordinalHasZero ((e a).mpr (.inl rfl))
  rcases (e _).mp m with f|f
  · rw [← f] at c
    exact H6.Names.zeroEmpty x ((c _).mpr (.inl rfl))
  · rw [← f] at d
    exact H6.Names.zeroEmpty x ((d _).mpr (.inl rfl))

theorem opBounded (t : Depth u u z) (g : G.OP mem x y z) : Bounded u z := by
  rcases oldOrLarge t with q|⟨_,_,rfl,_⟩
  · exact q
  · exact (opNotOrd g).elim

theorem graphBounded (t : Depth u u z) (g : G.Reads mem z x y) : Bounded u z := by
  rcases oldOrLarge t with q|⟨_,_,rfl,_⟩
  · exact q
  obtain ⟨w,b,e⟩ := g
  obtain ⟨_,_,rfl,_⟩ := H6.Names.mem_ord.mp b
  exact (opNotOrd e).elim

#print axioms Pairing.reflects
#print axioms graphBounded
end LTF.TOP3.Command.Names
