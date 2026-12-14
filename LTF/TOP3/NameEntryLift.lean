import LTF.TOP3.NameEntryMove

/-! Even when a target value is unconstrained, an entry in a
moved graph has a source entry. The inverse is applied first to
the graph, then the ordered pair, and finally its second member. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}

theorem Pairing.small (e : Pairing x y z) (o : Depth u u z) : Bounded u z := by
  rcases oldOrLarge o with b|⟨i,k,rfl,p⟩
  · exact b
  have high : lt (add x y) (beta (add x y)) := snd_lt_pair ..
  have ma := (e (beta (add x y))).mp (H6.Names.comparable.mpr (.inl p))
  rcases ma with eq|eq
  · have top := lt_of_le_of_lt (le_add_right x y) high
    rw [eq] at top
    exact (lt_irrefl _ top).elim
  · have top := lt_of_le_of_lt (le_add_left x y) high
    rw [eq] at top
    exact (lt_irrefl _ top).elim

theorem orderedDepth (op : G.OP mem y z x) (o : Depth u u x) :
    Depth u u y ∧ Depth u u z := by
  have old := opBounded o op
  obtain ⟨A,B,aa,bb,cc⟩ := op
  have both := Pairing.small bb (old B ((cc B).mpr (.inr rfl)))
  exact ⟨both _ ((bb y).mpr (.inl rfl)),both _ ((bb z).mpr (.inr rfl))⟩

theorem entryDepth (rd : G.Reads mem x y z) (o : Depth u u x) :
    Depth u u y ∧ Depth u u z := by
  have old := graphBounded o rd
  obtain ⟨A,me,op⟩ := rd
  exact orderedDepth op (old _ me)

theorem boundedPull (l : lt (num 0) h) (a : Ok s u x) (r : Row T h j)
    (m : lt (T.action j u) s) (b : Bounded (T.action j u) (push s t j x))
    (e : mem z (push s t j x)) : ∃ y, Ok s u y ∧ push s t j y = z := by
  have old := boundedReflect l a r m b
  have f := faithful l (lt_of_le_of_lt (zero_le _) a.1) r
  obtain ⟨y,me,g⟩ := old.inverse f (action l a r m).1 e
  exact ⟨y,⟨a.1,old _ me⟩,push_eq g⟩

theorem orderedPull (l : lt (num 0) h) (a : Ok s u x) (r : Row T h j)
    (m : lt (T.action j u) s) (op : G.OP mem y z (push s t j x)) :
    ∃ b c, Ok s u b ∧ Ok s u c ∧ push s t j b = y ∧ push s t j c = z := by
  have old := opBounded (action l a r m).2.2 op
  obtain ⟨A,B,aa,bb,cc⟩ := op
  obtain ⟨t,ot,eq⟩ := boundedPull l a r m old ((cc B).mpr (.inr rfl))
  rw [← eq] at bb
  have both := Pairing.small bb (action l ot r m).2.2
  obtain ⟨b,ob,eb⟩ := boundedPull l ot r m both ((bb y).mpr (.inl rfl))
  obtain ⟨c,oc,ec⟩ := boundedPull l ot r m both ((bb z).mpr (.inr rfl))
  exact ⟨b,c,ob,oc,eb,ec⟩

theorem entryPull (l : lt (num 0) h) (a : Ok s u x) (r : Row T h j)
    (m : lt (T.action j u) s) (rd : G.Reads mem (push s t j x) y z) :
    ∃ b c, Ok s u b ∧ Ok s u c ∧ G.Reads mem x b c ∧
      push s t j b = y ∧ push s t j c = z := by
  have old := graphBounded (action l a r m).2.2 rd
  have found : ∃ b c, Ok s u b ∧ Ok s u c ∧ push s t j b = y ∧ push s t j c = z := by
    obtain ⟨A,me,op⟩ := rd
    obtain ⟨w,ow,eq⟩ := boundedPull l a r m old me
    rw [← eq] at op
    exact orderedPull l ow r m op
  obtain ⟨b,c,ob,oc,eb,ec⟩ := found
  rw [← eb,← ec] at rd
  exact ⟨b,c,ob,oc,(moveEntry l a ob oc r m).mpr rd,eb,ec⟩

theorem entryLift (l : lt (num 0) h) (a : Ok s u x) (b : Ok s u y) (r : Row T h j)
    (m : lt (T.action j u) s) (rd : G.Reads mem (push s t j x) (push s t j y) z) :
    ∃ c, G.Reads mem x y c ∧ push s t j c = z := by
  obtain ⟨A,B,oa,_,me,eq,ey⟩ := entryPull l a r m rd
  obtain rfl := (respects l oa b r m).1.mpr eq
  exact ⟨B,me,ey⟩

#print axioms entryDepth
#print axioms entryPull
#print axioms entryLift
end LTF.TOP3.Command.Names
