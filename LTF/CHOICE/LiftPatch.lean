import LTF.CHOICE.Scope
import LTF.CHOICE.LiftDense

/-! Replacing a single coordinate pair. The stored prefix at that
coordinate is unchanged. At a direct limit the extra coordinate is
absorbed by one larger ordinal bound. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q : Poset r} {H : P.Cond → Prop}
  {b d k l i j c β x y u v n t : X} {S : Base r}

def Patch (r : X → X → Prop) (i n x y : X) :=
  ∀ z, r z y ↔ (r z x ∧ ¬ ∃ a, OP r i a z) ∨ OP r i n z

theorem patch (S : Collapse.Sets r) (i n x : X) : ∃ y, Patch r i n x y := by
  have pure : TypedPure r id (fun z => ¬ ∃ a, OP r i a z) := by
    apply TypedPure.neg
    apply TypedPure.ex
    exact TypedPure.op (.param i) .top (.wk .root)
  obtain ⟨t,e⟩ := S.sep _ pure x
  obtain ⟨p,o⟩ := S.rows.op i n
  obtain ⟨v,k⟩ := S.rows.two p p
  obtain ⟨y,l⟩ := S.rows.join t v
  refine ⟨y,?_⟩
  intro z
  apply (l z).trans
  apply or_congr (e z)
  constructor
  · intro m
    have q := ((k z).mp m).elim id id
    rwa [q]
  exact fun h => (k z).mpr (.inl (S.pairEq h o))

namespace Patch
variable {tail : X} (h : Patch r i n x y)
include h

theorem hit (S : Collapse.Sets r) : Reads r y i n := by
  obtain ⟨p,o⟩ := S.rows.op i n
  exact ⟨p,(h p).mpr (.inr o),o⟩

theorem one (a : Reads r y i v) : v = n := by
  obtain ⟨p,k,o⟩ := a
  rcases (h p).mp k with e|e
  · exact (e.2 ⟨v,o⟩).elim
  exact (op_unique o e).2

theorem other (a : j ≠ i) : Reads r y j v ↔ Reads r x j v := by
  constructor
  · rintro ⟨p,b,o⟩
    rcases (h p).mp b with e|e
    · exact ⟨p,e.1,o⟩
    exact (a (op_unique o e).1).elim
  rintro ⟨p,b,o⟩
  refine ⟨p,(h p).mpr (.inl ⟨b,?_⟩),o⟩
  rintro ⟨v,e⟩
  exact a (op_unique o e).1

theorem trim (S : Collapse.Sets r) (d : Stock.Trim r i x u) : Stock.Trim r i y u := by
  intro z
  apply (d z).trans
  constructor
  · rintro ⟨a,j,m,l,o⟩
    refine ⟨(h z).mpr (.inl ⟨a,?_⟩),j,m,l,o⟩
    rintro ⟨_,e⟩
    exact S.irrefl i ((op_unique o e).1 ▸ l)
  rintro ⟨a,j,m,l,o⟩
  rcases (h z).mp a with e|e
  · exact ⟨e.1,j,m,l,o⟩
  exact (S.irrefl i ((op_unique o e).1 ▸ l)).elim

theorem extra (a : Ladder.Extra r u tail x) (l : r i tail) (d : Apart r u tail) :
    Ladder.Extra r u tail y := by
  refine ⟨?_,?_,?_⟩
  · intro z e
    refine (h z).mpr (.inl ⟨a.1 _ e,?_⟩)
    rintro ⟨v,o⟩
    exact d i l v ⟨z,e,o⟩
  · intro z e
    rcases (h z).mp e with k|k
    · exact a.2.1 z k.1
    exact .inr ⟨i,n,l,k⟩
  intro j m v w e q
  by_cases b : j = i
  · subst j
    exact (h.one e).trans (h.one q).symm
  exact a.2.2 j m v w ((h.other b).mp e) ((h.other b).mp q)

theorem bounded (a : Ladder.Bounded r tail x b) (d : Limit r b) :
    Ladder.Bounded r tail y b := by
  obtain ⟨s,k,g⟩ := a
  have m : ∃ z, r z b ∧ (∀ u, r u s → r u z) ∧ (r i b → r i z) := by
    by_cases l : r i b
    · rcases d.1.2.2 s i k l with e|e|e
      · subst s
        obtain ⟨u,v,j⟩ := d.2.2 i l
        exact ⟨u,v,d.1.2.1 u v i j,fun _ => j⟩
      · obtain ⟨u,v,j⟩ := d.2.2 i l
        exact ⟨u,v,d.1.2.1 u v s (d.1.2.1 u v i j s e),fun _ => j⟩
      exact ⟨s,k,fun _ p => p,fun _ => e⟩
    exact ⟨s,k,fun _ p => p,fun z => (l z).elim⟩
  obtain ⟨z,t,r',w⟩ := m
  refine ⟨z,t,?_⟩
  intro j e f v o
  by_cases p : j = i
  · subst j
    exact w e
  exact r' j (g j e f v ((h.other p).mp o))

end Patch
#print axioms Patch.bounded
end LTF.CHOICE.Lift
