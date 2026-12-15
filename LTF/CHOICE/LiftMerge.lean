import LTF.CHOICE.Scope
import LTF.CHOICE.LiftInitial

/-! Union of an arbitrary suffix with a new shorter prefix. The
larger of two old support bounds is a bound on the union. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

variable {x y z : X}

namespace Family
variable (F : Family D tail direct f a)

private theorem bounds {b s t : X} (o : Ordinal r b)
    (hs : r s b) (ht : r t b) :
    ∃ z, r z b ∧ ∀ i, r i s ∨ r i t → r i z := by
  rcases o.2.2 s t hs ht with e|l|l
  · subst t
    exact ⟨s,hs,fun _ h => h.elim id id⟩
  · exact ⟨t,ht,fun i h => h.elim (o.2.1 t ht s l i) id⟩
  exact ⟨s,hs,fun i h => h.elim id (o.2.1 s hs t l i)⟩

variable {F}

theorem Initial.merge (h : F.Initial) (i : Sites r tail) (p : (F.side i).Cond)
    (x : Point r a) : ∃ y : Point r a, F.cut i y = p ∧
      ∀ k, r k tail → ¬ r k i.val → ∀ n, Reads r y.val k n ↔ Reads r x.val k n := by
  have dp : TypedPure r id (fun z => ∃ k n, r k tail ∧ ¬ r k i.val ∧ OP r k n z) := by
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param tail))
      (.both (.neg (.mem (.wk .top) (.param i.val))) (TypedPure.op (.wk .top) .top (.wk (.wk .root))))
  obtain ⟨t,l⟩ := F.sets.sep _ dp x.val
  obtain ⟨y,m,g⟩ := joinReads F.sets.rows p.val t
  have trim : Trim r i.val y p.val := by
    intro z
    constructor
    · intro e
      exact ⟨(m z).mpr (.inl e),(((h.graph i p) z).mp e).2⟩
    rintro ⟨e,j,n,a',o⟩
    rcases (m z).mp e with u|u
    · exact u
    obtain ⟨_,k,w,_,b,q⟩ := (l z).mp u
    exact (b ((op_unique o q).1 ▸ a')).elim
  have off (k : X) (a' : r k tail) (b : ¬ r k i.val) (n : X) :
      Reads r y k n ↔ Reads r x.val k n := by
    rw [g]
    constructor
    · rintro (e|⟨z,u,o⟩)
      · exact (b ((h.graph i p).read.mp e).1).elim
      exact ⟨z,((l z).mp u).1,o⟩
    rintro ⟨z,u,o⟩
    exact .inr ⟨z,(l z).mpr ⟨u,k,n,a',b,o⟩,o⟩
  have c := (F.carrier _).mp x.property
  have d := h.full i p
  have extra : Ladder.Extra r ((h.onto i).down p).val tail y := by
    refine ⟨fun z u => (m z).mpr (.inl ((h.extra i p).1 z u)),?_,?_⟩
    · intro z u
      rcases (m z).mp u with e|e
      · exact (h.extra i p).2.1 z e
      obtain ⟨_,k,n,w,_,o⟩ := (l z).mp e
      exact .inr ⟨k,n,w,o⟩
    intro j b n w e q
    by_cases u : r j i.val
    · exact (h.extra i p).2.2 _ b _ _ (trim.read.mpr ⟨u,e⟩) (trim.read.mpr ⟨u,q⟩)
    exact (F.extra x).2.2 _ b _ _ ((off j b u n).mp e) ((off j b u w).mp q)
  have good : Candidate P tail direct f y := by
    refine ⟨⟨_,((h.onto i).down p).property,extra⟩,?_,?_⟩
    · intro b v
      obtain ⟨s,u,j⟩ := d.2.1 b v
      obtain ⟨s',u',j'⟩ := c.2.1 b v
      obtain ⟨w,e,q⟩ := bounds (h.limits b v) u u'
      refine ⟨w,e,?_⟩
      intro k r' t' n o
      by_cases z : r k i.val
      · exact q k (.inl (j k r' t' n (trim.read.mpr ⟨z,o⟩)))
      exact q k (.inr (j' k r' t' n ((off k t' z n).mp o)))
    intro k n b e
    by_cases z : r k i.val
    · exact d.2.2 _ _ b (trim.read.mpr ⟨z,e⟩)
    exact c.2.2 _ _ b ((off k b z n).mp e)
  let z : Point r a := ⟨y,(F.carrier _).mpr good⟩
  exact ⟨z,Subtype.ext ((F.trimmed i z).unique F.sets trim),off⟩

end Family
end Stock
#print axioms Stock.Family.Initial.merge
end LTF.CHOICE.Lift
