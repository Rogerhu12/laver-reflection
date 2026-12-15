import LTF.TOPQUOT.Induced
import LTF.TOP2.Update

/-! The supplied graph is read on actual ordered pairs. Its forward
and backward clauses survive the quotient, before any selection of
a representative for the graph itself. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.TOP2.Branch.Merge

structure Graph (r : X → X → Prop) (h : X → X) (v e : X) : Prop where
  total : ∀ x, r x v → ∃ p, r p e ∧ G.OP r x (h x) p
  sound : ∀ p, r p e → ∃ x, r x v ∧ G.OP r x (h x) p

namespace Graph
variable {r : X → X → Prop} {h : X → X} {v e : X}

theorem exactAt (g : Graph r h v e)
    (ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) (p : X) :
    r p e ↔ ∃ x, r x v ∧ B.ArithGraph.Pair r p x (h x) := by
  refine ⟨g.sound p,?_⟩
  rintro ⟨x,hx,hp⟩
  obtain ⟨q,hq,m⟩ := g.total _ hx
  have eq : p = q := TOP2.Update.pair_unique (fun {x y} => ext x y) hp m
  rwa [eq]

theorem mergedGraph (g : Graph r h v e) (L : Base r) {j : L.World → L.World}
    (square : ∀ x, L.cls (h x) = j (L.cls x)) : Graph L.mem j (L.cls v) (L.cls e) where
  total := by
    intro X hx
    obtain ⟨x,hx0,rfl⟩ := L.mem_cls.mp hx
    obtain ⟨p,hp,m⟩ := g.total _ hx0
    rw [← square]
    exact ⟨_,L.edge hp,L.op m⟩
  sound := by
    intro P hp
    obtain ⟨p,hp0,rfl⟩ := L.mem_cls.mp hp
    obtain ⟨x,hx,m⟩ := g.sound p hp0
    refine ⟨_,L.edge hx,?_⟩
    rw [← square]
    exact L.op m

end Graph

namespace Well
variable {r : X → X → Prop} {x y a : X}

theorem goodDouble (hx : G.W r x) (hy : G.W r y) (d : G.Double r x y a) :
    G.W r a := by
  apply G.W.up
  intro z hz
  rcases (d z).mp hz with rfl|rfl
  · exact hx
  exact hy

theorem goodPair (hx : G.W r x) (hy : G.W r y) (p : G.OP r x y a) :
    G.W r a := by
  obtain ⟨_,_,l,t,u⟩ := p
  exact goodDouble (goodDouble hx hx l) (goodDouble hx hy t) u

theorem leftGood (rows : G.Rows r) (ha : G.W r a) (p : G.OP r x y a) :
    G.W r x := by
  obtain ⟨l,_,d,_,m⟩ := p
  exact (ha.down ((m l).mpr (.inl rfl)) rows).down ((d x).mpr (.inl rfl)) rows

theorem oldDouble {x y a : Part r} (d : G.Double r x.val y.val a.val) :
    G.Double (edge r) x y a :=
  fun z => (d z.val).trans (or_congr
    ⟨Subtype.ext,congrArg Subtype.val⟩ ⟨Subtype.ext,congrArg Subtype.val⟩)

theorem oldPair {x y a : Part r} (p : G.OP r x.val y.val a.val) :
    G.OP (edge r) x y a := by
  obtain ⟨l,t,d,f,m⟩ := p
  exact ⟨⟨l,goodDouble x.property x.property d⟩,⟨t,goodDouble x.property y.property f⟩,
    oldDouble d,oldDouble f,oldDouble m⟩

#print axioms oldPair
end Well
#print axioms Graph.mergedGraph
end LTF.TOPQUOT
