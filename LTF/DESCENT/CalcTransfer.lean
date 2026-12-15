import LTF.TOPQUOT.Omega

/-! The graph stores an ordered pair of inputs followed by one
output. Ordered pairs computed in the good part are still pairs in
the outer world since all the members of a good set are good. -/
namespace LTF.TOPQUOT
open LTF.A.Model (Ops IsPA)
open LTF.B.ArithGraph
variable {M X : Type} [Ops M] [IsPA M]

def CalcCell (r : X → X → Prop) (g x y z : X) :=
  ∃ p, G.OP r x y p ∧ Entry r g p z

namespace Well
variable {r : X → X → Prop} {x y p : Part r}

private theorem liftCalcDouble (rows : G.Rows r) (h : G.Double (edge r) x y p) :
    G.Double r x.val y.val p.val := by
  intro z
  constructor
  · intro hz
    let t : Part r := ⟨z,p.property.down hz rows⟩
    exact ((h t).mp hz).imp (congrArg Subtype.val) (congrArg Subtype.val)
  rintro (rfl|rfl)
  · exact (h x).mpr (Or.inl rfl)
  exact (h y).mpr (Or.inr rfl)

theorem liftCalcPair (rows : G.Rows r) (h : G.OP (edge r) x y p) :
    G.OP r x.val y.val p.val := by
  obtain ⟨u,v,s,t,c⟩ := h
  exact ⟨u.val,v.val,liftCalcDouble rows s,liftCalcDouble rows t,liftCalcDouble rows c⟩

end Well

namespace Kit
variable {D : Table M} (L : Kit D.raw) (A : D.Arithmetic) {i j k p z : M}

theorem outerDoubleName (h : D.doubleName i j p) :
    G.Double L.outer.mem (L.outer.read i) (L.outer.read j) (L.outer.read p) := by
  intro y
  rw [L.rawMem]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ((h u).mp hu).imp L.outerEq L.outerEq
  rintro (rfl|rfl)
  · exact ⟨i,(h i).mpr (Or.inl (D.equiv.refl i)),rfl⟩
  exact ⟨j,(h j).mpr (Or.inr (D.equiv.refl j)),rfl⟩

theorem outerOpName (h : D.opName i j p) :
    G.OP L.outer.mem (L.outer.read i) (L.outer.read j) (L.outer.read p) := by
  obtain ⟨u,v,s,t,c⟩ := h
  exact ⟨L.outer.read u,L.outer.read v,L.outerDoubleName s,L.outerDoubleName t,
    L.outerDoubleName c⟩

theorem labelOpName (hi : L.Retained i) (hj : L.Retained j) (h : D.opName i j p) :
    L.Retained p ∧ G.OP L.world.mem (L.label i) (L.label j) (L.label p) := by
  have pair := L.outerOpName h
  have hp : L.Retained p := Well.goodPair hi hj pair
  refine ⟨hp,?_⟩
  apply Well.oldPair (r := L.outer.mem)
  rw [L.asLabel hi,L.asLabel hj,L.asLabel hp]
  exact pair

#print axioms labelOpName
end Kit
end LTF.TOPQUOT
