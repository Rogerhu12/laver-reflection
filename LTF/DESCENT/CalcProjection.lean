import LTF.DESCENT.CalcTransfer

/-! Recover the operands in a surviving graph cell from pair
uniqueness before using congruence of the raw operation. In particular
the output label is known to survive before it is projected. -/
namespace LTF.TOPQUOT
open LTF.A.Model (Ops IsPA)
open LTF.B.ArithGraph
variable {M X : Type} [Ops M] [IsPA M]

namespace Kit
variable {D : Table M} (L : Kit D.raw) (A : D.Arithmetic) {i j k p z : M}

variable {f : M → M → M} {g : M}

private theorem putCalcCell (hi : L.Retained i) (hj : L.Retained j) (hz : L.Retained z)
    (h : ∃ q, D.R q g ∧ D.triple i j z q) :
    CalcCell L.world.mem (L.row (D.cls g)) (L.label i) (L.label j) (L.label z) := by
  obtain ⟨q,hq,p,hp,ho⟩ := h
  obtain ⟨kept,inputs⟩ := L.labelOpName hi hj hp
  obtain ⟨good,out⟩ := L.labelOpName kept hz ho
  refine ⟨L.label p,inputs,L.label q,?_,out⟩
  apply (L.data.through L.cuts (L.outer.read g) (L.label q)).mpr
  rw [L.asLabel good]
  exact L.outerIn hq

private theorem readCalcCell (op : D.Operation A.block f)
    (sound : ∀ q, D.R q g → ∃ a b, D.R a A.block ∧ D.R b A.block ∧ D.triple a b (f a b) q)
    (hi : L.Digit A i) (hj : L.Digit A j) {v : L.Sets}
    (h : CalcCell L.world.mem (L.row (D.cls g)) (L.label i) (L.label j) v) :
    L.Retained (f i j) ∧ L.label (f i j) = v := by
  obtain ⟨u,pair,t,ht,out⟩ := h
  have mem := (L.data.through L.cuts (L.outer.read g) t).mp ht
  obtain ⟨q,hq,eq⟩ := (L.rawMem t.val g).mp mem
  obtain ⟨a,b,ha,hb,p,hp,ho⟩ := sound q hq
  have raw := L.outerOpName ho
  rw [eq] at raw
  have row : G.OP L.outer.mem u.val v.val t.val :=
    Well.liftCalcPair (r := L.outer.mem) (x := u) (y := v) (p := t) L.data.rows out
  obtain ⟨first,last⟩ := G.op_unique row raw
  have prev : G.OP L.outer.mem (L.label i).val (L.label j).val u.val :=
    Well.liftCalcPair (r := L.outer.mem) (x := L.label i) (y := L.label j)
      (p := u) L.data.rows pair
  rw [L.asLabel hi.2.1,L.asLabel hj.2.1,first] at prev
  obtain ⟨left,right⟩ := G.op_unique prev (L.outerOpName hp)
  have agree := op.respects i j a b hi.1 hj.1
    (L.reflectEq A hi.1 ha left) (L.reflectEq A hj.1 hb right)
  have result : L.outer.read (f i j) = v.val := (L.outerEq agree).trans last.symm
  have kept : L.Retained (f i j) := by
    unfold Retained
    rw [result]
    exact v.property
  exact ⟨kept,Subtype.ext ((L.asLabel kept).trans result)⟩

theorem operationRow (op : D.Operation A.block f) :
    ∃ g : L.Sets, ∀ i j, L.Digit A i → L.Digit A j → ∀ v : L.Sets,
      CalcCell L.world.mem g (L.label i) (L.label j) v ↔
        L.Retained (f i j) ∧ L.label (f i j) = v := by
  obtain ⟨g,total,sound⟩ := op.graph
  refine ⟨L.row (D.cls g),?_⟩
  intro i j hi hj v
  refine ⟨L.readCalcCell A op sound hi hj,?_⟩
  rintro ⟨kept,rfl⟩
  exact L.putCalcCell hi.2.1 hj.2.1 kept (total i j hi.1 hj.1)

#print axioms operationRow
end Kit
end LTF.TOPQUOT
