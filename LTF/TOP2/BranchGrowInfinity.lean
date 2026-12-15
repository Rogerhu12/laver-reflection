import LTF.TOP2.BranchGrowFormula

/-!
# The original infinity axiom on the quotient

An empty member and the successors supplied by the raw axiom
give all empties and all successors on the quotient, by its
extensionality. This object will bound the natural induction cut.
-/
namespace LTF.TOP2.Branch.Grow
open LTF.B.ArithGraph (InOmega)
variable {α : Type} {r : α → α → Prop} {U x y : α}

def Inductive (r : α → α → Prop) (U : α) :=
  (∀ z, (∀ u, ¬ r u z) → r z U) ∧ (∀ x, r x U → ∀ y, B.IsSucc r x y → r y U)

theorem naturalAt (ind : Inductive r U) (h : InOmega r x) : r x U :=
  (TOP3.Critical.natural x).mp h U ind.1 ind.2

theorem zeroAt (empty : ∀ z, ¬ r z x) : InOmega r x :=
  (TOP3.Critical.natural x).mpr (fun _ start _ => start x empty)

theorem nextAt (h : InOmega r x) (s : B.IsSucc r x y) : InOmega r y :=
  (TOP3.Critical.natural y).mpr (fun U init step =>
    step x ((TOP3.Critical.natural x).mp h U init step) y s)

end LTF.TOP2.Branch.Grow

namespace LTF.TOP2.Branch.Merge.Base
variable {α : Type} {r : α → α → Prop} {x y : α} (L : Base r)

theorem succ (h : B.IsSucc r x y) : B.IsSucc L.mem (L.cls x) (L.cls y) := by
  intro Z
  constructor
  · intro hit
    obtain ⟨z,zy,rfl⟩ := L.mem_cls.mp hit
    exact ((h z).mp zy).imp L.edge (congrArg L.cls)
  rintro (hit|rfl)
  · obtain ⟨z,zx,rfl⟩ := L.mem_cls.mp hit
    exact L.edge ((h z).mpr (.inl zx))
  exact L.edge ((h x).mpr (.inr rfl))

private theorem rawInfinity (a : α) (law : B.Valid r B.ZAx.infinity.form) :
    ∃ U, (∃ e, (∀ z, ¬ r z e) ∧ r e U) ∧
      ∀ x, r x U → ∃ y, B.IsSucc r x y ∧ r y U := by
  have h := law (fun _ => a)
  simp [B.ZAx.form,B.holds_exF,B.holds_andF,B.holds_emptyAt,B.holds_succAt,
    B.Fm.Holds,B.Fm.setAt] at h
  exact h

theorem infinity (a : α) (law : B.Valid r B.ZAx.infinity.form) :
    ∃ U, Grow.Inductive L.mem U := by
  obtain ⟨u,⟨e,empty,eu⟩,step⟩ := rawInfinity a law
  refine ⟨L.cls u,?_,?_⟩
  · intro Z hz
    have eq : Z = L.cls e := L.extensional (fun z =>
      ⟨fun h => (hz z h).elim,fun h => (L.empty empty z h).elim⟩)
    exact eq.symm ▸ L.edge eu
  intro X hx Y s
  obtain ⟨x,xu,rfl⟩ := L.mem_cls.mp hx
  obtain ⟨y,sy,yu⟩ := step x xu
  have eq : Y = L.cls y := L.extensional (fun z => (s z).trans (L.succ sy z).symm)
  exact eq.symm ▸ L.edge yu

#print axioms succ
#print axioms infinity
end LTF.TOP2.Branch.Merge.Base
