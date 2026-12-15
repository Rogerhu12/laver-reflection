import LTF.TOPQUOT.WellTest
import LTF.TOPQUOT.Transport

/-! Restrict an extensional world to its internally well-founded
part. Projecting the omitted inputs to the empty set makes the map
total on every coded environment, including the missing tail. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
namespace Well

abbrev Part (r : X → X → Prop) := {x : X // G.W r x}

def edge (r : X → X → Prop) (a b : Part r) := r a.val b.val

structure Data (w : World M X) where
  rows : G.Rows w.mem
  ext : ∀ x y, (∀ z, w.mem z x ↔ w.mem z y) → x = y
  zero : X
  empty : ∀ x, ¬ w.mem x zero

namespace Data
variable {w : World M X} (L : Data w)

theorem goodZero : G.W w.mem L.zero :=
  G.W.up (fun x h => (L.empty x h).elim)

open Classical in
noncomputable def proj (x : X) : Part w.mem :=
  if h : G.W w.mem x then ⟨x,h⟩ else ⟨L.zero,L.goodZero⟩

theorem old (a : Part w.mem) : L.proj a.val = a := by
  rw [proj,dif_pos a.property]

theorem row (x z : X) : w.mem z (L.proj x).val ↔ G.W w.mem x ∧ w.mem z x := by
  by_cases h : G.W w.mem x
  · rw [proj,dif_pos h]
    exact ⟨fun t => ⟨h,t⟩,And.right⟩
  rw [proj,dif_neg h]
  exact ⟨fun t => (L.empty _ t).elim,fun t => (h t.1).elim⟩

theorem agree (x y : X) : EqRow w.mem x y ↔ L.proj x = L.proj y := by
  constructor
  · intro h
    apply Subtype.ext
    exact L.ext _ _ fun z => (L.row x z).trans ((h z).trans (L.row y z).symm)
  intro h z
  rw [← L.row,← L.row,h]

theorem hit (x y : X) : InRow w.mem x y ↔ edge w.mem (L.proj x) (L.proj y) := by
  unfold edge
  rw [L.row]
  constructor
  · rintro ⟨hy,z,hz,eq⟩
    have p : L.proj x = ⟨z,hy.down hz L.rows⟩ :=
      (L.agree _ _).mp eq |>.trans (L.old ⟨z,hy.down hz L.rows⟩)
    rw [p]
    exact ⟨hy,hz⟩
  rintro ⟨hy,hz⟩
  exact ⟨hy,_,hz,(L.agree _ _).mpr (L.old _).symm⟩

noncomputable def view : Presentation w language (Part w.mem) where
  proj := L.proj
  rep a := ⟨_,L.old a⟩
  mem := edge w.mem
  eqRead := by
    constructor
    · intro e
      exact (w.standard _ e).trans (((eqTest (m := 2) 0 1).eval X w.mem (w.env e)).trans
        (L.agree _ _))
    intro e
    exact (w.standard _ e).trans (((eqTest (m := 2) 1 0).eval X w.mem (w.env e)).trans
      (L.agree _ _))
  memRead := by
    constructor
    · intro e
      exact (w.standard _ e).trans (((memTest (m := 2) 0 1).eval X w.mem (w.env e)).trans
        (L.hit _ _))
    intro e
    exact (w.standard _ e).trans (((memTest (m := 2) 1 0).eval X w.mem (w.env e)).trans
      (L.hit _ _))

noncomputable def world : World M (Part w.mem) := L.view.world

theorem holds {q : M} (wf : WF q) (e : M) :
    L.world.holds q e ↔ w.holds (language.code q) e := L.view.transfer wf e

theorem value (e i : M) : L.world.value e i = L.proj (w.value e i) := rfl

#print axioms world
#print axioms holds
end Data
end Well
end LTF.TOPQUOT
