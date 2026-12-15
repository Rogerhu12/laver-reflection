import LTF.TOP2.BranchMerge
import LTF.G.Ranks

/-!
# An extensional quotient of the whole domain

All objects have classes. The two-cycle check descends to these
classes by induction on the two matching derivations. Consequently
a strict edge, including one between old ordinal names, remains strict.
-/
namespace LTF.TOP2.Branch.Merge.Base
variable {α : Type} {r : α → α → Prop} {x y t : α}

def eqv (L : Base r) : Setoid α where
  r := Same r
  iseqv := ⟨refl,fun h => L.sym h,fun h k => L.trans h k⟩

def World (L : Base r) := Quotient L.eqv
def cls (L : Base r) (x : α) : L.World := Quotient.mk L.eqv x

variable (L : Base r)

theorem rep (X : L.World) : ∃ x, L.cls x = X := by
  refine Quotient.inductionOn X ?_
  exact fun x => ⟨x,rfl⟩

theorem eq_cls : L.cls x = L.cls y ↔ Same r x y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def mem (X Y : L.World) : Prop :=
  Quotient.lift (fun y => ∃ u, r u y ∧ L.cls u = X)
    (by
      intro a b e
      have m := L.matching (x := a) (y := b) e
      apply propext
      constructor
      · rintro ⟨u,p,q⟩
        obtain ⟨v,t,k⟩ := m.1 u p
        exact ⟨v,t,(L.eq_cls.mpr (L.sym k)).trans q⟩
      rintro ⟨v,p,q⟩
      obtain ⟨u,t,k⟩ := m.2 v p
      exact ⟨u,t,(L.eq_cls.mpr k).trans q⟩) Y

theorem mem_cls {X : L.World} : L.mem X (L.cls y) ↔ ∃ u, r u y ∧ L.cls u = X :=
  Iff.rfl

theorem atPair :
    L.mem (L.cls x) (L.cls y) ↔ ∃ u, r u y ∧ Same r x u := by
  rw [L.mem_cls]
  exact exists_congr (fun u => and_congr Iff.rfl (eq_comm.trans L.eq_cls))

theorem edge (h : r x y) : L.mem (L.cls x) (L.cls y) :=
  L.mem_cls.mpr ⟨x,h,rfl⟩

theorem extensional {X Y : L.World} (h : ∀ Z, L.mem Z X ↔ L.mem Z Y) : X = Y := by
  obtain ⟨x,rfl⟩ := L.rep X
  obtain ⟨y,rfl⟩ := L.rep Y
  apply L.eq_cls.mpr
  apply introSame
  constructor
  · intro u e
    exact L.atPair.mp ((h (L.cls u)).mp (L.edge e))
  intro v e
  obtain ⟨u,t,p⟩ := L.mem_cls.mp ((h (L.cls v)).mpr (L.edge e))
  exact ⟨u,t,L.eq_cls.mp p⟩

theorem noPair {X Y : L.World} (e : L.mem X Y) (f : L.mem Y X) : False := by
  obtain ⟨x,rfl⟩ := L.rep X
  obtain ⟨y,rfl⟩ := L.rep Y
  obtain ⟨u,uy,ux⟩ := L.mem_cls.mp e
  obtain ⟨v,vx,vy⟩ := L.mem_cls.mp f
  exact L.avoids (L.eq_cls.mp vy.symm) u x uy vx (L.eq_cls.mp ux)

theorem distinct (e : r x y) : L.cls x ≠ L.cls y := by
  intro h
  have a := L.edge e
  rw [h] at a
  exact L.noPair a a

theorem closed (h : G.Closed r t) : G.Closed L.mem (L.cls t) := by
  intro X hx Y hy
  obtain ⟨x,xt,rfl⟩ := L.mem_cls.mp hx
  obtain ⟨y,yx,rfl⟩ := L.mem_cls.mp hy
  exact L.edge (h x xt y yx)

theorem ordinal (h : G.Ordinal r t) : G.Ordinal L.mem (L.cls t) := by
  refine ⟨L.closed h.1,?_,?_⟩
  · intro X hx
    obtain ⟨x,xt,rfl⟩ := L.mem_cls.mp hx
    exact L.closed (h.2.1 x xt)
  intro X Y hx hy
  obtain ⟨x,xt,rfl⟩ := L.mem_cls.mp hx
  obtain ⟨y,yt,rfl⟩ := L.mem_cls.mp hy
  exact (h.2.2 x y xt yt).imp (congrArg L.cls) (Or.imp L.edge L.edge)

theorem limit (h : G.Limit r t) : G.Limit L.mem (L.cls t) := by
  refine ⟨L.ordinal h.1,fun no => h.2.1 (fun x hx => no _ (L.edge hx)),?_⟩
  intro X hx
  obtain ⟨x,xt,rfl⟩ := L.mem_cls.mp hx
  obtain ⟨y,yt,xy⟩ := h.2.2 x xt
  exact ⟨L.cls y,L.edge yt,L.edge xy⟩

theorem injectiveBelow (ord : G.Ordinal r t) (hx : r x t) (hy : r y t)
    (eq : L.cls x = L.cls y) : x = y := by
  rcases ord.2.2 x y hx hy with same|xy|yx
  · exact same
  · exact (L.distinct xy eq).elim
  exact (L.distinct yx eq.symm).elim

#print axioms extensional
#print axioms noPair
#print axioms limit
#print axioms injectiveBelow
end LTF.TOP2.Branch.Merge.Base
