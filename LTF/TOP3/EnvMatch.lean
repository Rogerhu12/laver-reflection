import LTF.TOP3.EnvEdit

/-! Simultaneous binder updates. A relation for substituting y for x
compares the value of x on the left to that of y on the right. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M}
  {T : Table s t} {P : Slots T h M}
  {d b e f i j k u v x y z : M}

def Rename (d b x y e f : M) :=
  Off d b x e f ∧ ∀ z, At d b e x z ↔ At d b f y z

theorem Rename.act (p : Finite P b) (r : Rename d b x y e f) (j : M) :
    Rename d b x y (Env.act p d j e) (Env.act p d j f) := by
  refine ⟨r.1.act p j,?_⟩
  intro z
  constructor
  · intro a
    obtain ⟨_,m,w,q,g⟩ := ((acts p d j e).2 x z).mp a
    have k := (r.2 w).mp q
    exact ((acts p d j f).2 y z).mpr ⟨k.1,m,w,k,g⟩
  · intro a
    obtain ⟨_,m,w,q,g⟩ := ((acts p d j f).2 y z).mp a
    have k := (r.2 w).mpr q
    exact ((acts p d j e).2 x z).mpr ⟨k.1,m,w,k,g⟩

theorem renamed (p : Finite P b) (g : Good P d b u f) (l : lt x d) (m : lt y d) :
    ∃ e, Good P d b u e ∧ Rename d b x y e f := by
  obtain ⟨a,q⟩ := g.get m
  obtain ⟨e,h,o,k⟩ := install p g l (g.ok q)
  refine ⟨e,h,o.symm,fun z => ?_⟩
  exact ⟨fun r => by rw [h.unique r k]; exact q,
    fun r => by rw [g.unique r q]; exact k⟩

theorem matchOff (p : Finite P b) {g : M} (r : Off d b x e f) (l : lt i d)
    (a : Good P d b u f) (c : Good P d b u g) (w : Off d b i e g) :
    ∃ v, Good P d b u v ∧ Off d b i f v ∧ Off d b x g v := by
  obtain ⟨y,q⟩ := c.get l
  obtain ⟨v,h,o,m⟩ := install p a l (c.ok q)
  refine ⟨v,h,o,?_⟩
  intro j n z
  by_cases ij : j = i
  · subst j
    exact ⟨fun k => by rw [c.unique k q]; exact m,
      fun k => by rw [h.unique k m]; exact q⟩
  exact (w j ij z).symm.trans ((r j n z).trans (o j ij z))

theorem matchLeft (p : Finite P b) {g : M} (r : Rename d b x y e f)
    (l : lt i d) (nx : i ≠ x) (ny : i ≠ y)
    (a : Good P d b u f) (c : Good P d b u g) (w : Off d b i e g) :
    ∃ v, Good P d b u v ∧ Off d b i f v ∧ Rename d b x y g v := by
  obtain ⟨v,h,o,m⟩ := matchOff p r.1 l a c w
  exact ⟨v,h,o,m,fun z => (w _ (Ne.symm nx) z).symm.trans
    ((r.2 z).trans (o _ (Ne.symm ny) z))⟩

theorem matchRight (p : Finite P b) {g : M} (r : Rename d b x y e f)
    (l : lt i d) (nx : i ≠ x) (ny : i ≠ y)
    (a : Good P d b u e) (c : Good P d b u g) (w : Off d b i f g) :
    ∃ v, Good P d b u v ∧ Off d b i e v ∧ Rename d b x y v g := by
  obtain ⟨v,h,o,m⟩ := matchOff p r.1.symm l a c w
  exact ⟨v,h,o,m.symm,fun z => (o _ (Ne.symm nx) z).symm.trans
    ((r.2 z).trans (w _ (Ne.symm ny) z))⟩

#print axioms renamed
#print axioms matchLeft
#print axioms matchRight
end LTF.TOP3.Command.Env
