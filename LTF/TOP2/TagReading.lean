import LTF.TOP2.TagBisim

/-!
# Reading the padded guarded levels

The upper names are exactly the points of the original trial.
Matching supplies a new child when a parent representative changes.
Both directions retain the given class of the child.

The general proof only needs equivalence of the actual similarity
relation. On all guarded labels this follows from the extension test.
The closure sequent uses just the component and foundation.
-/
namespace LTF.TOP2.TagReading
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (atUn atRel pop)
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path data)
open LTF.TOP2.Interface
open LTF.TOP2.TagLevel (Point reader relation)
open LTF.TOP2.Intersections (combine)
open LTF.TOP2.Interface.Padding (Component)

def guard (f : Form 10) := (data f reader).old

def edge (f P : Form 10) :=
  (Guard.guarded f (combine f reader (Probes.test f reader P))).edge

def padded (f P : Form 10) := Interface.Tag.padded (guard f) (edge f P)

variable {M : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  {f P : Form 10}

theorem component (shape : a.edge = padded f P) (ρ : Fin 8 → M) :
    Component (relation f P ρ) (Rows.edge a ρ) (fun x => x.val) := by
  let o := combine f reader (Probes.test f reader P)
  have fits : TagTest.Fits (guard f) (edge f P) ρ
      (TagCut.prior f reader ρ) (GuardCut.edge f o ρ) :=
    ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  exact Interface.Tag.component (U := guard f) (E := edge f P) shape fits

private theorem sameAt (same : a.sim = Endpoint.Raw.sim a.edge) (ρ : Fin 8 → M) (x y : M) :
    Typed.same a ρ x y ↔ G.Sim (Rows.edge a ρ) x y := by
  unfold Typed.same
  rw [same]
  exact LV.simAt a.edge ρ x y

theorem similar (shape : a.edge = padded f P) (same : a.sim = Endpoint.Raw.sim a.edge)
    (x y : Point f ρ) :
    Typed.same a ρ x.val y.val ↔ G.Sim (relation f P ρ) x y :=
  (sameAt same ρ x.val y.val).trans ((component shape ρ).similar x y)

private theorem changeParent (same : a.sim = Endpoint.Raw.sim a.edge)
    (closed : ∀ y, Typed.upper a ρ y → ∀ x, Rows.edge a ρ x y → Typed.upper a ρ x)
    (symm : ∀ t, Typed.upper a ρ t → ∀ u, Typed.upper a ρ u →
      Typed.same a ρ t u → Typed.same a ρ u t)
    (trans : ∀ t, Typed.upper a ρ t → ∀ u, Typed.upper a ρ u →
      ∀ v, Typed.upper a ρ v → Typed.same a ρ t u → Typed.same a ρ u v →
        Typed.same a ρ t v) :
    ∀ t, Typed.upper a ρ t → ∀ u v, Typed.upper a ρ u → Typed.same a ρ t u →
      Typed.upper a ρ v → (Typed.member a ρ v u ↔ Typed.member a ρ v t) := by
  intro t ht u v hu h hv
  have m := ((sameAt same ρ t u).mp h).matching
  constructor
  · rintro ⟨w,wu,hw,wv⟩
    obtain ⟨x,xt,xw⟩ := m.2 w wu
    have hx := closed t ht x xt
    exact ⟨x,xt,hx,trans x hx w hw v hv ((sameAt same ρ x w).mpr xw) wv⟩
  · rintro ⟨w,wt,hw,wv⟩
    obtain ⟨x,xu,wx⟩ := m.1 w wt
    have hx := closed u hu x xu
    have xw := symm w hw x hx ((sameAt same ρ w x).mpr wx)
    exact ⟨x,xu,hx,trans x hx w hw v hv xw wv⟩

variable [IsPA M]

section
variable {α : Type} {r : α → α → Prop} {i : α → M}
  (C : Component r (Rows.edge a ρ) i) (good : ∀ x, G.W r x)
  (upper : a.upper = Endpoint.Raw.well a.edge)
  (same : a.sim = Endpoint.Raw.sim a.edge)

include C good upper in
theorem typedOn (d : M) :
    Typed.upper a ρ d ↔ ∃ x, i x = d := by
  unfold Typed.upper
  rw [upper,LV.wellAt]
  refine ⟨C.covers d,?_⟩
  rintro ⟨x,rfl⟩
  exact (C.well x).mpr (good x)

include C same in
theorem similarOn (x y : α) : Typed.same a ρ (i x) (i y) ↔ G.Sim r x y :=
  (sameAt same ρ (i x) (i y)).trans (C.similar x y)

include C good upper in
theorem underOn :
    ∀ y, Typed.upper a ρ y → ∀ x, Rows.edge a ρ x y → Typed.upper a ρ x := by
  intro y hy x e
  obtain ⟨z,rfl⟩ := (typedOn C good upper y).mp hy
  exact (typedOn C good upper x).mpr (C.down z x e)

include C good upper in
theorem closedOn : sat ρ (Rows.closed a) := by
  simp only [Rows.closed,sat,atUn 1,atUn 2,atRel 2,pop 0,pop 1]
  exact underOn C good upper

include C good upper same in
theorem lawsOn (E : Equivalence (G.Sim r)) : Typed.Laws a ρ := by
  have symm : ∀ t, Typed.upper a ρ t → ∀ u, Typed.upper a ρ u →
      Typed.same a ρ t u → Typed.same a ρ u t := by
    intro t ht u hu h
    obtain ⟨x,rfl⟩ := (typedOn C good upper t).mp ht
    obtain ⟨y,rfl⟩ := (typedOn C good upper u).mp hu
    exact (similarOn C same y x).mpr (E.symm ((similarOn C same x y).mp h))
  have trans : ∀ t, Typed.upper a ρ t → ∀ u, Typed.upper a ρ u →
      ∀ v, Typed.upper a ρ v → Typed.same a ρ t u → Typed.same a ρ u v →
        Typed.same a ρ t v := by
    intro t ht u hu v hv e g
    obtain ⟨x,rfl⟩ := (typedOn C good upper t).mp ht
    obtain ⟨y,rfl⟩ := (typedOn C good upper u).mp hu
    obtain ⟨z,rfl⟩ := (typedOn C good upper v).mp hv
    exact (similarOn C same x z).mpr
      (E.trans ((similarOn C same x y).mp e) ((similarOn C same y z).mp g))
  refine ⟨?_,symm,trans,changeParent same (underOn C good upper) symm trans⟩
  intro t ht
  obtain ⟨x,rfl⟩ := (typedOn C good upper t).mp ht
  exact (similarOn C same x x).mpr (E.refl x)
end

variable (shape : a.edge = padded f P) (upper : a.upper = Endpoint.Raw.well a.edge)
  (same : a.sim = Endpoint.Raw.sim a.edge) (tr : sat ρ trial5.lift.lift.lift)
  (p : M) (hp : sat (ext p ρ) (first path))

include shape upper tr hp in
theorem typed (d : M) :
    Typed.upper a ρ d ↔ ∃ x : Point f ρ, x.val = d :=
  typedOn (component shape ρ) (TagLevel.well f P ρ tr p hp) upper d

include shape upper tr hp in
theorem under :
    ∀ y, Typed.upper a ρ y → ∀ x, Rows.edge a ρ x y → Typed.upper a ρ x :=
  underOn (component shape ρ) (TagLevel.well f P ρ tr p hp) upper

include shape upper tr hp in
theorem closed : sat ρ (Rows.closed a) :=
  closedOn (component shape ρ) (TagLevel.well f P ρ tr p hp) upper

include shape upper same tr hp in
theorem laws (more : TagBisim.ExtensionCut (relation f P ρ)) :
    Typed.Laws a ρ := by
  have pos := TagRecord.pathPositive ρ tr p ((G.UnitPA.first_spec path ρ p).mp hp).1
  have back := TagBisim.complete (TagLevel.rows f P ρ tr p hp pos) more
  exact lawsOn (component shape ρ) (TagLevel.well f P ρ tr p hp) upper same
    ⟨TagBisim.reflexive tr p hp back,TagBisim.symmetric tr p hp back,
      TagBisim.transitive tr p hp back⟩

#print axioms typedOn
#print axioms similarOn
#print axioms underOn
#print axioms closedOn
#print axioms lawsOn
#print axioms component
#print axioms similar
#print axioms typed
#print axioms under
#print axioms closed
#print axioms laws
end LTF.TOP2.TagReading
