import LTF.TOP2.TagTest
import LTF.TOP2.InterfacePadding

/-!
# The table input from the ten named requests on a cut

The original arithmetic presentation fixes a cut formula and an
edge formula. Off the cut the displayed edge adds singleton loops.
The only row operations are on the cut itself.

The same parameters used for the ten requests give a quotient and a
reading of the displayed formulas. Separation applies only on the
component. The six witnesses remain in their original context.
-/
namespace LTF.TOP2.Interface.Tag
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (edge env un atUn)
open LTF.TOP3 (Reading)
open LTF.TOP2.TagTest (Fits Requests rel)
open LTF.TOP2.Interface.Padding (Component)

variable {M : Type} [Ops M] {ρ : Fin 8 → M} {a : I.Levels}
  {U : Form 9} {E : Form 10} {P : M → Prop} {r : M → M → Prop}

/-- The edge part of the padded display. With U the ambient cut and
E its unpadded edge, the three formula equalities in input are
reflexive for that display. The lower and copy formulas are unused. -/
def padded (U : Form 9) (E : Form 10) : Form 10 :=
  .imp (.neg (.and (un 2 U 0) (.and (un 2 U 1) E)))
    (.and (.eq (.var 0) (.var 1)) (.neg (un 2 U 0)))

private theorem paddedAt (shape : a.edge = padded U E) (f : Fits U E ρ P r) (x y : M) :
    edge a ρ x y ↔ (P x ∧ P y ∧ r x y) ∨ (x = y ∧ ¬ P x) := by
  unfold edge
  rw [shape,padded,sat,sat,← Classical.or_iff_not_imp_left,sat_and,sat_and,sat_and]
  simp only [sat,atUn 2]
  change (sat (ext x ρ) U ∧ sat (ext y ρ) U ∧ sat (ext x (ext y ρ)) E) ∨
    (x = y ∧ ¬ sat (ext x ρ) U) ↔ _
  exact or_congr (and_congr (f.guard x) (and_congr (f.guard y) (f.edge x y)))
    (and_congr Iff.rfl (not_congr (f.guard x)))

theorem component (shape : a.edge = padded U E) (f : Fits U E ρ P r) :
    Component (rel P r) (edge a ρ) (fun x => x.val) := by
  have e := paddedAt shape f
  refine ⟨⟨fun _ _ h => Subtype.ext h,?_,?_⟩,?_,?_⟩
  · intro x y
    exact ⟨fun h => (e x.val y.val).mpr (.inl ⟨x.property,y.property,h⟩),
      fun h => ((e _ _).mp h).elim (fun j => j.2.2) (fun j => (j.2 x.property).elim)⟩
  · intro y z h
    rcases (e z y.val).mp h with j | ⟨eq,no⟩
    · exact ⟨⟨z,j.1⟩,rfl⟩
    · exact (no (eq.symm ▸ y.property)).elim
  · intro x z h
    rcases (e x.val z).mp h with j | j
    · exact ⟨⟨z,j.2.1⟩,rfl⟩
    · exact (j.2 x.property).elim
  · intro z hz
    by_cases h : P z
    · exact ⟨⟨z,h⟩,rfl⟩
    · exfalso
      have loop := (e z z).mpr (.inr ⟨rfl,h⟩)
      apply hz
      refine ⟨z,loop,?_⟩
      intro x hx
      rcases (e x z).mp hx with k | ⟨eq,_⟩
      · exact (h k.2.1).elim
      · subst x
        exact ⟨z,loop,loop⟩

/-- The quotient is taken on the chosen component, even though the
raw membership witness in the PA formula is an ambient name. -/
def reading {α : Type} {s : α → α → Prop} {i : α → M}
    (C : Component s (edge a ρ) i) (L : G.Level s)
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) : Reading a ρ L.mem where
  link d X := ∃ x, i x = d ∧ ∃ h, L.cls x h = X
  typed d := by
    rw [upper]
    refine (LV.wellAt a.edge ρ d).trans ?_
    constructor
    · intro good
      obtain ⟨x,rfl⟩ := C.covers d good
      have hx := (C.well x).mp good
      exact ⟨L.cls x hx,x,rfl,hx,rfl⟩
    · rintro ⟨_,x,rfl,hx,_⟩
      exact (C.well x).mpr hx
  onto X := by
    obtain ⟨x,hx,h⟩ := L.rep X
    exact ⟨i x,x,rfl,hx,h⟩
  same := by
    rintro d b X Y ⟨x,rfl,hx,rfl⟩ ⟨y,rfl,hy,rfl⟩
    rw [same,LV.simAt]
    exact (C.similar x y).trans L.eq_cls.symm
  mem := by
    rintro d b X Y _ ⟨y,rfl,hy,rfl⟩
    constructor
    · rintro ⟨w,e,x,rfl,hx,h⟩
      exact L.mem_cls.mpr ⟨x,hx,(C.edge x y).mpr e,h⟩
    · intro h
      obtain ⟨x,hx,e,k⟩ := L.mem_cls.mp h
      exact ⟨i x,(C.edge x y).mp e,x,rfl,hx,k⟩

/-- All assumptions on the arithmetic family are made at the eight
base parameters. In particular only the indicated ten tests are read. -/
def Source (U : Form 9) (E : Form 10) (Γ : Context 8) :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N), SatCtx ρ Γ →
    ∃ (P : N → Prop) (r : N → N → Prop),
      Fits U E ρ P r ∧ G.Rows (rel P r) ∧ Requests U E ρ P r

variable {Γ : Context 8} {D : Form 14}

/-- For a family using the concrete test symbol, ordinary subrows
suffice. For a larger test family use TagTest.requestsOfRows. -/
theorem ofRows (rows :
    ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N), SatCtx ρ Γ →
      ∃ (P : N → Prop) (r : N → N → Prop), Fits U E ρ P r ∧
        G.Rows (rel P r) ∧ TagTest.Rows P r (TagTest.test U E ρ)) :
    Source U E Γ := by
  intro N _ _ σ ctx
  obtain ⟨P,r,f,g,sub⟩ := rows N σ ctx
  exact ⟨P,r,f,g,TagTest.requests sub⟩

theorem input (shape : a.edge = padded U E)
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) (src : Source U E Γ) :
    InputOfTests a (Typed.context6 a Γ D) := by
  intro N _ _ σ ctx
  have rest : SatCtx σ (Top.raised (a.represented :: Γ) 6) :=
    fun _ h => ctx _ (.tail _ h)
  have base : SatCtx (env 6 σ) Γ := fun _ h => Typed.raisedSat 6 σ rest _ (.tail _ h)
  obtain ⟨P,r,f,rows,req⟩ := src N (env 6 σ) base
  have ten := TagTest.ten f req
  let L := Quotient.levelOfTests (tests := sixMatrices) rows ten
  exact ⟨L.World,L.mem,⟨reading (component shape f) L upper same⟩,supportOfTen L ten⟩

theorem components (shape : a.edge = padded U E)
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) (src : Source U E Γ)
    (fields : Premises a (Typed.context6 a Γ D)) :
    Components a (Typed.context6 a Γ D) :=
  componentsOfTests (input shape upper same src) fields

#print axioms component
#print axioms reading
#print axioms ofRows
#print axioms input
#print axioms components
end LTF.TOP2.Interface.Tag
