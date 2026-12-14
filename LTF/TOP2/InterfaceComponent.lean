import LTF.TOP2.InterfacePadding

/-!
# Producing the table sequents from one distinguished component

At each assignment satisfying the original context, the displayed
edge has an initial component containing all well-founded labels.
Only that component needs row operations and pure comprehension.

The closed, mirror, composition and matching clauses are proved at
the eight original parameters. After the six witnesses are introduced,
their first typed label supplies a point in the component. The seven
raw separation sequents therefore hold in exactly the required context.
-/
namespace LTF.TOP2.Interface.Padding
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (edge env)
open LTF.G (W Sim)
variable {a : I.Levels}

/-- The row axioms apply only to the unpadded component.
The arithmetic environment supplies its own carrier and embedding.
No nonemptiness assumption is imposed before the six original
witnesses have been introduced. -/
def Source (a : I.Levels) (Γ : Context 8) :=
  ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin 8 → M), SatCtx ρ Γ →
    ∃ (α : Type) (r : α → α → Prop) (i : α → M),
      Component r (edge a ρ) i ∧ G.Rows r ∧ G.Comprehension r

namespace Source
open LTF.L1.Rows (atUn atRel pop)
variable {M : Type} [Ops M] {Γ : Context 8} {P : Form 14}

private theorem upperAt (upper : a.upper = Endpoint.Raw.well a.edge)
    (ρ : Fin 8 → M) (x : M) :
    sat (ext x ρ) a.upper ↔ W (edge a ρ) x := by
  rw [upper]
  exact LV.wellAt a.edge ρ x

private theorem sameAt (same : a.sim = Endpoint.Raw.sim a.edge)
    (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) a.sim ↔ Sim (edge a ρ) x y := by
  rw [same]
  exact LV.simAt a.edge ρ x y

private theorem matching (same : a.sim = Endpoint.Raw.sim a.edge) :
    Proof Γ (Rows.matchEdge a) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [Rows.matchEdge,sat,sat_ex,sat_and,atUn 1,atUn 2,atRel 2,atRel 3,atRel 4,
    pop 0,pop 1,pop 2,pop 3]
  intro t _ u _ h x e
  obtain ⟨y,ey,g⟩ := ((sameAt same ρ t u).mp h).matching.1 x e
  exact ⟨y,ey,(sameAt same ρ x y).mpr g⟩

variable (src : Source a Γ)
include src

theorem closed (upper : a.upper = Endpoint.Raw.well a.edge) :
    Proof Γ (Rows.closed a) := by
  apply I.consequence
  intro N _ _ ρ ctx
  obtain ⟨A,r,i,C,rows,_⟩ := src N ρ ctx
  simp only [Rows.closed,sat,atUn 1,atUn 2,atRel 2,pop 0,pop 1]
  intro y hy x e
  obtain ⟨b,rfl⟩ := C.covers y ((upperAt upper ρ y).mp hy)
  obtain ⟨d,rfl⟩ := C.down b x e
  have wb := (C.well b).mp ((upperAt upper ρ (i b)).mp hy)
  exact (upperAt upper ρ (i d)).mpr ((C.well d).mpr (wb.down ((C.edge d b).mpr e) rows))

private theorem reflexive (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) : Proof Γ (Typed.reflexive a) := by
  apply I.consequence
  intro N _ _ ρ ctx
  obtain ⟨A,r,i,C,rows,cut⟩ := src N ρ ctx
  let L : G.Level r := ⟨rows,cut.cuts⟩
  simp only [Typed.reflexive,sat,atUn 1,atRel 1,pop 0]
  intro t ht
  obtain ⟨x,rfl⟩ := C.covers t ((upperAt upper ρ t).mp ht)
  exact (sameAt same ρ (i x) (i x)).mpr ((C.similar x x).mpr (L.refl x))

private theorem mirror (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) : Proof Γ (Rows.mirror a) := by
  apply I.consequence
  intro N _ _ ρ ctx
  obtain ⟨A,r,i,C,rows,cut⟩ := src N ρ ctx
  let L : G.Level r := ⟨rows,cut.cuts⟩
  simp only [Rows.mirror,sat,atUn 1,atUn 2,atRel 2,pop 0,pop 1]
  intro t ht u hu h
  obtain ⟨x,rfl⟩ := C.covers t ((upperAt upper ρ t).mp ht)
  obtain ⟨y,rfl⟩ := C.covers u ((upperAt upper ρ u).mp hu)
  have e := (C.similar x y).mp ((sameAt same ρ (i x) (i y)).mp h)
  exact (sameAt same ρ (i y) (i x)).mpr ((C.similar y x).mpr (L.sym e))

private theorem compose (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) : Proof Γ (Rows.compose a) := by
  apply I.consequence
  intro N _ _ ρ ctx
  obtain ⟨A,r,i,C,rows,cut⟩ := src N ρ ctx
  let L : G.Level r := ⟨rows,cut.cuts⟩
  simp only [Rows.compose,sat,atUn 1,atUn 2,atUn 3,atRel 3,pop 0,pop 1,pop 2]
  intro t ht u hu v hv h g
  obtain ⟨x,rfl⟩ := C.covers t ((upperAt upper ρ t).mp ht)
  obtain ⟨y,rfl⟩ := C.covers u ((upperAt upper ρ u).mp hu)
  obtain ⟨z,rfl⟩ := C.covers v ((upperAt upper ρ v).mp hv)
  have e := (C.similar x y).mp ((sameAt same ρ (i x) (i y)).mp h)
  have f := (C.similar y z).mp ((sameAt same ρ (i y) (i z)).mp g)
  exact (sameAt same ρ (i x) (i z)).mpr ((C.similar x z).mpr (L.trans e f))

theorem laws (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) : Typed.Proofs a Γ := by
  have flip := src.mirror upper same
  have chain := src.compose upper same
  exact ⟨src.reflexive upper same,flip,chain,
    Rows.inv a (src.closed upper) flip chain (matching same)⟩

/-- The first of the six named objects supplies a point of the
component, even for a separation whose own bound lies outside. -/
theorem presented (upper : a.upper = Endpoint.Raw.well a.edge)
    (domain : Proof (Typed.context6 a Γ P) (Top.domain a)) :
    Presented a (Typed.context6 a Γ P) := by
  intro N _ _ σ ctx
  have rest : SatCtx σ (Top.raised (a.represented :: Γ) 6) :=
    fun _ h => ctx _ (.tail _ h)
  have base : SatCtx (env 6 σ) Γ := fun _ h => Typed.raisedSat 6 σ rest _ (.tail _ h)
  obtain ⟨A,r,i,C,_,cut⟩ := src N (env 6 σ) base
  have d := soundCtx domain σ ctx
  simp only [Top.domain,sat_and,atUn 6] at d
  obtain ⟨x,_⟩ := C.covers (σ 5) ((upperAt upper (env 6 σ) (σ 5)).mp d.1)
  exact ⟨A,r,i,C,⟨x⟩,cut⟩

theorem input (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (domain : Proof (Typed.context6 a Γ P) (Top.domain a)) :
    InputOfTests a (Typed.context6 a Γ P) :=
  Pullback.input upper same (src.laws upper same) (src.closed upper)
    (seven (src.presented upper domain))

theorem components (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (fields : Premises a (Typed.context6 a Γ P)) :
    Components a (Typed.context6 a Γ P) :=
  componentsOfTests (src.input upper same fields.labels) fields

end Source

#print axioms Source.closed
#print axioms Source.laws
#print axioms Source.presented
#print axioms Source.input
#print axioms Source.components
end LTF.TOP2.Interface.Padding
