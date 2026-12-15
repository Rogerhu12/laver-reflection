import LTF.TOP2.InterfacePA
import LTF.TOP2.InterfaceTyped

/-!
# Pulling seven raw separation tests through the supplied reading

The upper and similarity formulas are the literal well-foundedness and
bisimulation tests. R05 ensures that the raw child in a membership
witness has an upper name. Thus the change of representative in the raw
matrix agrees with the one in Top.member.

A raw slice consists entirely of well-founded names. Its parent has
an upper name by the definition of well-foundedness, so the same reading
transfers the slice to the interpreted universe. The PA consumer keeps
the six witnesses and the representation of the original context.
-/
namespace LTF.TOP2.Interface.Pullback
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (edge env atUn atRel pop)
open LTF.TOP3 (Reading)
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (span)
open Typed (context6)

variable {M α : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
variable {r : α → α → Prop} (R : Reading a ρ r)

private theorem well (upper : a.upper = Endpoint.Raw.well a.edge) (x : M) :
    G.W (edge a ρ) x ↔ ∃ X, R.link x X := by
  refine Iff.trans ?_ (R.typed x)
  rw [upper]
  exact (LV.wellAt a.edge ρ x).symm

private theorem similar (same : a.sim = Endpoint.Raw.sim a.edge)
    {x y : M} {X Y : α} (hx : R.link x X) (hy : R.link y Y) :
    G.Sim (edge a ρ) x y ↔ X = Y := by
  refine Iff.trans ?_ (R.same hx hy)
  rw [same]
  exact (LV.simAt a.edge ρ x y).symm

/-- The witness may differ from x. R05 places it in the domain of
the similarity equation of the given reading. -/
theorem member (same : a.sim = Endpoint.Raw.sim a.edge)
    (closed : sat ρ (Rows.closed a))
    {x y : M} {X Y : α} (hx : R.link x X) (hy : R.link y Y) :
    G.RepresentsMem (edge a ρ) x y ↔ r X Y := by
  simp only [Rows.closed,sat,atUn 1,atUn 2,atRel 2,pop 0,pop 1] at closed
  refine Iff.trans ?_ (R.mem hx hy)
  constructor
  · rintro ⟨w,e,sim⟩
    have typed := closed y ((R.typed y).mpr ⟨Y,hy⟩) w e
    obtain ⟨Z,hz⟩ := (R.typed w).mp typed
    have eq := (similar R same hz hx).mp sim
    exact ⟨w,e,eq ▸ hz⟩
  · rintro ⟨w,e,hw⟩
    exact ⟨w,e,(similar R same hw hx).mpr rfl⟩

variable {σ : Nat → M} {θ : Nat → α}

private theorem rebind (names : ∀ i, R.link (σ i) (θ i)) (k : Nat)
    {x : M} {X : α} (hx : R.link x X) :
    ∀ i, R.link (setAt σ k x i) (setAt θ k X i) := by
  intro i
  by_cases e : i = k
  · simpa only [setAt,ite_eq_left e] using hx
  · simpa only [setAt,ite_eq_right e] using names i

theorem evaluate (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) (closed : sat ρ (Rows.closed a))
    (p : B.Fm) (names : ∀ i, R.link (σ i) (θ i)) :
    Quotient.raw (edge a ρ) σ p ↔ Holds r θ p := by
  induction p generalizing σ θ with
  | eq x y => exact similar R same (names x) (names y)
  | mem x y => exact member R same closed (names x) (names y)
  | neg p ih => exact not_congr (ih names)
  | imp p q ih jh => exact imp_congr (ih names) (jh names)
  | all k p ih =>
    constructor
    · intro h X
      obtain ⟨x,hx⟩ := R.onto X
      exact (ih (rebind R names k hx)).mp (h x ((well R upper x).mpr ⟨X,hx⟩))
    · intro h x hx
      obtain ⟨X,hX⟩ := (well R upper x).mp hx
      exact (ih (rebind R names k hX)).mpr (h X)

theorem matrixAt (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) (closed : sat ρ (Rows.closed a))
    (p : B.Fm) (names : ∀ i, R.link (σ i) (θ i)) :
    Holds (edge a ρ) σ (Quotient.matrix p).body ↔ Holds r θ p := by
  rw [Quotient.matrix,B.ArithGraph.holds_conj,Quotient.Code.holds_good,
    Quotient.Code.holds_formula]
  refine Iff.trans (and_iff_right ((well R upper (σ 0)).mpr ⟨θ 0,names 0⟩)) ?_
  let f := fun i => (Quotient.Compile.slot (span p) i).val
  have h (i : Nat) : R.link (σ (f i)) (θ (f i)) := names (f i)
  refine (evaluate R (σ := fun i => σ (f i)) (θ := fun i => θ (f i)) upper same closed p h).trans
    (B.Fm.holds_congr p ?_)
  intro i hi
  have small : i < span p := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [B.ZFHelpers.above ge] at hi
    contradiction
  exact congrArg θ (Quotient.Compile.atSlot (Nat.le_of_lt small))

include R in
/-- A single raw separation sequent transfers at an arbitrary
assignment. The raw set selected by separation is itself upper. -/
theorem separationAt (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) (closed : sat ρ (Rows.closed a))
    (p q : B.Fm) (shape : q = (Quotient.matrix p).body)
    (valid : B.Valid (edge a ρ) (B.ZAx.sep q).form) :
    B.Valid r (B.ZAx.sep p).form := by
  apply Quotient.rawValidOfSlices p
  intro θ bound
  let σ : Nat → M := fun i => Classical.choose (R.onto (θ i))
  have names (i : Nat) : R.link (σ i) (θ i) := Classical.choose_spec (R.onto (θ i))
  obtain ⟨b,hb⟩ := R.onto bound
  obtain ⟨d,row⟩ := separate (p := q) valid σ b
  have good : G.W (edge a ρ) d := by
    apply G.W.up
    intro x hx
    have hit := ((row x).mp hx).2
    rw [shape,Quotient.matrix,B.ArithGraph.holds_conj,Quotient.Code.holds_good] at hit
    exact hit.1
  obtain ⟨D,hd⟩ := (well R upper d).mp good
  refine ⟨D,fun X => ?_⟩
  obtain ⟨u,hu⟩ := R.onto X
  have read (x : M) (hx : R.link x X) :
      Holds (edge a ρ) (setAt σ 0 x) q ↔ Holds r (setAt θ 0 X) p := by
    rw [shape]
    exact matrixAt R upper same closed p (rebind R names 0 hx)
  constructor
  · intro h
    obtain ⟨x,e,hx⟩ := (R.mem hu hd).mpr h
    obtain ⟨xb,v⟩ := (row x).mp e
    exact ⟨(R.mem hu hb).mp ⟨x,xb,hx⟩,(read x hx).mp v⟩
  · rintro ⟨h,v⟩
    obtain ⟨x,e,hx⟩ := (R.mem hu hb).mpr h
    exact (R.mem hu hd).mp ⟨x,(row x).mpr ⟨e,(read x hx).mpr v⟩,hx⟩

def matrices : List B.Fm := tableMatrices.map (fun p => (Quotient.matrix p).body)

theorem matrices_length : matrices.length = 7 := by
  rw [matrices,List.length_map,tableMatrices_length]

include R in
theorem support (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) (closed : sat ρ (Rows.closed a))
    (valid : ∀ q ∈ matrices, B.Valid (edge a ρ) (B.ZAx.sep q).form) :
    TableSeparation r := by
  intro p hp
  obtain ⟨q,hq⟩ := (show ∃ q : B.Fm, q = (Quotient.matrix p).body from ⟨_,rfl⟩)
  have listed : q ∈ matrices := by
    unfold matrices
    exact List.mem_map.mpr ⟨p,hp,hq.symm⟩
  exact separationAt R upper same closed p q hq (valid q listed)

variable {Γ : Context 8} {Δ : Context 14} {P : Form 14}

/-- These seven PA tests use label equality and the original raw edge.
All set-language binders become guarded through the translated matrices. -/
def Seven (a : I.Levels) (Δ : Context 14) :=
  ∀ q ∈ matrices, Proof Δ (RawPA.test a (B.ZAx.sep q).form)

private theorem testsAt [IsPA M] (τ : Fin 14 → M) (ctx : SatCtx τ Δ)
    (z : B.Fm → B.ZAx) (ps : List B.Fm)
    (proof : ∀ q ∈ ps, Proof Δ (RawPA.test a (z q).form)) :
    ∀ q ∈ ps, B.Valid (edge a (env 6 τ)) (z q).form :=
  fun q hq => (RawPA.holds_axiom τ (z q)).mp (soundCtx (proof q hq) τ ctx)

/-- R05 and the typed laws hold at the original eight slots. The
separation derivations refer to the same six additional names. -/
theorem input (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) (laws : Typed.Proofs a Γ)
    (closed : Proof Γ (Rows.closed a)) (tests : Seven a (context6 a Γ P)) :
    InputOfTests a (context6 a Γ P) := by
  intro N _ _ τ ctx
  have rest : SatCtx τ (Top.raised (a.represented :: Γ) 6) :=
    fun _ h => ctx _ (.tail _ h)
  have base : SatCtx (env 6 τ) Γ := fun _ h => Typed.raisedSat 6 τ rest _ (.tail _ h)
  have C := laws.laws base
  exact ⟨C.World,C.mem,⟨C.reading⟩,support C.reading upper same (soundCtx closed _ base)
    (testsAt τ ctx B.ZAx.sep matrices tests)⟩

theorem components (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) (laws : Typed.Proofs a Γ)
    (closed : Proof Γ (Rows.closed a)) (tests : Seven a (context6 a Γ P))
    (fields : Premises a (context6 a Γ P)) : Components a (context6 a Γ P) :=
  componentsOfTests (input upper same laws closed tests) fields

#print axioms evaluate
#print axioms separationAt
#print axioms matrices_length
#print axioms support
#print axioms input
#print axioms components
end LTF.TOP2.Interface.Pullback
