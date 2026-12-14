import LTF.TOP3.Chart

/-!
# The named pair of successive ranges

Construct three labels in one extension of an eleven-slot
environment. They name the included range, the shifted range and
the graph selected by the bounded pair test. The other three names
stay at their original slots. No choice of formula width enters
these names.
-/
namespace LTF.TOP3.Chart
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env rel)
open LTF.TOP3.Bounds (world inc jump Acts)
open LTF.TOP3.Reading (index)
open LTF.B.ArithGraph
variable {M α τ : Type} [Ops M] {a : I.Levels} {j : Form 10}
    {σ : Fin 14 → M} {A : G.Arena α τ} {D : A.Language} {n : Nat}

structure At (R : Reading a (env 6 σ) (Bounds.rel A D (n+1)))
    (j : Form 10) (Y : world A D n) (e : world A D (n+1)) : Prop where
  relation : Exact (n := n) (A := A) (D := D) (σ := σ) R j
  range : (A.adjacent D n).RangeSet (jump A D n Y)
  graph : Acts A D n Y e
  source : R.link (σ 2) (inc A D n Y)
  target : R.link (σ 1) (jump A D n Y)
  record : R.link (σ 0) e

def Named (a : I.Levels) (j : Form 10) (σ : Fin 14 → M) :=
  ∃ (α τ : Type) (A : G.Arena α τ) (D : A.Language) (n : Nat)
    (R : Reading a (env 6 σ) (Bounds.rel A D (n+1)))
    (Y : world A D n) (e : world A D (n+1)), At (σ := σ) (A := A) (D := D) (n := n) R j Y e

/-- The range and graph used by all the tests are obtained together. -/
theorem choose (ρ : Fin 11 → M) (A : G.Arena α τ) (D : A.Language) (n : Nat)
    (C : Coding a j (env 3 ρ) A (n+1))
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (sim : a.sim = Endpoint.Raw.sim a.edge)
    (name : A.Named (n+2) (G.Scan (A.rel (n+2)) (Bounds.Selected A (n+2)))) :
    ∃ v w d, Named a (close a j) (ext d (ext w (ext v ρ))) := by
  let R := C.reading D upper sim
  obtain ⟨Y,e,_,high,_,act,_⟩ := Bounds.named A D n name
  obtain ⟨v,hv⟩ := R.onto (inc A D (n+1) Y)
  obtain ⟨w,hw⟩ := R.onto (jump A D (n+1) Y)
  obtain ⟨d,hd⟩ := R.onto e
  let σ := ext d (ext w (ext v ρ))
  refine ⟨v,w,d,α,τ,A,D,n+1,R,Y,e,?_,high,act,hv,hw,hd⟩
  exact Coding.exactMove (σ := σ) C D upper sim

private theorem sameAt {γ : Type} {r : γ → γ → Prop}
    {R : Reading a (env 6 σ) r} {d : M} {x y : γ}
    (hx : R.link d x) (hy : R.link d y) : x = y :=
  (R.same hx hy).mp ((R.same hx hx).mpr rfl)

theorem Named.data (h : Named a j σ) :
    ∃ (γ : Type) (r : γ → γ → Prop) (R : Reading a (env 6 σ) r),
      ∀ θ : Nat → γ, (∀ i, R.link (σ (index 6 i)) (θ i)) →
        Staged.Data r (θ 3) (θ 4) (θ 5) := by
  obtain ⟨α,τ,A,D,n,R,Y,e,B⟩ := h
  refine ⟨_,_,R,?_⟩
  intro θ names
  rw [sameAt (σ := σ) (R := R) (names 3) B.source,
    sameAt (σ := σ) (R := R) (names 4) B.target,
    sameAt (σ := σ) (R := R) (names 5) B.record]
  exact Bounds.data A D n Y e B.range B.graph

theorem Named.tests (h : Named a j σ) (dom : sat σ (Top.domain a)) :
    sat σ (TestPA.domain a j) ∧ sat σ (rel 6 j 2 1) ∧
    sat σ (TestPA.restriction a j) ∧ ∀ p, sat σ (TestPA.check a j p) := by
  obtain ⟨α,τ,A,D,n,R,Y,e,B⟩ := h
  obtain ⟨θ,names⟩ := TOP2.Interface.labels σ R dom
  exact ⟨total B.relation B.range B.target,image B.relation B.source B.target,
    restriction B.relation B.graph names
      (sameAt (σ := σ) (R := R) (names 3) B.source)
      (sameAt (σ := σ) (R := R) (names 5) B.record),
    check B.relation B.range B.target⟩

def Supplied (a : I.Levels) (j : Form 10) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ → Named a j σ

variable {Δ : Context 14}

theorem Supplied.input (S : Supplied a j Δ) : Staged.Input a Δ :=
  fun M _ _ σ ctx => (S M σ ctx).data

theorem Supplied.proofs (S : Supplied a j Δ) (dom : Proof Δ (Top.domain a)) :
    TestPA.Proofs a j Δ := by
  have asked (p : B.Fm) : Proof Δ (TestPA.check a j p) := by
    apply I.consequence
    intro M _ _ σ ctx
    exact ((S M σ ctx).tests (soundCtx dom σ ctx)).2.2.2 p
  refine ⟨?_,?_,?_,asked _,asked _,asked _,asked _,asked _,asked _,asked _⟩
  · apply I.consequence
    intro M _ _ σ ctx
    exact ((S M σ ctx).tests (soundCtx dom σ ctx)).1
  · apply I.consequence
    intro M _ _ σ ctx
    exact ((S M σ ctx).tests (soundCtx dom σ ctx)).2.1
  · apply I.consequence
    intro M _ _ σ ctx
    exact ((S M σ ctx).tests (soundCtx dom σ ctx)).2.2.1

theorem Supplied.transfer (S : Supplied a j Δ) (H : Staged.Premises a Δ) :
    Proof Δ (Top.transfer a) := Staged.transferPA S.input H

#print axioms choose
#print axioms Named.tests
#print axioms Supplied.proofs
#print axioms Supplied.transfer
end LTF.TOP3.Chart
