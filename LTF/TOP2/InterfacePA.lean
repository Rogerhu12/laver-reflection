import LTF.TOP2.InterfaceQuotient

/-!
# Raw row obligations as PA sequents in the original context

The auxiliary raw interpretation reads equality as equality of labels
and quantifies over every label. Only the hypotheses on the edge use
that interpretation. The witness conclusion uses the supplied upper
domain and its quotient similarity throughout.
-/
namespace LTF.TOP2.Interface.RawPA
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env edge)
open LTF.TOP3 (Reading)
open LTF.TOP3.Reading (index)
open LTF.B.ArithGraph
open LTF.B.Fm (Holds)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α}

def two : Scoped 0 := univ (univ (existsF (doubleton 2 0 1)))

def join : Scoped 0 :=
  univ (univ (existsF (univ
    (equivF (mem 3 2) (disj (mem 3 0) (mem 3 1))))))

def cover : Scoped 0 :=
  univ (existsF (conj (mem 0 1) (B.EmbeddingFormula.transitive 1)))

def box : Scoped 0 :=
  univ (existsF (univ (univ (arr (mem 2 0) (arr (mem 3 0)
    (existsF (conj (mem 4 1) (orderedPair 4 2 3))))))))

def rows : Scoped 0 := conj two (conj join (conj cover box))

theorem holds_two :
    Holds r θ two.body ↔ ∀ x y, ∃ p, G.Double r x y p := by
  simp only [two,holds_univ,holds_ex,holds_doubleton]
  <;> rfl

theorem holds_join :
    Holds r θ join.body ↔ ∀ x y, G.Row r (fun z => r z x ∨ r z y) := by
  simp only [join,holds_univ,holds_ex,holds_equiv,holds_mem,holds_disj,G.Row]
  <;> rfl

theorem holds_cover :
    Holds r θ cover.body ↔ ∀ x, ∃ t, r x t ∧ G.Closed r t := by
  simp only [cover,holds_univ,holds_ex,holds_conj,holds_mem,holds_transitive]
  <;> rfl

theorem holds_box :
    Holds r θ box.body ↔ ∀ t, ∃ b, ∀ x y, r x t → r y t → ∃ p, r p b ∧ G.OP r x y p := by
  simp only [box,holds_univ,holds_ex,holds_arr,holds_conj,holds_mem,holds_pair]
  <;> rfl

theorem holds_rows : Holds r θ rows.body ↔ G.Rows r := by
  simp only [rows,holds_conj,holds_two,holds_join,holds_cover,holds_box]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun H => ⟨H.two,H.join,H.cover,H.box⟩⟩

variable {M : Type} [Ops M] {a : I.Levels} {Δ : Context 14}

/-- Only the edge is read. The equality and type guards expand to
literal equality and reflexivity of the raw arithmetic names. -/
def raw (a : I.Levels) : I.Levels :=
  { a with upper := .eq (.var 0) (.var 0), sim := .eq (.var 0) (.var 1) }

def reading (a : I.Levels) (ρ : Fin 8 → M) : Reading (raw a) ρ (edge a ρ) where
  link := Eq
  typed d := ⟨fun _ => ⟨d,rfl⟩,fun _ => rfl⟩
  onto x := ⟨x,rfl⟩
  same := by
    rintro d b x y rfl rfl
    exact Iff.rfl
  mem := by
    rintro d b x y rfl rfl
    constructor
    · rintro ⟨w,h,rfl⟩
      exact h
    · exact fun h => ⟨_,h,rfl⟩

/-- Use the six original slots in introduction order. The raw row
and separation tests below bind every free variable. -/
def test (a : I.Levels) (p : B.Fm) : Form 14 :=
  Top.interpret (raw a) 6 (index 6) p

theorem holds_test (σ : Fin 14 → M) (p : B.Fm) :
    sat σ (test a p) ↔ Holds (edge a (env 6 σ)) (fun i => σ (index 6 i)) p :=
  (reading a (env 6 σ)).interpret p σ (index 6) _ rfl (fun _ => rfl)

theorem holds_axiom (σ : Fin 14 → M) (z : B.ZAx) :
    sat σ (test a z.form) ↔ B.Valid (edge a (env 6 σ)) z.form := by
  rw [holds_test]
  constructor
  · intro h η
    apply (B.Fm.holds_congr z.form (s := fun i => σ (index 6 i)) (t := η) ?_).mp h
    intro i hi
    rw [B.ZAx.closed] at hi
    contradiction
  · exact fun h => h _

/-- Every premise is a sequent at Δ. Separation is one sequent per
fixed external matrix. No power of either limit is needed. -/
structure Proofs (a : I.Levels) (Δ : Context 14) : Prop where
  operations : Proof Δ (test a rows.body)
  separation : ∀ p, Proof Δ (test a (B.ZAx.sep p).form)

/-- Apply PA soundness before expanding any of the raw test syntax. -/
private theorem operationsAt [IsPA M] (σ : Fin 14 → M) (ctx : SatCtx σ Δ)
    (p : B.Fm) (proof : Proof Δ (test a p))
    (read : ∀ η, Holds (edge a (env 6 σ)) η p ↔ G.Rows (edge a (env 6 σ))) :
    G.Rows (edge a (env 6 σ)) :=
  (read _).mp ((holds_test σ p).mp (soundCtx proof σ ctx))

private theorem schemeAt [IsPA M] (σ : Fin 14 → M) (ctx : SatCtx σ Δ)
    (z : B.Fm → B.ZAx) (proof : ∀ p, Proof Δ (test a (z p).form)) :
    ∀ p, B.Valid (edge a (env 6 σ)) (z p).form :=
  fun p => (holds_axiom σ (z p)).mp (soundCtx (proof p) σ ctx)

/-- The finite version uses the same row sequent with eleven fixed
instances. Their formulas and their free-variable order are independent
of the arithmetic model and the width. -/
structure FixedProofs (a : I.Levels) (Δ : Context 14) : Prop where
  operations : Proof Δ (test a rows.body)
  separation : ∀ p ∈ rawTableMatrices, Proof Δ (test a (B.ZAx.sep p).form)

private theorem testsAt [IsPA M] (σ : Fin 14 → M) (ctx : SatCtx σ Δ)
    (z : B.Fm → B.ZAx) (tests : List B.Fm)
    (proof : ∀ p ∈ tests, Proof Δ (test a (z p).form)) :
    ∀ p ∈ tests, B.Valid (edge a (env 6 σ)) (z p).form :=
  fun p hp => (holds_axiom σ (z p)).mp (soundCtx (proof p hp) σ ctx)

theorem fixedRawInput (h : FixedProofs a Δ) : FixedRawInput a Δ := by
  intro M _ _ σ ctx
  exact ⟨operationsAt σ ctx rows.body h.operations (fun _ => holds_rows),
    testsAt σ ctx B.ZAx.sep rawTableMatrices h.separation⟩

theorem fixedComponents (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (h : FixedProofs a Δ) (P : Premises a Δ) : Components a Δ :=
  componentsOfFixedRaw upper same (fixedRawInput h) P

theorem rawInput (h : Proofs a Δ) : RawInput a Δ := by
  intro M _ _ σ ctx
  exact ⟨operationsAt σ ctx rows.body h.operations (fun _ => holds_rows),
    schemeAt σ ctx B.ZAx.sep h.separation⟩

theorem components (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (h : Proofs a Δ) (P : Premises a Δ) : Components a Δ :=
  componentsOfRaw upper same (rawInput h) P

#print axioms holds_rows
#print axioms holds_axiom
#print axioms fixedComponents
#print axioms components
end LTF.TOP2.Interface.RawPA
