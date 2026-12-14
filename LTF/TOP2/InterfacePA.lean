import LTF.TOP2.InterfaceQuotient
import LTF.TOP2.QuotientPower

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

/-- The template uses all six slots in introduction order. In the
power-set formula the free slot 4 therefore denotes the PA name σ 1. -/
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

theorem holds_targetPower (σ : Fin 14 → M) :
    sat σ (test a (Quotient.powerAt (m := 6) 4).body) ↔
      G.Row (edge a (env 6 σ))
        (fun z => H6.Rank.SubsetOf (edge a (env 6 σ)) z (σ 1)) := by
  rw [holds_test,Quotient.holds_powerAt]
  <;> rfl

/-- Every premise is a sequent at Δ. Separation is one sequent per
fixed external matrix. The target power test mentions only the raw
label of W, before n, the language, or either table is introduced. -/
structure Proofs (a : I.Levels) (Δ : Context 14) : Prop where
  operations : Proof Δ (test a rows.body)
  separation : ∀ p, Proof Δ (test a (B.ZAx.sep p).form)
  subsets : Proof Δ (test a (Quotient.powerAt (m := 6) 4).body)

theorem rawInput (h : Proofs a Δ) : RawInput a Δ := by
  intro M _ _ σ ctx
  have ops := holds_rows.mp ((holds_test σ rows.body).mp (soundCtx h.operations σ ctx))
  have sep (p : B.Fm) : B.Valid (edge a (env 6 σ)) (B.ZAx.sep p).form :=
    (holds_axiom σ (.sep p)).mp (soundCtx (h.separation p) σ ctx)
  have power := (holds_targetPower σ).mp (soundCtx h.subsets σ ctx)
  exact ⟨ops,sep,.inl power⟩

theorem components (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (h : Proofs a Δ) (P : Premises a Δ) : Components a Δ :=
  componentsOfRaw upper same (rawInput h) P

#print axioms holds_rows
#print axioms holds_axiom
#print axioms holds_targetPower
#print axioms components
end LTF.TOP2.Interface.RawPA
