import LTF.TOP3.Unit
import LTF.G.Arena
import LTF.TOP2.InterfaceQuotient

/-!
# The low row is one auxiliary formula

The two offsets name the present and next cuts. The tests on the
raw shift use the same five variable slots at every arithmetic
index. The final low cut controls precisely where the graph acts.
No external induction on the length is used.
-/
namespace LTF.TOP3.Unit
open Laver.Arith LTF.A.Model
open LTF.L1.Rows (env edge)
open LTF.G.TwoLevels (Aux holds)
open LTF.B.ArithGraph (Entry)
open LTF.TOP2.Interface (Premises)
variable {A τ : Type}

/-- Slot zero names a candidate row. The falling test uses slots 2–4. -/
def matrix : Aux 5 :=
  .all 1 (.bi (.mem 1 0) (.both (.low 0 1)
    (.neg (.ex 2 (.both (.mem 1 2)
      (.all 3 (.imp (.mem 3 2) (.ex 4 (.both (.mem 4 2) (.mem 4 3))))))))))

theorem readMatrix (r : A → A → Prop) (cuts : Nat → A → Prop) (ψ : τ → A → Prop)
    (k : Nat) (p : τ) (v : Fin 5 → A) :
    holds r cuts ψ k p v matrix ↔ (∀ w, r w (v 0) ↔ cuts k w ∧ G.W r w) := Iff.rfl

theorem arena (B : G.Arena A τ) (k : Nat) (x : A) :
    (∀ w, B.edge w x ↔ B.cut k w ∧ G.W B.edge w) →
    ∀ w, B.edge w (B.h x) ↔ B.cut (k+1) w ∧ G.W B.edge w := by
  obtain ⟨p,_⟩ := B.truth
  have h := B.shift matrix k p (fun _ => x)
  rw [readMatrix,readMatrix] at h
  exact h.mp

/-- These are two arithmetic cuts. The offset itself is an external
variable of the fixed syntax and the base position of the test is zero. -/
def levels (P Q : A → Prop) : Nat → A → Prop
  | 0 => P
  | _+1 => Q

def test (r : A → A → Prop) (P Q : A → Prop) (x : A) (f : Aux 5) :=
  holds r (levels P Q) (fun _ : _root_.Unit => fun _ => True) 0 () (fun _ => x) f

variable {M α : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
    {r : α → α → Prop} {R : Reading a ρ r} {m : M} {e : α}

structure Low (R : Reading a ρ r) (m : M) (e : α) where
  upper : ∀ x, sat (ext x ρ) a.upper ↔ G.W (edge a ρ) x
  cut : M → M → Prop
  known : Definable₂ cut
  down : ∀ x y, cut (num 0) x → edge a ρ y x → cut (num 0) y
  rise : ∀ i, le i m → ∀ x, cut i x → cut (S i) x
  slice : Slice R (cut (num 0))
  base : ∃ x, cut (S (num 0)) x ∧ Row a ρ (cut (num 0)) x
  push : M → M
  unit : ∀ i, le i m → ∀ x,
    test (edge a ρ) (cut i) (cut (S i)) x matrix →
    test (edge a ρ) (cut (S i)) (cut (S (S i))) (push x) matrix
  next : ∀ i, lt i m → ∀ x,
    test (edge a ρ) (cut i) (cut (S i)) x (.low 1 0) →
    test (edge a ρ) (cut (S i)) (cut (S (S i))) (push x) (.low 1 0)
  graph : ∀ x, cut (S m) x → ∀ X Y, R.link x X → R.link (push x) Y → Entry r e X Y

variable [IsPA M]

theorem Low.below (L : Low R m e) {i : M} (hi : le i m) (x : M)
    (low : L.cut (S i) x) : L.cut (S m) x := by
  let P := fun j => le j m → le i j → L.cut (S j) x
  have d : Definable P := by
    have k := L.known
    unfold P le S
    definable
  have base : P (num 0) := by
    intro _ iz
    rcases iz with g|eq
    · exact (not_lt_zero i g).elim
    · exact eq ▸ low
  have step : ∀ j, P j → P (S j) := by
    intro j ih bound cmp
    rcases cmp with lt'|eq
    · have sm := le_of_lt (lt_of_lt_of_le (lt_succ_self j) bound)
      exact L.rise _ bound _ (ih sm (lt_succ.mp lt'))
    · exact eq ▸ low
  exact induction_on m d base step (le_refl m) hi

def Low.steps (L : Low R m e) : Steps R m e where
  low := L.cut
  known := L.known
  down := L.down
  slice := L.slice
  start := L.base
  next := by
    intro i hi x old row
    have raw : test (edge a ρ) (L.cut i) (L.cut (S i)) x matrix := by
      intro w
      exact (row.2 w).trans (and_congr Iff.rfl (L.upper _))
    have moved : ∀ w, edge a ρ w (L.push x) ↔ L.cut (S i) w ∧ G.W (edge a ρ) w :=
      L.unit i hi x raw
    have v : Row a ρ (L.cut (S i)) (L.push x) :=
      ⟨(L.upper _).mpr (G.W.up (fun w hw => ((moved w).mp hw).2)),
        fun w => (moved w).trans (and_congr Iff.rfl (L.upper w).symm)⟩
    exact ⟨L.push x,v,fun h => L.next i h x old,
      L.graph x (L.below hi x old) _ _ (row.names R) (v.names R)⟩

variable {Γ : Context 14}

/-- The graph acts on the names at the last low cut of this reading.
No global pairing property of the raw edge occurs in this input. -/
def Supply (a : I.Levels) (Γ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Γ →
    ∃ (α : Type) (r : α → α → Prop) (R : Reading a (env 6 σ) r),
      TOP2.Interface.Support r ∧ Extensional r ∧ Critical.Adjoin r ∧ Stage.Minimal r ∧
      ∀ θ : Nat → α, (∀ i, R.link (σ (Reading.index 6 i)) (θ i)) →
        Nonempty (Low R (σ 6) (θ 5))

theorem Supply.input (g : Supply a Γ) : Critical.TraceInput a Γ := by
  intro M _ _ σ ctx
  obtain ⟨α,r,R,support,extn,put,reg,bottom⟩ := g M σ ctx
  refine ⟨α,r,R,?_⟩
  intro θ names
  obtain ⟨L⟩ := bottom θ names
  exact L.steps.traceOf support extn put reg

/-- In the raw quotient construction, all four set-theoretic inputs
of Supply.input are already available. -/
def Realized (a : I.Levels) (Γ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Γ →
    ∃ D : TOP2.Interpretation.Realization a (env 6 σ),
      (∀ p, B.Valid (edge a (env 6 σ)) (B.ZAx.sep p).form) ∧
      ∀ θ : Nat → D.level.World, (∀ i, D.reading.link (σ (Reading.index 6 i)) (θ i)) →
        Nonempty (Low D.reading (σ 6) (θ 5))

theorem Realized.supply (g : Realized a Γ) : Supply a Γ := by
  intro M _ _ σ ctx
  obtain ⟨D,sep,bottom⟩ := g M σ ctx
  exact ⟨D.level.World,D.level.mem,D.reading,TOP2.Interface.supportOfRaw D.level sep,
    (fun {_ _} eq => D.level.extensional eq),
    Critical.adjoin (TOP2.Quotient.rowsOfSeparation D.level (sep _)),
    TOP2.Quotient.foundationOfSeparation D.level (sep _),bottom⟩

theorem shared (g : Supply a Γ) (P : Premises a Γ)
    (t04 : Proof Γ (L1.Top.name a))
    (t12 : Proof Γ (L1.Top.functionGraph a))
    (t18 : Proof (TOP2.Interface.selected a Γ) (L1.Top.agrees a)) :
    Proof Γ (L1.Top.natK a) ∧ L1.Top.TableProof a Γ ∧ L1.Top.RunProof a Γ :=
  Critical.shared g.input P t04 t12 t18

#print axioms arena
#print axioms Low.steps
#print axioms Supply.input
#print axioms shared
end LTF.TOP3.Unit
