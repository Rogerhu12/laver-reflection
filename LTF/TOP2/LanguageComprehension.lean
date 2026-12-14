import LTF.TOP2.LanguageSeparation
import LTF.TOP2.Table

/-!
# Separation for predicates with finitely many named slots

Every descriptor exhibits a scoped formula of the actual object
language. The arity here counts names in a fixed separation matrix.
The internal width n is the value of one of these names, and has no
external size bound. Only slot 0 is rebound when taking a slice.
-/
namespace LTF.TOP2
open LTF.B.Fm (Holds setAt)
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.H6.Atomic (Tagged Node)
open LTF.H6.FiniteGraph (Maps holds_maps)
variable {α : Type} {r : α → α → Prop} {m : Nat}

def Describes (r : α → α → Prop) (m : Nat) (P : (Fin m → α) → Prop) :=
  ∃ f : Scoped m, ∀ θ : Nat → α, Holds r θ f.body ↔ P (fun i => θ i)

namespace Describes
variable {P Q : (Fin m → α) → Prop}

theorem both (p : Describes r m P) (q : Describes r m Q) :
    Describes r m (fun v => P v ∧ Q v) := by
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := q
  exact ⟨conj f g,fun θ => (holds_conj f g).trans (and_congr (hf θ) (hg θ))⟩

theorem either (p : Describes r m P) (q : Describes r m Q) :
    Describes r m (fun v => P v ∨ Q v) := by
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := q
  exact ⟨disj f g,fun θ => (holds_disj f g).trans (or_congr (hf θ) (hg θ))⟩

theorem imp (p : Describes r m P) (q : Describes r m Q) :
    Describes r m (fun v => P v → Q v) := by
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := q
  exact ⟨arr f g,fun θ => (holds_arr f g).trans (imp_congr (hf θ) (hg θ))⟩

theorem iff' (p : Describes r m P) (q : Describes r m Q) :
    Describes r m (fun v => P v ↔ Q v) := by
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := q
  exact ⟨equivF f g,fun θ => (holds_equiv f g).trans (iff_congr (hf θ) (hg θ))⟩

theorem neg (p : Describes r m P) : Describes r m (fun v => ¬ P v) := by
  obtain ⟨f,hf⟩ := p
  exact ⟨B.ArithGraph.neg f,fun θ => not_congr (hf θ)⟩

theorem all {R : (Fin m → α) → α → Prop}
    (p : Describes r (m+1) (fun v => R (fun i => v (u i)) (v (fresh m)))) :
    Describes r m (fun v => ∀ x, R v x) := by
  obtain ⟨f,hf⟩ := p
  refine ⟨univ f,fun θ => ?_⟩
  rw [holds_univ]
  apply forall_congr'
  intro x
  simp only [hf,read_old,read_new]

theorem ex {R : (Fin m → α) → α → Prop}
    (p : Describes r (m+1) (fun v => R (fun i => v (u i)) (v (fresh m)))) :
    Describes r m (fun v => ∃ x, R v x) := by
  obtain ⟨f,hf⟩ := p
  refine ⟨existsF f,fun θ => ?_⟩
  rw [holds_ex]
  apply exists_congr
  intro x
  simp only [hf,read_old,read_new]

theorem eq (x y : Fin m) : Describes r m (fun v => v x = v y) :=
  ⟨B.ArithGraph.eq x y,fun _ => holds_eq x y⟩

theorem mem (x y : Fin m) : Describes r m (fun v => r (v x) (v y)) :=
  ⟨B.ArithGraph.mem x y,fun _ => holds_mem x y⟩

theorem pair (p x y : Fin m) : Describes r m (fun v => Pair r (v p) (v x) (v y)) :=
  ⟨orderedPair p x y,fun _ => holds_pair p x y⟩

theorem entry (s x y : Fin m) : Describes r m (fun v => Entry r (v s) (v x) (v y)) :=
  ⟨B.ArithGraph.entry s x y,fun _ => holds_entry s x y⟩

theorem maps (s n V : Fin m) : Describes r m (fun v => Maps r (v s) (v n) (v V)) :=
  ⟨mapsTo s n V,fun _ => holds_maps s n V⟩

theorem tagged (k : Nat) (p a : Fin m) :
    Describes r m (fun v => Tagged r k (v p) (v a)) :=
  ⟨tag k p a,fun _ => H6.Atomic.holds_tag k p a⟩

theorem node (k : Nat) (p a b : Fin m) :
    Describes r m (fun v => Node r k (v p) (v a) (v b)) :=
  ⟨binary k p a b,fun _ => H6.Atomic.holds_node k p a b⟩

theorem equalValue (s i j : Fin m) :
    Describes r m (fun v => ∃ x y, Entry r (v s) (v i) x ∧ Entry r (v s) (v j) y ∧ x = y) :=
  ⟨atomValue B.ArithGraph.eq s i j,fun _ =>
    H6.Atomic.holds_value B.ArithGraph.eq Eq (fun _ => holds_eq) s i j⟩

theorem memberValue (s i j : Fin m) :
    Describes r m (fun v => ∃ x y, Entry r (v s) (v i) x ∧ Entry r (v s) (v j) y ∧ r x y) :=
  ⟨atomValue B.ArithGraph.mem s i j,fun _ =>
    H6.Atomic.holds_value B.ArithGraph.mem r (fun _ => holds_mem) s i j⟩

theorem allValue (n V S s i a : Fin m) :
    Describes r m (fun v => AllValue r (v n) (v V) (v S) (v s) (v i) (v a)) :=
  ⟨B.EmbeddingFormula.allValue n V S s i a,fun _ => holds_allValue n V S s i a⟩

/-- Separate the predicate at a chosen parameter assignment. -/
theorem slice (h : Describes r m P) (valid : ∀ p, B.Valid r (B.ZAx.sep p).form)
    (θ : Nat → α) : G.Slice r (fun x => P (fun i => setAt θ 0 x i)) := by
  obtain ⟨f,hf⟩ := h
  intro D
  obtain ⟨S,row⟩ := separate (valid f.body) θ D
  exact ⟨S,fun x => (row x).trans (and_congr Iff.rfl (hf (setAt θ 0 x)))⟩

end Describes

/-- Assignment collection itself needs just the one mapsTo instance. -/
theorem mapsSliceOfSeparation (valid : B.Valid r (B.ZAx.sep (mapsTo (m := 3) 0 1 2).body).form)
    (n V : α) : G.Slice r (fun s => Maps r s n V) := by
  let θ := fun i : Nat => if i = 1 then n else V
  intro D
  obtain ⟨A,h⟩ := separate valid θ D
  refine ⟨A,fun s => ?_⟩
  exact (h s).trans (and_congr Iff.rfl
    (holds_maps (r := r) (s := setAt θ 0 s) (m := 3) 0 1 2))

#print axioms Describes.slice
#print axioms mapsSliceOfSeparation
end LTF.TOP2
