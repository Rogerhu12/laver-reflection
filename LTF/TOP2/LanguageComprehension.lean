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

/-- A single formula, independent of the domain, membership relation
and values of the free parameters. The code is given by the constructors
below, so no choice of syntax is needed at a model or a PA assignment. -/
abbrev Predicate (m : Nat) :=
  (A : Type) → (A → A → Prop) → (Fin m → A) → Prop

structure Describes (m : Nat) (P : Predicate m) where
  code : Scoped m
  eval : ∀ (A : Type) (r : A → A → Prop) (θ : Nat → A),
    Holds r θ code.body ↔ P A r (fun i => θ i)

namespace Describes
variable {P Q : Predicate m}

def both (p : Describes m P) (q : Describes m Q) :
    Describes m (fun A r v => P A r v ∧ Q A r v) :=
  ⟨conj p.code q.code,fun A r θ =>
    (holds_conj p.code q.code).trans (and_congr (p.eval A r θ) (q.eval A r θ))⟩

def either (p : Describes m P) (q : Describes m Q) :
    Describes m (fun A r v => P A r v ∨ Q A r v) :=
  ⟨disj p.code q.code,fun A r θ =>
    (holds_disj p.code q.code).trans (or_congr (p.eval A r θ) (q.eval A r θ))⟩

def imp (p : Describes m P) (q : Describes m Q) :
    Describes m (fun A r v => P A r v → Q A r v) :=
  ⟨arr p.code q.code,fun A r θ =>
    (holds_arr p.code q.code).trans (imp_congr (p.eval A r θ) (q.eval A r θ))⟩

def iff' (p : Describes m P) (q : Describes m Q) :
    Describes m (fun A r v => P A r v ↔ Q A r v) :=
  ⟨equivF p.code q.code,fun A r θ =>
    (holds_equiv p.code q.code).trans (iff_congr (p.eval A r θ) (q.eval A r θ))⟩

def neg (p : Describes m P) : Describes m (fun A r v => ¬ P A r v) :=
  ⟨B.ArithGraph.neg p.code,fun A r θ => not_congr (p.eval A r θ)⟩

def all {R : (A : Type) → (A → A → Prop) → (Fin m → A) → A → Prop}
    (p : Describes (m+1) (fun A r v => R A r (fun i => v (u i)) (v (fresh m)))) :
    Describes m (fun A r v => ∀ x, R A r v x) := by
  refine ⟨univ p.code,fun A r θ => ?_⟩
  rw [holds_univ]
  apply forall_congr'
  intro x
  simp only [p.eval,read_old,read_new]

def ex {R : (A : Type) → (A → A → Prop) → (Fin m → A) → A → Prop}
    (p : Describes (m+1) (fun A r v => R A r (fun i => v (u i)) (v (fresh m)))) :
    Describes m (fun A r v => ∃ x, R A r v x) := by
  refine ⟨existsF p.code,fun A r θ => ?_⟩
  rw [holds_ex]
  apply exists_congr
  intro x
  simp only [p.eval,read_old,read_new]

def eq (x y : Fin m) : Describes m (fun _ _ v => v x = v y) :=
  ⟨B.ArithGraph.eq x y,fun _ _ _ => holds_eq x y⟩

def bottom (a : Fin m) : Describes m (fun _ _ _ => False) :=
  ⟨B.ArithGraph.neg (B.ArithGraph.eq a a),fun _ _ θ => by
    change (¬ θ a = θ a) ↔ False
    exact ⟨fun no => no rfl,False.elim⟩⟩

def mem (x y : Fin m) : Describes m (fun _ r v => r (v x) (v y)) :=
  ⟨B.ArithGraph.mem x y,fun _ _ _ => holds_mem x y⟩

def pair (p x y : Fin m) : Describes m (fun _ r v => Pair r (v p) (v x) (v y)) :=
  ⟨orderedPair p x y,fun _ _ _ => holds_pair p x y⟩

def entry (s x y : Fin m) : Describes m (fun _ r v => Entry r (v s) (v x) (v y)) :=
  ⟨B.ArithGraph.entry s x y,fun _ _ _ => holds_entry s x y⟩

def maps (s n V : Fin m) : Describes m (fun _ r v => Maps r (v s) (v n) (v V)) :=
  ⟨mapsTo s n V,fun _ _ _ => holds_maps s n V⟩

def tagged (k : Nat) (p a : Fin m) :
    Describes m (fun _ r v => Tagged r k (v p) (v a)) :=
  ⟨tag k p a,fun _ _ _ => H6.Atomic.holds_tag k p a⟩

def node (k : Nat) (p a b : Fin m) :
    Describes m (fun _ r v => Node r k (v p) (v a) (v b)) :=
  ⟨binary k p a b,fun _ _ _ => H6.Atomic.holds_node k p a b⟩

def equalValue (s i j : Fin m) :
    Describes m (fun _ r v => ∃ x y, Entry r (v s) (v i) x ∧ Entry r (v s) (v j) y ∧ x = y) :=
  ⟨atomValue B.ArithGraph.eq s i j,fun _ _ _ =>
    H6.Atomic.holds_value B.ArithGraph.eq Eq (fun _ => holds_eq) s i j⟩

def memberValue (s i j : Fin m) :
    Describes m (fun _ r v => ∃ x y, Entry r (v s) (v i) x ∧ Entry r (v s) (v j) y ∧ r x y) :=
  ⟨atomValue B.ArithGraph.mem s i j,fun _ r _ =>
    H6.Atomic.holds_value B.ArithGraph.mem r (fun _ => holds_mem) s i j⟩

def allValue (n V S s i a : Fin m) :
    Describes m (fun _ r v => AllValue r (v n) (v V) (v S) (v s) (v i) (v a)) :=
  ⟨B.EmbeddingFormula.allValue n V S s i a,fun _ _ _ => holds_allValue n V S s i a⟩

/-- Separate the predicate using precisely the formula in the descriptor. -/
theorem slice (h : Describes m P) (valid : B.Valid r (B.ZAx.sep h.code.body).form)
    (θ : Nat → α) : G.Slice r (fun x => P α r (fun i => setAt θ 0 x i)) := by
  intro D
  obtain ⟨S,row⟩ := separate valid θ D
  exact ⟨S,fun x => (row x).trans (and_congr Iff.rfl (h.eval α r (setAt θ 0 x)))⟩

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
