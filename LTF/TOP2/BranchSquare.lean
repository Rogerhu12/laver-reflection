import LTF.TOP2.BranchLoaded

/-!
# Reading a nonliteral equality in the signed table

Use both coordinates of a single admitted assignment. On its
loaded values equality can be any equivalence relation, and
membership must respect equivalence. The two signs here are the
ones in the same table that interprets the other commands.
-/
namespace LTF.TOP2.Branch.Cells
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.LA2.Checker (equal)
open Slots (Layout)
open Raw (name Cmd positive negative request)
variable {M W : Type} [Ops M] [IsPA M] {k u : M} {x y : W}
    {ps : List Fm} {pos neg : M → W → Prop} {ρ : Fin 8 → M}

theorem square (R : Layout M W) (room : R.width = Demand.depth ps ρ k)
    (eqIn : Fm.eq 0 1 ∈ ps) (memIn : Fm.mem 0 1 ∈ ps)
    (s : Price.Signed (positive ps pos) (negative ps neg) (request ps neg) x y k u)
    (E A : M → M → Prop)
    (self : ∀ a, R.allowed (R.col y (num 0)) a → E a a)
    (rev : ∀ {a b}, E a b → E b a)
    (chain : ∀ {a b c}, E a b → E b c → E a c)
    (congr : ∀ {a b c d}, E a c → E b d → A a b → A c d)
    (apart : ∀ {a b}, A a b → ¬ A b a)
    (eqAt : ∀ {i j a b}, lt (equal i j) R.width → R.read (R.arg y) i a →
      R.read (R.arg y) j b → (pos (equal i j) y ↔ E a b))
    (memAt : ∀ {i j a b}, lt (LTF.H.pack 1 [i,j]) R.width → R.read (R.arg y) i a →
      R.read (R.arg y) j b → (pos (LTF.H.pack 1 [i,j]) y ↔ A a b)) :
    Equalities k (bit u) ∧ AcyclicPair k (bit u) := by
  obtain ⟨f,read⟩ := assignment R room y
  have refl (i : M) (h : lt i k) : E (f i) (f i) :=
    self _ (R.legal (R.here y) (read i h))
  have useAt {a c : M} (test : Cmd ps a c) (h : lt a k) :
      lt c R.width ∧ (bit u a ↔ pos c y) := by
    constructor
    · rw [room]
      exact test.low (ext k ρ) (.var 0) h
    have yes := (s.last a h).1
    rw [Raw.positiveAt pos test] at yes
    exact yes
  have eq (i j : M) (h : lt (atom 0 i j) k) :
      bit u (atom 0 i j) ↔ E (f i) (f j) := by
    obtain ⟨l,r⟩ := low h
    obtain ⟨b,yes⟩ := useAt (equalityCmd eqIn i j) h
    exact yes.trans (eqAt b (read i l) (read j r))
  have edge (i j : M) (h : lt (atom 1 i j) k) :
      bit u (atom 1 i j) ↔ A (f i) (f j) := by
    obtain ⟨l,r⟩ := low h
    obtain ⟨b,yes⟩ := useAt (memberCmd memIn i j) h
    exact yes.trans (memAt b (read i l) (read j r))
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun i h => (eq i i h).mpr (refl i (low h).1)
  · exact fun i j h g p => (eq j i g).mpr (rev ((eq i j h).mp p))
  · exact fun i j l h g a p q =>
      (eq i l a).mpr (chain ((eq i j h).mp p) ((eq j l g).mp q))
  · exact fun i j l h g a p q =>
      (edge j l a).mpr (congr ((eq i j h).mp p) (refl l (low g).2) ((edge i l g).mp q))
  · exact fun i j l h g a p q =>
      (edge l j a).mpr (congr (refl l (low g).1) ((eq i j h).mp p) ((edge l i g).mp q))
  · exact fun i j h g p q => apart ((edge i j h).mp p) ((edge j i g).mp q)

#print axioms square
end LTF.TOP2.Branch.Cells