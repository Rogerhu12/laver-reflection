import LTF.B.Translate

/-!
# The unary set formula for finite critical sequences

The object language has only membership and equality. All graph entries
and all tagged trees in the set universe use Kuratowski pairs. The trees
are internal codes for evaluating formulas in a *set* structure, separate
from the numerical codes of proof lines.

For every internal natural n, syntax uses names i < n, including for
bound variables. An assignment has domain n. Thus quantification over n
covers each finite formula with an assignment covering its full set of
variable names. The satisfaction relation obeys the five Tarski clauses.
-/
namespace LTF.B

namespace EmbeddingFormula
open ArithGraph
variable {m : Nat}

local infixr:42 " ⋏ " => conj
local infixr:38 " ⟹ " => arr

private def every (p : Fin (m+1) → Scoped (m+1)) : Scoped m :=
  univ (p (fresh m))
private def choose (p : Fin (m+1) → Scoped (m+1)) : Scoped m :=
  existsF (p (fresh m))
private def every₂ (p : Fin (m+2) → Fin (m+2) → Scoped (m+2)) : Scoped m :=
  every fun i => every fun j => p (u i) j
private def choose₂ (p : Fin (m+2) → Fin (m+2) → Scoped (m+2)) : Scoped m :=
  choose fun i => choose fun j => p (u i) j
private def every₃ (p : Fin (m+3) → Fin (m+3) → Fin (m+3) → Scoped (m+3)) :
    Scoped m := every fun i => every₂ fun j k => p (u₂ i) j k
private def choose₃ (p : Fin (m+3) → Fin (m+3) → Fin (m+3) → Scoped (m+3)) :
    Scoped m := choose fun i => choose₂ fun j k => p (u₂ i) j k

def subset (a b : Fin m) : Scoped m :=
  every fun z => mem z (u a) ⟹ mem z (u b)

def transitive (a : Fin m) : Scoped m :=
  every fun z => mem z (u a) ⟹ subset z (u a)

/-- A transitive set of transitive sets linearly ordered by membership.
Foundation gives well-foundedness in ZF. -/
def ordinal (a : Fin m) : Scoped m :=
  transitive a ⋏
  (every fun z => mem z (u a) ⟹ transitive z) ⋏
  (every₂ fun x y => mem x (u₂ a) ⋏ mem y (u₂ a) ⟹ disj (atMost x y) (mem y x))

def limit (a : Fin m) : Scoped m :=
  ordinal a ⋏ neg (numeral 0 a) ⋏
  (every fun i => mem i (u a) ⟹ (choose fun j => mem j (u₂ a) ⋏ mem (u i) j))

def aboveOmega (a : Fin m) : Scoped m :=
  choose fun w => mem w (u a) ⋏ (every fun i => equivF (mem i (u w)) (natural i))

/-- f is a set of ordered pairs with domain exactly D. No range bound. -/
def functionOn (f D : Fin m) : Scoped m :=
  (every fun w => mem w (u f) ⟹
    (choose₂ fun i a => mem i (u₃ D) ⋏ orderedPair (u₂ w) i a)) ⋏
  (every fun i => mem i (u D) ⟹
    (choose fun a => entry (u₂ f) (u i) a ⋏
      (every fun b => entry (u₃ f) (u₂ i) b ⟹ eq (u a) b)))

def mapsTo (f D R : Fin m) : Scoped m :=
  functionOn f D ⋏ (every₂ fun i a => entry (u₂ f) i a ⟹ mem a (u₂ R))

/-- H(i) is the union of the powersets of H(j) over j ∈ i.
At i = 0 the union is empty. At successor indices this yields the
powerset of the preceding level and at limits it gives the union. -/
def rankRule (H i A : Fin m) : Scoped m :=
  every fun x => equivF (mem x (u A))
    (choose₂ fun j B => mem j (u₃ i) ⋏ entry (u₃ H) j B ⋏ subset (u₂ x) B)

/-- The domain of the hierarchy includes the endpoint a. -/
def rankStage (a V : Fin m) : Scoped m :=
  choose₂ fun D H =>
    successor (u₂ a) D ⋏ functionOn H D ⋏ entry H (u₂ a) (u₂ V) ⋏
    (every₂ fun i A => entry (u₂ H) i A ⟹ rankRule (u₂ H) i A)

/-- Syntax constructors. Tags 0,1,2,3,4 are equality, membership,
negation, implication, and universal quantification. -/
def tag (k : Nat) (p arg : Fin m) : Scoped m :=
  choose fun t => numeral k t ⋏ orderedPair (u p) t (u arg)

def binary (k : Nat) (p a b : Fin m) : Scoped m :=
  choose fun d => orderedPair d (u a) (u b) ⋏ tag k (u p) d

def generated (n F : Fin m) : Scoped m :=
  (every₃ fun i j p =>
    mem i (u₃ n) ⋏ mem j (u₃ n) ⋏ disj (binary 0 p i j) (binary 1 p i j)
      ⟹ mem p (u₃ F)) ⋏
  (every₂ fun a p => mem a (u₂ F) ⋏ tag 2 p a ⟹ mem p (u₂ F)) ⋏
  (every₃ fun a b p => mem a (u₃ F) ⋏ mem b (u₃ F) ⋏ binary 3 p a b ⟹ mem p (u₃ F)) ⋏
  (every₃ fun i a p => mem i (u₃ n) ⋏ mem a (u₃ F) ⋏ binary 4 p i a ⟹ mem p (u₃ F))

/-- The least set closed under the constructors for names below n. -/
def language (n F : Fin m) : Scoped m :=
  generated n F ⋏ (every fun G => generated (u n) G ⟹ subset (u F) G)

/-- Evaluate an atom using the assignment graph. -/
def atomValue (R : Binary) (s i j : Fin m) : Scoped m :=
  choose₂ fun x y => entry (u₂ s) (u₂ i) x ⋏ entry (u₂ s) (u₂ j) y ⋏ R x y

def atomRule (k : Nat) (R : Binary) (n S s : Fin m) : Scoped m :=
  every₃ fun i j p =>
    mem i (u₃ n) ⋏ mem j (u₃ n) ⋏ binary k p i j ⟹
      equivF (entry (u₃ S) p (u₃ s)) (atomValue R (u₃ s) i j)

/-- The assignment t agrees with s outside i. Both have domain n.
Since the two graphs are total functions this one-sided test suffices. -/
def agreesOff (i s t : Fin m) : Scoped m :=
  every₂ fun j y => neg (eq j (u₂ i)) ⋏ entry (u₂ s) j y ⟹ entry (u₂ t) j y

def allValue (n V S s i a : Fin m) : Scoped m :=
  every fun t =>
    mapsTo t (u n) (u V) ⋏ agreesOff (u i) (u s) t ⟹ entry (u S) (u a) t

/-- The truth set S is a relation between syntax and assignments.
The domain of quantification in a universal formula is exactly V. -/
def tarski (n V F S : Fin m) : Scoped m :=
  (every fun w => mem w (u S) ⟹
    (choose₂ fun p s => mem p (u₃ F) ⋏ mapsTo s (u₃ n) (u₃ V) ⋏ orderedPair (u₂ w) p s)) ⋏
  (every fun s => mapsTo s (u n) (u V) ⟹
    atomRule 0 eq (u n) (u S) s ⋏
    atomRule 1 mem (u n) (u S) s ⋏
    (every₂ fun a p => mem a (u₃ F) ⋏ tag 2 p a ⟹
      equivF (entry (u₃ S) p (u₂ s)) (neg (entry (u₃ S) a (u₂ s)))) ⋏
    (every₃ fun a b p => mem a (u₄ F) ⋏ mem b (u₄ F) ⋏ binary 3 p a b ⟹
      equivF (entry (u₄ S) p (u₃ s))
        (arr (entry (u₄ S) a (u₃ s)) (entry (u₄ S) b (u₃ s)))) ⋏
    (every₃ fun i a p => mem i (u₄ n) ⋏ mem a (u₄ F) ⋏ binary 4 p i a ⟹
      equivF (entry (u₄ S) p (u₃ s)) (allValue (u₄ n) (u₄ V) (u₄ S) (u₃ s) i a)))

/-- Pointwise transport of the tuple s to t along e. -/
def transports (e n s t : Fin m) : Scoped m :=
  every fun i => mem i (u n) ⟹
    (choose₂ fun x y => entry (u₃ s) (u₂ i) x ⋏ entry (u₃ t) (u₂ i) y ⋏ entry (u₃ e) x y)

/-- For every source tuple, require existence of its transported tuple
and agreement of the two truth sets on each formula. -/
def agreement (e n V W F S T : Fin m) : Scoped m :=
  every fun s => mapsTo s (u n) (u V) ⟹
    (choose fun t =>
      mapsTo t (u₂ n) (u₂ W) ⋏ transports (u₂ e) (u₂ n) (u s) t ⋏
      (every fun p => mem p (u₃ F) ⟹
        equivF (entry (u₃ S) p (u₂ s)) (entry (u₃ T) p (u t))))

def elementary (e V W : Fin m) : Scoped m :=
  mapsTo e V W ⋏
  (every fun n => natural n ⟹
    (choose₃ fun F S T =>
      language (u₃ n) F ⋏ tarski (u₃ n) (u₄ V) F S ⋏ tarski (u₃ n) (u₄ W) F T ⋏
      agreement (u₄ e) (u₃ n) (u₄ V) (u₄ W) F S T))

/-- a is an ordinal below l, moved by e, and all smaller ordinals are fixed. -/
def firstMoved (e l a : Fin m) : Scoped m :=
  mem a l ⋏ ordinal a ⋏ neg (entry e a a) ⋏
  (every fun b => mem b (u a) ⟹ entry (u e) b b)

def iterateAt (f e i : Fin m) : Scoped m :=
  choose₃ fun j x y => successor (u₃ i) j ⋏ entry (u₃ f) (u₃ i) x ⋏
    entry (u₃ f) j y ⋏ entry (u₃ e) x y

/-- The sequence has domain k+1 and range in l, including its last term. -/
def critical (e l k : Fin m) : Scoped m :=
  choose₂ fun D f => successor (u₂ k) D ⋏ mapsTo f D (u₂ l) ⋏
    (choose₂ fun z a => numeral 0 z ⋏ entry (u₂ f) z a ⋏ firstMoved (u₄ e) (u₄ l) a) ⋏
    (every fun i => mem i (u₃ k) ⟹ iterateAt (u f) (u₃ e) i)

def matrix (k : Fin m) : Scoped m :=
  natural k ⋏
  (choose₂ fun l r =>
    limit l ⋏ limit r ⋏ aboveOmega l ⋏ mem l r ⋏
    (choose₃ fun V W e => rankStage (u₃ l) V ⋏ rankStage (u₃ r) W ⋏
      elementary e V W ⋏ critical e (u₃ l) (u (u₄ k))))

end EmbeddingFormula

/-- The single unary pure set formula E, with its only free slot numbered zero. -/
def embedding : Unary :=
  let p : ArithGraph.Scoped 1 := EmbeddingFormula.matrix 0
  ⟨p.body, fun v h => p.bounded v (by omega)⟩

theorem embedding_closed (v : Nat) (h : v ≠ 0) : embedding.body.free v = false :=
  embedding.closed v h

end LTF.B
