import LTF.C.Hilbert

/-! Contextual congruence as actual pure Hilbert trees. These operators
support the finite syntax induction before the result is replayed by
the independent checker. -/
namespace LTF.EXPORT.Shared.Contexts
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev Under (c a b : Formula) := Tree (imp c (imp a b))

structure Both (c a b : Formula) where
  forward : Under c a b
  backward : Under c b a

namespace Under
variable {c a b d p q : Formula}

def refl (c a : Formula) : Under c a a := by
  have h : Seq [a,c] a := Seq.top
  exact h.intro.intro.proof

def trans (first : Under c a b) (second : Under c b d) : Under c a d := by
  have h : Seq [a,c] a := Seq.top
  have context : Seq [a,c] c := Seq.top.weak
  have middle : Seq [a,c] b := ((Seq.mp.liftTree first).mp context).mp h
  exact (((Seq.mp.liftTree second).mp context).mp middle).intro.intro.proof

def weaken (proof : Tree (imp a b)) (c : Formula) : Under c a b := by
  have h : Seq [a,c] a := Seq.top
  exact ((Seq.mp.liftTree proof).mp h).intro.intro.proof

def negate (ab : Under c a b) : Under c (neg b) (neg a) := by
  have h : Seq [a,neg b,c] a := Seq.top
  have context : Seq [a,neg b,c] c := Seq.top.weak.weak
  have yes : Seq [a,neg b,c] b := ((Seq.mp.liftTree ab).mp context).mp h
  have no : Seq [a,neg b,c] (neg b) := Seq.top.weak
  exact (Seq.deny yes no).intro.intro.proof

def imply (pa : Under c p a) (bq : Under c b q) :
    Under c (imp a b) (imp p q) := by
  have h : Seq [p,imp a b,c] p := Seq.top
  have context : Seq [p,imp a b,c] c := Seq.top.weak.weak
  have premise : Seq [p,imp a b,c] a := ((Seq.mp.liftTree pa).mp context).mp h
  have arrow : Seq [p,imp a b,c] (imp a b) := Seq.top.weak
  have out : Seq [p,imp a b,c] q :=
    ((Seq.mp.liftTree bq).mp context).mp (arrow.mp premise)
  exact out.intro.intro.intro.proof

def pair (ab : Under c a b) (pq : Under c p q) :
    Under c (conj a p) (conj b q) := by
  have h : Seq [conj a p,c] (conj a p) := Seq.top
  have context : Seq [conj a p,c] c := Seq.top.weak
  have left : Seq [conj a p,c] b := ((Seq.mp.liftTree ab).mp context).mp h.first
  have right : Seq [conj a p,c] q := ((Seq.mp.liftTree pq).mp context).mp h.second
  exact (left.pair right).intro.intro.proof

def forallAt (x : Nat) (ab : Under c a b) (fresh : c.occurs x = false) :
    Under c (all x a) (all x b) := by
  have h : Seq [all x a,c] (all x a) := Seq.top
  have context : Seq [all x a,c] c := Seq.top.weak
  have out : Seq [all x a,c] b := ((Seq.mp.liftTree ab).mp context).mp h.spec
  exact (Seq.gen x out (by simp [Fresh,occurs,fresh])).intro.intro.proof

def existsAt (x : Nat) (ab : Under c a b) (fresh : c.occurs x = false) :
    Under c (ex x a) (ex x b) :=
  negate (forallAt x (negate ab) fresh)

/-- The child induction hypothesis has the extended natural-number
environment c ∧ n. Its natural guard stays inside the universal. -/
def relativeAll (x : Nat) (ab : Under (conj c p) a b)
    (fresh : c.occurs x = false) :
    Under c (all x (imp p a)) (all x (imp p b)) := by
  have guard : Seq [p,all x (imp p a),c] p := Seq.top
  have context : Seq [p,all x (imp p a),c] c := Seq.top.weak.weak
  have source : Seq [p,all x (imp p a),c] (all x (imp p a)) := Seq.top.weak
  have input : Seq [p,all x (imp p a),c] a := source.spec.mp guard
  have out : Seq [p,all x (imp p a),c] b :=
    ((Seq.mp.liftTree ab).mp (context.pair guard)).mp input
  exact (Seq.gen x out.intro (by simp [Fresh,occurs,fresh])).intro.intro.proof

def relativeEx (x : Nat) (ab : Under (conj c p) a b)
    (fresh : c.occurs x = false) :
    Under c (ex x (conj p a)) (ex x (conj p b)) := by
  have input : Seq [conj p a,ex x (conj p a),c] (conj p a) := Seq.top
  have context : Seq [conj p a,ex x (conj p a),c] c := Seq.top.weak.weak
  have out : Seq [conj p a,ex x (conj p a),c] b :=
    ((Seq.mp.liftTree ab).mp (context.pair input.first)).mp input.second
  have witness : Seq [conj p a,ex x (conj p a),c] (ex x (conj p b)) :=
    Seq.witness x (input.first.pair out)
  have source : Seq [ex x (conj p a),c] (ex x (conj p a)) := Seq.top
  exact (source.obtainEx witness (by simp [Fresh,ex,occurs,fresh])
    (by simp [ex,occurs])).intro.intro.proof

def stronger (dc : Tree (imp d c)) (ab : Under c a b) : Under d a b := by
  have context : Seq [a,d] d := Seq.top.weak
  have old : Seq [a,d] c := (Seq.mp.liftTree dc).mp context
  have input : Seq [a,d] a := Seq.top
  exact (((Seq.mp.liftTree ab).mp old).mp input).intro.intro.proof

end Under

namespace Both
variable {c a b d p q : Formula}

def refl (c a : Formula) : Both c a a := ⟨Under.refl c a,Under.refl c a⟩

def trans (ab : Both c a b) (bd : Both c b d) : Both c a d :=
  ⟨ab.forward.trans bd.forward,bd.backward.trans ab.backward⟩

def flip (ab : Both c a b) : Both c (neg a) (neg b) :=
  ⟨ab.backward.negate,ab.forward.negate⟩

def imply (ab : Both c a b) (pq : Both c p q) : Both c (imp a p) (imp b q) :=
  ⟨ab.backward.imply pq.forward,ab.forward.imply pq.backward⟩

def pair (ab : Both c a b) (pq : Both c p q) : Both c (conj a p) (conj b q) :=
  ⟨ab.forward.pair pq.forward,ab.backward.pair pq.backward⟩

def forallAt (x : Nat) (ab : Both c a b) (fresh : c.occurs x = false) :
    Both c (all x a) (all x b) :=
  ⟨Under.forallAt x ab.forward fresh,Under.forallAt x ab.backward fresh⟩

def existsAt (x : Nat) (ab : Both c a b) (fresh : c.occurs x = false) :
    Both c (ex x a) (ex x b) :=
  ⟨Under.existsAt x ab.forward fresh,Under.existsAt x ab.backward fresh⟩

def relativeAll (x : Nat) (ab : Both (conj c p) a b) (fresh : c.occurs x = false) :
    Both c (all x (imp p a)) (all x (imp p b)) :=
  ⟨Under.relativeAll x ab.forward fresh,Under.relativeAll x ab.backward fresh⟩

def relativeEx (x : Nat) (ab : Both (conj c p) a b) (fresh : c.occurs x = false) :
    Both c (ex x (conj p a)) (ex x (conj p b)) :=
  ⟨Under.relativeEx x ab.forward fresh,Under.relativeEx x ab.backward fresh⟩

end Both
#print axioms Under.relativeAll
#print axioms Under.relativeEx
end LTF.EXPORT.Shared.Contexts
