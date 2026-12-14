import LTF.EXPORT.SharedContexts
import LTF.EXPORT.SharedQuantifiers
import LTF.EXPORT.SharedAtoms

/-! Every bounded-formula constructor is assembled from actual
contextual Hilbert trees. Only term-graph facts and child induction
hypotheses enter these local rules. -/
namespace LTF.EXPORT.Shared.Bounded
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Contexts
open Quantifiers (beforeAll afterAll beforeEx afterEx)

private def literal {c a b : Formula}
    (forward : Tree (imp a b)) (backward : Tree (imp b a)) : Both c a b :=
  ⟨Under.weaken forward c,Under.weaken backward c⟩

def atom {c p p' q q' : Formula} (x y : Nat) (relation : Formula)
    (left : Both c p p') (right : Both c q q')
    (freshX : c.occurs x = false) (freshY : c.occurs y = false) :
    Both c
      (ex x (ex y (conj p (conj q relation))))
      (ex x (ex y (conj p' (conj q' relation)))) :=
  Both.existsAt x
    (Both.existsAt y (left.pair (right.pair (Both.refl c relation))) freshY) freshX

def negation {c p q : Formula} (d : Nat) (child : Both c p q) :
    Both c (neg p) (imp q (Atoms.bottom d)) :=
  child.flip.trans (literal (Atoms.negToBottom d q) (Atoms.bottomToNeg d q))

def implication {c p p' q q' : Formula}
    (left : Both c p p') (right : Both c q q') :
    Both c (imp p q) (imp p' q') := left.imply right

def conjunction {c p p' q q' : Formula}
    (left : Both c p p') (right : Both c q q') :
    Both c (conj p q) (conj p' q') := left.pair right

/-- First apply the child proof under c ∧ n. Next choose the functional
bound value. Finally replace its graph and natural-number guard. -/
def universal {x v w : Nat} {c n n' q q' value value' copy : Formula}
    (names : Quantifiers.CopyScope x v w c n q' value copy)
    (term : Both c value value') (child : Both (conj c n) q q')
    (naturalForward : Tree (imp n n')) (naturalBackward : Tree (imp n' n))
    (total : Tree (imp c (ex v value)))
    (unique : Tree (imp c (imp (conj value copy) (eq w v)))) :
    Both c (beforeAll x v n q value) (afterAll x v n' q' value') := by
  let oldBound := Quantifiers.bound x v value
  have underGuard : Both (conj c n) (imp oldBound q) (imp oldBound q') :=
    (Both.refl (conj c n) oldBound).imply child
  have children : Both c (beforeAll x v n q value) (beforeAll x v n q' value) :=
    Both.relativeAll x underGuard names.contextX
  have choose : Both c (beforeAll x v n q' value) (afterAll x v n q' value) :=
    ⟨Quantifiers.allForward names.base names.contextX names.contextV total,
      Quantifiers.allBackward names unique⟩
  have natural : Both c n n' := literal naturalForward naturalBackward
  have guard : Both c (conj n (mem x v)) (conj n' (mem x v)) :=
    natural.pair (Both.refl c (mem x v))
  have inside : Both c (all x (imp (conj n (mem x v)) q'))
      (all x (imp (conj n' (mem x v)) q')) :=
    Both.forallAt x (guard.imply (Both.refl c q')) names.contextX
  have replace : Both c (afterAll x v n q' value) (afterAll x v n' q' value') :=
    Both.existsAt v (term.pair inside) names.contextV
  exact children.trans (choose.trans replace)

/-- The existential constructor uses the same child and graph
congruences; exchange of its witnesses requires no totality premise. -/
def existential {x v : Nat} {c n n' q q' value value' : Formula}
    (names : Quantifiers.Scope x v n q' value)
    (freshX : c.occurs x = false) (freshV : c.occurs v = false)
    (term : Both c value value') (child : Both (conj c n) q q')
    (naturalForward : Tree (imp n n')) (naturalBackward : Tree (imp n' n)) :
    Both c (beforeEx x v n q value) (afterEx x v n' q' value') := by
  let oldBound := Quantifiers.bound x v value
  have underGuard : Both (conj c n) (conj oldBound q) (conj oldBound q') :=
    (Both.refl (conj c n) oldBound).pair child
  have children : Both c (beforeEx x v n q value) (beforeEx x v n q' value) :=
    Both.relativeEx x underGuard freshX
  have exchange : Both c (beforeEx x v n q' value) (afterEx x v n q' value) :=
    literal (Quantifiers.exForward names) (Quantifiers.exBackward names)
  have natural : Both c n n' := literal naturalForward naturalBackward
  have guard : Both c (conj n (mem x v)) (conj n' (mem x v)) :=
    natural.pair (Both.refl c (mem x v))
  have inside : Both c (ex x (conj (conj n (mem x v)) q'))
      (ex x (conj (conj n' (mem x v)) q')) :=
    Both.existsAt x (guard.pair (Both.refl c q')) freshX
  have replace : Both c (afterEx x v n q' value) (afterEx x v n' q' value') :=
    Both.existsAt v (term.pair inside) freshV
  exact children.trans (exchange.trans replace)

/-- Leading existential arithmetic witnesses extend the same natural
environment as bounded witnesses. -/
def leading {x : Nat} {c n n' q q' : Formula}
    (fresh : c.occurs x = false) (child : Both (conj c n) q q')
    (naturalForward : Tree (imp n n')) (naturalBackward : Tree (imp n' n)) :
    Both c (ex x (conj n q)) (ex x (conj n' q')) := by
  have children := Both.relativeEx x child fresh
  have natural : Both c n n' := literal naturalForward naturalBackward
  have replace := Both.existsAt x (natural.pair (Both.refl c q')) fresh
  exact children.trans replace

#print axioms universal
#print axioms existential
#print axioms leading
end LTF.EXPORT.Shared.Bounded
