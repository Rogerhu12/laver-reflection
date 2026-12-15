import LTF.Integration.Compare

/-! The two transfer arguments share an actual proof predicate, an arithmetic
translation graph and a closed PA formula. Both compare proofs of exactly
the same translated sentence, allowing different proof numbers. -/
namespace LTF.Transfer
open Laver.Arith LaverReflection

abbrev Prf := T → T → F

/-- A set of nonempty sets has a choice function with that set as domain. -/
def choiceZ : Z :=
  allZ fun A => joinZ impS (onSet A fun x => notZ (emptyZ x))
    (exZ fun f => joinZ andS (functionOn f A)
      (onSet A fun x => inSet x fun y => atZ f x y))

/-- A single extra axiom, checked at the same well-formedness row as the
other axioms. There is no change to the E scheme or its numeral rule. -/
def choiceRow : Rule := fun H r =>
  let q := choiceZ (N 0)
  both (eqn r (tag 5 [q])) (someF fun h => H 0 [q,h])

def plusRule : Rule := fun H r => eitherF (proofRule H r) (choiceRow H r)

def prfPlus (d q : T) : F := tape plusRule d (tag 5 [q])

/-- Unrestricted arithmetic binders at depth h. Slot zero of the body
names the new variable. Its set-theoretic guard quantifies over omega. -/
def arBinder : Rule := fun H r =>
  row₃ r 1 fun h p f => two fun u g =>
    let nat := natZ h (inc h)
    both (H 1 [inc h,u,g])
      (eitherF
        (both (eqn p (node 13 (N 0) u)) (eqn f (allS h (impS nat g))))
        (both (eqn p (node 14 (N 0) u)) (eqn f (exS h (andS nat g)))))

/-- The source syntax uses the original term, connective and bounded
quantifier tags, with 13 and 14 for unbounded quantifiers at any depth. -/
def arRule : Rule := fun H r =>
  eitherF (valueRule H r) (eitherF (matrixRule H r) (arBinder H r))

/-- Tag 15 admits the existing compressed closed existential block
verbatim. It is disjoint from the ordinary formula constructors. -/
def blockCode (b : T) : T := node 15 b (N 0)

def arGraph (a q : T) : F :=
  eitherF (trace arRule 1 [N 0,a,q])
    (someF fun b => both (eqn a (blockCode b)) (translate b q))

def prov (P : Prf) (q : T) : F := someF fun d => P d q

def EquivAr (P Q : Prf) : Form 0 :=
  (each fun a => each fun q =>
    arr (arGraph a q) (iffF (prov P q) (prov Q q))) 0

/-- Reflection always uses the original instance and truth predicates. -/
def checkedAt (P : Prf) (b a d : T) : F :=
  two fun u q => both (instanceGraph b a u) (both (translate u q) (P d q))

def reflection (P : Prf) : Form 0 :=
  (each fun b => each fun a => each fun d =>
    arr (both (formSigma b a) (checkedAt P b a d)) (truth b a)) 0

theorem reflection_te : reflection prfTE = RFN := rfl

end LTF.Transfer
