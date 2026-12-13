import LTF.C.DescentProof

/-!
# Reflecting an existential witness in pure Hilbert syntax

The structures have domains X and Y. Their truth sets S and T are relations
on codes and assignments. The formula P, its negation N and the universal
quantification Q of N are objects of the set language. The graph of the
assignment keeps all parameters except for the specified slot.

The Tarski clauses and the agreement condition are antecedents of a closed
sentence. No satisfaction axiom is added to the calculus.
-/

namespace LTF.C.Hilbert.Reflection
open Formula
open Descent (edge)

def X := 20
def Y := 21
def F := 22
def S := 23
def T := 24
def lengthName := 25
def negTag := 26
def allTag := 27

-- 0 is the base assignment. 1 is a candidate update and 2 its value.
def P := 3
def N := 4
def Q := 5
def slot := 6

def ordered (r x y : Nat) := ex 8 (conj (singleton 8 x 10)
  (ex 9 (conj (Restriction.unordered 9 x y 11) (Restriction.unordered r 8 9 12))))

def negCode := ordered N negTag P
def allCode := ex 13 (conj (ordered 13 slot N) (ordered Q allTag 13))

def atSlot (s : Nat) := conj (edge s slot 2)
  (all 16 (imp (edge s slot 16) (eq 2 16)))

/-- Every member is an ordered pair with index in the domain.
Every index in that domain has a unique value. -/
def functionOn (s : Nat) := conj
  (all 13 (imp (mem 13 s) (ex 14 (ex 15 (conj (mem 14 lengthName) (ordered 13 14 15))))))
  (all slot (imp (mem slot lengthName) (ex 2 (atSlot s))))

def maps (s D : Nat) := conj (functionOn s)
  (all slot (all 2 (imp (edge s slot 2) (mem 2 D))))

def agreesOff := all 14 (all 15 (imp (conj (neg (eq 14 slot)) (edge 0 14 15)) (edge 1 14 15)))
def update (D : Nat) := conj (maps 1 D) agreesOff

def inclusion := all 2 (imp (mem 2 X) (mem 2 Y))
def input := maps 0 X

def agreement := all 0 (imp input (all Q (imp (mem Q F)
  (iff (edge S Q 0) (edge T Q 0)))))

def negGuard := conj (mem P F) negCode
def allGuard := conj (mem slot lengthName) (conj (mem N F) allCode)

def negRule (D R : Nat) := all 1 (imp (maps 1 D)
  (all P (all N (imp negGuard (iff (edge R N 1) (neg (edge R P 1)))))))

def allValues (D R : Nat) := all 1 (imp (update D) (edge R N 1))

def allRule (D R : Nat) := all 0 (imp (maps 0 D)
  (all slot (all N (all Q (imp allGuard (iff (edge R Q 0) (allValues D R)))))))

def clauses (D R : Nat) := conj (negRule D R) (allRule D R)
def syntaxData := conj negGuard (conj allGuard (mem Q F))

def realized (D R : Nat) := conj (update D) (edge R P 1)
def above := ex 1 (realized Y T)
def value := ex 2 (conj (mem 2 X) (edge 1 slot 2))
def below := ex 1 (conj (realized X S) value)

/-- The reflected witness includes an actual element of X, its new
assignment, the unchanged parameters and the truth of P there. -/
def sentence := closed (imp inclusion (imp input
  (imp (clauses X S) (imp (clauses Y T) (imp agreement (imp syntaxData (imp above below)))))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {D R : Nat}

private def enlarge : Seq [input,inclusion] (maps 0 Y) := by
  have s : Seq [input,inclusion] input := Seq.top
  have k : Seq [input,inclusion] inclusion := Seq.top.weak
  exact Seq.pair s.first (Seq.gen slot (Seq.gen 2
    (Seq.intro (k.spec.weak.mp (s.second.spec.spec.weak.mp Seq.top)))
    (fresh (by decide))) (fresh (by decide)))

private def readSlot (m : Seq Γ (maps 1 X)) (i : Seq Γ (mem slot lengthName))
    (fr : Fresh 2 Γ) : Seq Γ value := by
  have h := m.first.second.spec.mp i
  have z : Seq (atSlot 1::Γ) (edge 1 slot 2) := Seq.top.first
  exact Seq.obtainEx h (Seq.witness 2 (Seq.pair (m.second.spec.spec.weak.mp z) z))
    fr (by decide)

private def negAt (d : Seq Γ (clauses D R)) (g : Seq Γ negGuard) (m : Seq Γ (maps 1 D)) :
    Seq Γ (iff (edge R N 1) (neg (edge R P 1))) :=
  (d.first.spec.mp m).spec.spec.mp g

private def allAt (d : Seq Γ (clauses D R)) (g : Seq Γ allGuard) (m : Seq Γ (maps 0 D)) :
    Seq Γ (iff (edge R Q 0) (allValues D R)) :=
  (d.second.spec.mp m).spec.spec.spec.mp g

/-- A satisfying update contradicts the universally quantified negation. -/
private def refute (large : Seq Γ above) (d : Seq Γ (clauses Y T))
    (g : Seq Γ syntaxData) (m : Seq Γ (maps 0 Y)) (fr : Fresh 1 Γ) :
    Seq Γ (neg (edge T Q 0)) := by
  have z : Seq (realized Y T::Γ) (realized Y T) := Seq.top
  have e := (negAt d.weak g.first.weak z.first.first).first
  have r := (allAt d g.second.first m).first
  apply Seq.obtainEx large _ fr (by decide)
  apply Seq.deny z.second.weak
  exact e.weak.mp ((r.weak.weak.mp Seq.top).spec.mp z.first.weak)

/-- The reverse direction of each small Tarski clause yields a
satisfying assignment and its witness in the smaller domain. -/
private def recover (fail : Seq Γ (neg (edge S Q 0))) (d : Seq Γ (clauses X S))
    (g : Seq Γ syntaxData) (m : Seq Γ input) (fr : Fresh 1 Γ) (fv : Fresh 2 Γ) :
    Seq Γ below := by
  let Δ := neg below::Γ
  have r := (allAt d g.second.first m).second
  have h : Seq Δ (allValues X S) := by
    apply Seq.gen 1 _ (fr.cons (by decide))
    apply Seq.intro
    have u : Seq (update X::Δ) (update X) := Seq.top
    have v := readSlot u.first g.second.first.first.weak.weak
      ((fv.cons (by decide)).cons (by decide))
    apply (negAt d.weak.weak g.first.weak.weak u.first).second.mp
    have no : Seq Δ (neg below) := Seq.top
    exact Seq.deny (Seq.witness 1 (Seq.pair (Seq.pair u.weak Seq.top) v.weak)) no.weak.weak
  exact Seq.raa (r.weak.mp h) fail.weak

private def ctx := [above,syntaxData,agreement,clauses Y T,clauses X S,input,inclusion]

/-- A closed, hypothesis-free proof tree. The assumptions on domains,
truth sets, assignments and codes occur inside its formula. -/
def transfer : Tree sentence := by
  have data : Seq ctx syntaxData := Seq.top.weak
  have ag : Seq ctx agreement := Seq.top.weak.weak
  have big : Seq ctx (clauses Y T) := Seq.top.weak.weak.weak
  have small : Seq ctx (clauses X S) := Seq.top.weak.weak.weak.weak
  have src : Seq ctx input := Seq.top.weak.weak.weak.weak.weak
  have dst : Seq ctx (maps 0 Y) := enlarge.weak.weak.weak.weak.weak
  have large : Seq ctx above := Seq.top
  have e := ((ag.spec.mp src).spec.mp data.second.second).first
  have fr : Fresh 1 ctx := fresh (by decide)
  have contra := refute large big data dst fr
  have n : Seq ctx (neg (edge S Q 0)) := Seq.deny (e.weak.mp Seq.top) contra.weak
  have answer := recover n small data src fr (fresh (by decide))
  exact Tree.bindAll answer.intro.intro.intro.intro.intro.intro.intro.proof

end LTF.C.Hilbert.Reflection

