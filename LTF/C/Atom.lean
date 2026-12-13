import LTF.C.Lift

/-!
# Reading a membership atom from two truth graphs

Coordinates 20 and 21 lie in the common domain 23 of the assignments
27 and 28. The language is 24 and the two truth graphs are 25 and 26.
Slot 22 is the code of the membership atom. The slots for the four
designated values are 3, 61, 4, 62, in that order. This makes the last
implication directly usable with the graph square.

All assertions below are Hilbert formulas or proof trees. In particular
the two existential values in the atomic Tarski rule are independent
witnesses. Identifying them with the designated values uses the
functionality of the assignment and equality substitution.
-/
namespace LTF.C.Hilbert.Atom
open Formula
open Descent (edge)

def i := 20
def j := 21
def p := 22
def n := 23
def language := 24
def truth (b : Bool) := if b then 26 else 25
def tuple (b : Bool) := if b then 28 else 27
def left (b : Bool) := if b then 4 else 3
def right (b : Bool) := if b then 62 else 61

def zero := vacuous 14
def one := ex 0 (conj (vacuous 0) (succAt 0 14))
def binary (tag : Formula) := ex 13 (conj (Lift.ordered 13 i j)
  (ex 14 (conj tag (Lift.ordered p 14 13))))
def guard := conj (mem i n) (conj (mem j n) (binary one))

/-- The common formation rule has both atomic tags. -/
def generated := all i (all j (all p (imp
  (conj (mem i n) (conj (mem j n) (imp (neg (binary zero)) (binary one))))
  (mem p language))))

def values (b : Bool) (a c : Nat) :=
  conj (edge (tuple b) i a) (conj (edge (tuple b) j c) (mem a c))
def atomValue (b : Bool) := ex 0 (ex 1 (values b 0 1))
def entry (b : Bool) := edge (truth b) p (tuple b)
def atomRule (b : Bool) :=
  all i (all j (all p (imp guard (iff (entry b) (atomValue b)))))

def functional (b : Bool) := all 15 (all 16 (all 17
  (imp (conj (edge (tuple b) 15 16) (edge (tuple b) 15 17)) (eq 16 17))))
def named (b : Bool) :=
  conj (edge (tuple b) i (left b)) (edge (tuple b) j (right b))
def member (b : Bool) := mem (left b) (right b)
def side (b : Bool) := conj (atomRule b) (conj (functional b) (named b))

def agreement := all p (imp (mem p language) (iff (entry false) (entry true)))
def given := conj guard (conj generated (conj agreement (conj (side false) (side true))))
def result := iff (member false) (member true)

private theorem fresh {k : Nat} {Γ : List Formula}
    (h : Γ.all (fun f => !f.occurs k) = true) : Fresh k Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {a c d : Formula}

/-- The two atomic slots may be equal. No inequality of their values
or of their indices is needed. -/
private def uniquely (b : Bool) (u : Seq Γ (functional b)) :
    Seq Γ (imp (conj (edge (tuple b) i 0) (edge (tuple b) i (left b))) (eq 0 (left b))) ×
    Seq Γ (imp (conj (edge (tuple b) j 1) (edge (tuple b) j (right b))) (eq 1 (right b))) := by
  cases b <;> constructor
  · exact ((u.inst i (by decide)).inst 0 (by decide)).inst 3 (by decide)
  · exact ((u.inst j (by decide)).inst 1 (by decide)).inst 61 (by decide)
  · exact ((u.inst i (by decide)).inst 0 (by decide)).inst 4 (by decide)
  · exact ((u.inst j (by decide)).inst 1 (by decide)).inst 62 (by decide)

private def identify (b : Bool) (u : Seq Γ (functional b)) (h : Seq Γ (named b))
    (t : Seq Γ (values b 0 1)) : Seq Γ (member b) := by
  have z := uniquely b u
  have e := z.1.mp (Seq.pair t.first h.first)
  have f := z.2.mp (Seq.pair t.second.first h.second)
  have m : Seq Γ (mem (left b) 1) := eqMove e t.second.second rfl
  cases b <;> exact eqMove f m rfl

/-- Eliminate arbitrary witnesses supplied by the atomic truth test. -/
private def read (b : Bool) :
    Tree (imp (side b) (imp (atomValue b) (member b))) := by
  let Δ := [atomValue b,side b]
  have u : Seq Δ (side b) := Seq.top.weak
  have h : Seq Δ (atomValue b) := Seq.top
  have m : Seq Δ (member b) := by
    apply Seq.obtainEx h _ (fresh (by unfold Δ; cases b <;> decide)) (by cases b <;> decide)
    have j' : Seq (ex 1 (values b 0 1)::Δ) (ex 1 (values b 0 1)) := Seq.top
    apply Seq.obtainEx j' _ (fresh (by unfold Δ; cases b <;> decide)) (by cases b <;> decide)
    exact identify b u.second.first.weak.weak u.second.second.weak.weak Seq.top
  exact m.intro.intro.proof

/-- Conversely use the two designated values themselves as witnesses. -/
private def make (b : Bool) (h : Seq Γ (named b)) (m : Seq Γ (member b)) :
    Seq Γ (atomValue b) := by
  have z : Seq Γ (values b (left b) (right b)) := Seq.pair h.first (Seq.pair h.second m)
  have y : Seq Γ (ex 1 (values b (left b) 1)) := by
    apply Seq.deny z.weak
    have k : Seq (all 1 (neg (values b (left b) 1))::Γ)
        (all 1 (neg (values b (left b) 1))) := Seq.top
    cases b with
    | false => exact k.inst 61 (by decide)
    | true => exact k.inst 62 (by decide)
  apply Seq.deny y.weak
  have k : Seq (all 0 (neg (ex 1 (values b 0 1)))::Γ)
      (all 0 (neg (ex 1 (values b 0 1)))) := Seq.top
  cases b with
  | false => exact k.inst 3 (by decide)
  | true => exact k.inst 4 (by decide)

private def evaluate (b : Bool) (t : Seq Γ (side b)) (h : Seq Γ guard) :
    Seq Γ (iff (entry b) (member b)) := by
  have z := t.first.spec.spec.spec.mp h
  have toVal := (Seq.mp.liftTree (read b)).mp t
  exact Seq.pair (Seq.intro (toVal.weak.mp (z.first.weak.mp Seq.top)))
    (Seq.intro (z.second.weak.mp (make b t.second.second.weak Seq.top)))

private def chain (e : Seq Γ (iff a c)) (f : Seq Γ (iff c d)) : Seq Γ (iff a d) :=
  Seq.pair (Seq.intro (f.first.weak.mp (e.first.weak.mp Seq.top)))
    (Seq.intro (e.second.weak.mp (f.second.weak.mp Seq.top)))

/-- The atom belongs to the language by the second disjunct of the
formation rule. Agreement on its truth transfers actual membership
in both directions. -/
def preserve : Tree (imp given result) := by
  have h : Seq [given] given := Seq.top
  have g := h.first
  have atom : Seq [given] (mem p language) :=
    h.second.first.spec.spec.spec.mp (Seq.pair g.first
      (Seq.pair g.second.first (Seq.intro g.second.second.weak)))
  have e := h.second.second.first.spec.mp atom
  have l := evaluate false h.second.second.second.first g
  have r := evaluate true h.second.second.second.second g
  exact (chain (Seq.pair l.second l.first) (chain e r)).intro.proof

def sentence := closed (imp given result)
def closedTransfer : Tree sentence := Tree.bindAll preserve


/-- Assignments and codes may be chosen again for each pair of graph
queries. The two truth sets need only serve the current comparison. -/
def witnesses := [20,21,22,23,24,25,26,27,28]
def query := conj (edge Lift.F Lift.J Lift.K) (edge Lift.F 3 4)
def supported := all Lift.J (all Lift.K (all 3 (all 4
  (imp query (Height.block witnesses given)))))

private def eliminate (vs : List Nat) (ok : vs.all (fun k => !result.occurs k) = true) :
    Tree (imp (Height.block vs given) result) := by
  match vs with
  | [] => exact preserve
  | k::ks =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    let z := Height.block ks given
    have h : Seq [ex k z] (ex k z) := Seq.top
    have d : Seq [z,ex k z] result := (Seq.mp.liftTree (eliminate ks ok.2)).mp Seq.top
    exact (Seq.obtainEx h d (by simp [Fresh,ex,occurs]) (by simpa using ok.1)).intro.proof

/-- Recover the precise universally quantified membership premise of
the image-graph square by eliminating the local assignments. -/
def members : Tree (imp supported Lift.members) := by
  have h : Seq [supported] supported := Seq.top
  have d : Seq [supported] Lift.members := by
    apply Seq.gen Lift.J _ (fresh (by decide))
    apply Seq.gen Lift.K _ (fresh (by decide))
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    have t : Seq [query,supported] result :=
      (Seq.mp.liftTree (eliminate witnesses (by decide))).mp
        (h.spec.spec.spec.spec.weak.mp Seq.top)
    exact t.first
  exact d.intro.proof

def squareInput := conj Lift.facts (conj Lift.pairs Lift.functional)
def squareSentence := closed (imp supported (imp squareInput (eq Lift.v Lift.w)))

/-- The square now follows from the atomic truth tests, pair preservation
and functionality, without a separate membership premise. -/
def square : Tree squareSentence := by
  have a : Seq [squareInput,supported] squareInput := Seq.top
  have t : Seq [squareInput,supported] Lift.members := (Seq.mp.liftTree members).mp Seq.top.weak
  have g : Seq [squareInput,supported] Lift.given :=
    Seq.pair a.first (Seq.pair a.second.first (Seq.pair t a.second.second))
  exact Tree.bindAll ((Seq.mp.liftTree Lift.commute).mp g).intro.intro.proof

end LTF.C.Hilbert.Atom
