import LTF.C.EntryCanon
import LTF.C.Transport
import LTF.C.Signature
import LTF.C.Induction

/-!
# The membership code on two indices

Use the empty set in slot 20, its singleton in 21 and their unordered
pair in 23. The witness occupying slot 22 is the ordered pair whose
first coordinate is the ordinal one and whose second coordinate is the
ordered pair of the indices. All objects are introduced by Hilbert trees.
-/
namespace LTF.C.Hilbert.SlotPair
open Formula
open Restriction (unordered)

def op (w i a : Nat) :=
  ex 17 (ex 18 (conj (Restriction.unordered 17 i i 19)
    (conj (Restriction.unordered 18 i a 19) (Restriction.unordered w 17 18 19))))

def binary := ex 13 (conj (op 13 20 21) (ex 14 (conj
  (neg (all 0 (imp (vacuous 0) (neg (succAt 0 14))))) (op 22 14 13))))

def two := conj (mem 20 23) (conj (mem 21 23)
  (conj (neg (eq 20 21)) (Restriction.unordered 23 20 21 35)))

def data := conj (Statement.inductiveAtZero.change 0 23) (conj two binary)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q : Formula}

private def renameEx {i j : Nat} (d : Seq [] (ex i p))
    (fr : q.occurs i = false) (ok : q.allowed j i = true)
    (e : q.change j i = p) : Seq [] (ex j q) := by
  have r : Seq [all j (neg q)] (all j (neg q)) := Seq.top
  have u : Seq [all j (neg q)] (neg (q.change j i)) := r.inst i ok
  rw [e] at u
  exact Seq.deny (Seq.gen i u (by simp [Fresh,occurs,fr])) d.weak

private def leftSet := unordered 17 31 31 19
private def rightSet := unordered 18 31 32 19
private def outerSet := unordered 30 17 18 19

private def leftExists : Seq [] (ex 17 leftSet) := by
  have a : Seq [] (ex 2 (unordered 2 31 31 3)) :=
    ((Seq.ax .pair).inst 31 (by decide)).inst 31 (by decide)
  exact Alpha.convert a (by decide)

private def rightExists : Seq [] (ex 18 rightSet) := by
  have a : Seq [] (ex 2 (unordered 2 31 32 3)) :=
    ((Seq.ax .pair).inst 31 (by decide)).inst 32 (by decide)
  exact Alpha.convert a (by decide)

private def outerExists : Seq [] (ex 30 outerSet) := by
  have a : Seq [] (ex 2 (unordered 2 17 18 3)) :=
    ((Seq.ax .pair).inst 17 (by decide)).inst 18 (by decide)
  exact Alpha.convert a (by decide)

/-- A Kuratowski pair for arbitrary entries in slots 31 and 32. -/
def pair : Tree (ex 30 (op 30 31 32)) := by
  have d : Seq [] (ex 30 (op 30 31 32)) := by
    apply Seq.obtainEx leftExists _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx rightExists.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx outerExists.weak.weak _ (fresh (by decide)) (by decide)
    let Δ := [outerSet,rightSet,leftSet]
    have l : Seq Δ leftSet := Seq.top.weak.weak
    have r : Seq Δ rightSet := Seq.top.weak
    exact Seq.witness 30 (Seq.witness 17 (Seq.witness 18 (Seq.pair l (Seq.pair r Seq.top))))
  exact d.proof

private def allPairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
  Seq.mp.liftTree (.generalize 31 (.generalize 32 pair))

private def innerPair : Seq [] (ex 13 (op 13 20 21)) := by
  have a : Seq [] (ex 30 (op 30 20 21)) :=
    (allPairs.inst 20 (by decide)).inst 21 (by decide)
  exact renameEx a (by decide) (by decide) rfl

private def codePair : Seq [] (ex 22 (op 22 21 13)) := by
  have a : Seq [] (ex 30 (op 30 21 13)) :=
    (allPairs.inst 21 (by decide)).inst 13 (by decide)
  exact renameEx a (by decide) (by decide) rfl

private def z := vacuous 20
private def o := unordered 21 20 20 7
private def t := unordered 23 20 21 35
private def ctx := [t,o,z]

private def zeroExists : Seq [] (ex 20 z) := by
  have h : Seq [] (ex 0 (vacuous 0)) := Seq.ax .empty
  exact renameEx h (by decide) (by decide) rfl

private def oneExists : Seq [] (ex 21 o) := by
  have a : Seq [] (ex 2 (unordered 2 20 20 3)) :=
    ((Seq.ax .pair).inst 20 (by decide)).inst 20 (by decide)
  exact Alpha.convert a (by decide)

private def twoExists : Seq [] (ex 23 t) := by
  have a : Seq [] (ex 2 (unordered 2 20 21 3)) :=
    ((Seq.ax .pair).inst 20 (by decide)).inst 21 (by decide)
  exact Alpha.convert a (by decide)

private def contract (h : Seq Γ (imp (neg p) p)) : Seq Γ p :=
  Seq.raa (h.weak.mp Seq.top) Seq.top

private def emptyIn : Seq ctx z := Seq.top.weak.weak

/-- The repeated-coordinate unordered-pair test is a singleton test. -/
private def oneTest : Seq ctx (iff (mem 7 21) (eq 7 20)) := by
  have s : Seq ctx o := Seq.top.weak
  exact Seq.pair (Seq.intro (contract (s.spec.first.weak.mp Seq.top)))
    (Seq.intro (s.spec.second.weak.mp (Seq.intro Seq.top.weak)))

private def firstSucc : Seq ctx (succAt 20 21) := by
  have h : Seq ctx (neg (mem 7 20)) := emptyIn.spec
  apply Seq.gen 7 _ (fresh (by decide))
  exact Seq.pair (Seq.intro (Seq.intro (oneTest.first.weak.weak.mp Seq.top.weak)))
    (Seq.intro (oneTest.second.weak.mp (Seq.top.mp h.weak)))

private def secondSucc : Seq ctx (succAt 21 23) := by
  have r : Seq ctx t := Seq.top
  have u : Seq ctx (iff (mem 7 23) (imp (neg (eq 7 20)) (eq 7 21))) := r.inst 7 (by decide)
  apply Seq.gen 7 _ (fresh (by decide))
  apply Seq.pair
  · apply Seq.intro
    apply Seq.intro
    have d : Seq [neg (mem 7 21),mem 7 23,t,o,z] (neg (eq 7 20)) :=
      Seq.deny (oneTest.second.weak.weak.weak.mp Seq.top) Seq.top.weak
    exact (u.first.weak.weak.mp Seq.top.weak).mp d
  · apply Seq.intro
    apply u.second.weak.mp
    apply Seq.intro
    have d : Seq [neg (eq 7 20),imp (neg (mem 7 21)) (eq 7 21),t,o,z] (neg (mem 7 21)) :=
      Seq.deny (oneTest.first.weak.weak.weak.mp Seq.top) Seq.top.weak
    exact Seq.top.weak.mp d


private def natural (i : Nat) := Statement.inductiveAtZero.change 0 i

private def isTwo : Seq ctx (natural 23) := by
  have b : Seq ctx (Induction.base Statement.inductiveAtZero) :=
    Seq.mp.liftTree Induction.natBase
  have s : Seq ctx (Induction.step Statement.inductiveAtZero) :=
    Seq.mp.liftTree Induction.natStep
  have a : Seq ctx (imp z (natural 20)) := b.inst 20 (by decide)
  have k : Seq ctx (imp (natural 20) (all 5 (imp (succAt 20 5) (natural 5)))) :=
    s.inst 20 (by decide)
  have m : Seq ctx (imp (succAt 20 21) (natural 21)) :=
    (k.mp (a.mp emptyIn)).inst 21 (by decide)
  have n : Seq ctx (imp (natural 21) (all 5 (imp (succAt 21 5) (natural 5)))) :=
    s.inst 21 (by decide)
  have d : Seq ctx (imp (succAt 21 23) (natural 23)) :=
    (n.mp (m.mp firstSucc)).inst 23 (by decide)
  exact d.mp secondSucc

private def distinct : Seq ctx (neg (eq 20 21)) := by
  have s : Seq ctx (iff (mem 20 21) (imp (neg (mem 20 20)) (eq 20 20))) :=
    firstSucc.inst 20 (by decide)
  have m := s.second.mp (Seq.ax (.refl 20)).weak.intro
  have a : Seq (eq 20 21::ctx) (eq 20 21) := Seq.top
  have e : Seq (eq 20 21::ctx) (vacuous 21) := eqMove a emptyIn.weak (by decide)
  exact Seq.deny m.weak (e.inst 20 (by decide))

private def coordinates : Seq ctx two := by
  have r : Seq ctx t := Seq.top
  have a : Seq ctx (iff (mem 20 23) (imp (neg (eq 20 20)) (eq 20 21))) :=
    r.inst 20 (by decide)
  have b : Seq ctx (iff (mem 21 23) (imp (neg (eq 21 20)) (eq 21 21))) :=
    r.inst 21 (by decide)
  have x := a.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 20)) Seq.top))
  have y := b.second.mp (Seq.ax (.refl 21)).weak.intro
  exact Seq.pair x (Seq.pair y (Seq.pair distinct r))

private def oneAt (v : Nat) := neg (all 0 (imp (vacuous 0) (neg (succAt 0 v))))
private def oneWitness : Seq ctx (oneAt 21) := by
  let p := all 0 (imp (vacuous 0) (neg (succAt 0 21)))
  have q : Seq (p::ctx) p := Seq.top
  exact Seq.deny firstSucc.weak ((q.inst 20 (by decide)).mp emptyIn.weak)

private def placed := op 22 21 13::op 13 20 21::ctx

/-- Use exactly the already constructed ordinal one for the outer tag. -/
private def code : Seq placed binary := by
  have x : Seq placed (op 13 20 21) := Seq.top.weak
  have y : Seq placed (op 22 21 13) := Seq.top
  apply Seq.witness 13
  apply Seq.pair x
  let p := all 14 (neg (conj (oneAt 14) (op 22 14 13)))
  have q : Seq (p::placed) p := Seq.top
  exact Seq.deny (Seq.pair oneWitness.weak.weak y).weak (q.inst 21 (by decide))

private def record : Seq ctx (ex 22 data) := by
  have x : Seq ctx (ex 13 (op 13 20 21)) := Seq.mp.liftTree innerPair.proof
  apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
  have y : Seq (op 13 20 21::ctx) (ex 22 (op 22 21 13)) := Seq.mp.liftTree codePair.proof
  apply Seq.obtainEx y _ (fresh (by decide)) (by decide)
  exact Seq.witness 22 (Seq.pair isTwo.weak.weak (Seq.pair coordinates.weak.weak code))

/-- A closed derivation with the three indices and the formula code
in their specified slots. -/
def construct : Tree (ex 20 (ex 21 (ex 23 (ex 22 data)))) := by
  have d : Seq [] (ex 20 (ex 21 (ex 23 (ex 22 data)))) := by
    apply Seq.obtainEx zeroExists _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx oneExists.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx twoExists.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 20 (Seq.witness 21 (Seq.witness 23 record))
  exact d.proof

end LTF.C.Hilbert.SlotPair
