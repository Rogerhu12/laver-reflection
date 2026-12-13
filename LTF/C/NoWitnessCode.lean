import LTF.C.Witness

/-! Nested quantification in a limit test. For any internal matrix and
slot, build one code for the absence of an update satisfying the matrix.
It may be used as an operand on a different assignment after the outer
quantifier is opened. Both readings quantify over every assignment. -/
namespace LTF.C.Hilbert.NoWitnessCode
open Formula EntryCanon Quantified
open AtomicClause (maps bundle)
open WitnessTransfer (codeGuard existsAt evaluated)
open SyntaxTags (negCode allCode)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def flip {Γ : List Formula} {p q : Formula} (a : Seq Γ (iff p (neg q))) :
    Seq Γ (iff q (neg p)) := by
  apply Seq.pair
  · apply Seq.intro
    exact Seq.deny Seq.top.weak (a.first.weak.weak.mp Seq.top)
  · apply Seq.intro
    exact Seq.raa (a.second.weak.weak.mp Seq.top) Seq.top.weak

def reads (v r : Nat) := all 10 (imp (maps 10 6 v)
  (iff (query r 33 10) (neg (existsAt 10 v r))))

def localLaw (v r : Nat) := imp (clauses v r) (imp codeGuard (reads v r))

def interpret : Tree (all 50 (all 51 (localLaw 50 51))) := by
  let Γ := [maps 10 6 50,codeGuard,clauses 50 51]
  have c : Seq Γ (clauses 50 51) := Seq.top.weak.weak
  have h : Seq Γ (WitnessTransfer.test 10 50 51) :=
    ((Seq.mp.liftTree WitnessTransfer.evaluate).inst 10 (by decide)).spec.spec
  have a : Seq Γ (evaluated 10 50 51) := ((h.mp c).mp Seq.top).mp Seq.top.weak
  have s := Seq.gen 10 (flip a).intro (fr (by decide))
  exact Tree.generalize 50 (Tree.generalize 51 s.intro.intro.proof)

def output := conj codeGuard (conj (mem 33 7) (conj (reads 3 8) (reads 4 9)))
def result := ex 32 (ex 33 output)
def allTests := all 30 (all 31 (imp WitnessTransfer.guard result))

private def ctx := [allCode,negCode,WitnessTransfer.guard,laws]
private def assemble : Seq ctx result := by
  have l : Seq ctx laws := Seq.top.weak.weak.weak
  have t : Seq ctx WitnessTransfer.guard := Seq.top.weak.weak
  have n : Seq ctx ng := Seq.pair t.second Seq.top.weak
  have g : Seq ctx ag := Seq.pair t.first (Seq.pair (l.first.first.spec.spec.mp n) Seq.top)
  have h : Seq ctx codeGuard := Seq.pair n g
  have w := l.first.second.spec.spec.spec.mp g
  have x : Seq ctx (localLaw 3 8) :=
    ((Seq.mp.liftTree interpret).inst 3 (by decide +kernel)).inst 8 (by decide +kernel)
  have y : Seq ctx (localLaw 4 9) :=
    ((Seq.mp.liftTree interpret).inst 4 (by decide +kernel)).inst 9 (by decide +kernel)
  have a : Seq ctx (reads 3 8) := (x.mp l.second.first).mp h
  have b : Seq ctx (reads 4 9) := (y.mp l.second.second).mp h
  exact Seq.witness 32 (Seq.witness 33 (Seq.pair h (Seq.pair w (Seq.pair a b))))

def derive : Tree (imp laws allTests) := by
  have s : Seq [WitnessTransfer.guard,laws] result := by
    apply Seq.obtainEx (Seq.mp.liftTree SyntaxTags.negExists) _ (fr (by decide)) (by decide)
    exact Seq.obtainEx (Seq.mp.liftTree SyntaxTags.allExists) assemble
      (fr (by decide)) (by decide)
  have t := Seq.gen 31 s.intro (fr (by decide))
  exact (Seq.gen 30 t (fr (by decide))).intro.proof

def fromBundle : Tree (imp bundle allTests) := by
  have h : Seq [bundle] bundle := Seq.top
  have u := (Seq.mp.liftTree Quantified.derive).mp h
  exact ((Seq.mp.liftTree derive).mp u).intro.proof

def tape : Checked (imp bundle allTests) := compile fromBundle

#check fromBundle
#print axioms fromBundle
#check tape
#print axioms tape
end LTF.C.Hilbert.NoWitnessCode
