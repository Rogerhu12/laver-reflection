import LTF.UD1.CellSplit
import LTF.UD1.ReadNested

/-! Keep independent local witnesses for two digit decompositions.
Both are read against the same five arithmetic values selected from
the first query, and both equations still use code slot 2. -/
namespace LTF.UD1.CellTwin
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (canonical edge)
open CellMatch (given)
open CellSplit (taken observed insideAt outsideAt block)
open Comparison (facts alternate)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private theorem unchanged (p : Formula) (i j : Nat)
    (h : p.occurs i = false) : p.change i j = p := by
  induction p with
  | eq a b | mem a b =>
    simp [occurs] at h
    simp [change, Ne.symm h.1, Ne.symm h.2]
  | neg a ih => simp [change, ih h]
  | imp a b ih jh =>
    simp [occurs] at h
    simp [change, ih h.1, jh h.2]
  | all a b ih =>
    by_cases e : i = a
    · simp [change,e]
    have v : b.occurs i = false := by simpa [occurs,e] using h
    simp [change, Ne.symm e, ih v]

private def initial := taken 122 160 161 127 98 97
def second := taken 123 146 147 127 98 97

private def independent : Rule CellSplit.first initial := by
  let H := CellSplit.first
  let A := observed 122 160 161 126 96 95
  let B := observed 122 160 161 126 96 97
  let C := observed 122 160 161 127 96 97
  have h : Seq [H] H := Seq.top
  have d : Seq [H] initial := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [A,ex 95 A,ex 126 (ex 95 A),H]
    have p : Seq Γ A := Seq.top
    have a : Seq Γ (ex 97 B) := by
      apply Edge.exposeName 95 p
      · simp [A,B,observed,insideAt,outsideAt,block,conj,change,
          Edge.shift (i := 97) (by decide) (by decide),GraphMove.replace]
      · decide
    have b : Seq Γ (ex 127 (ex 97 C)) := by
      apply Edge.exposeName 126 a
      · simp [B,C,observed,insideAt,outsideAt,block,conj,ex,change,
          Edge.shift (i := 127) (by decide) (by decide),GraphMove.replace]
      · decide
    apply Edge.exposeName 96 b
    · simp [C,observed,insideAt,outsideAt,block,conj,ex,change,
        Edge.shift (i := 98) (by decide) (by decide),GraphMove.replace]
    · decide
  exact d.intro.proof

def single : Rule (conj (facts 122 160 161) given) CellSplit.first := by
  let H := conj (facts 122 160 161) given
  have h : Seq [H] H := Seq.top
  have t := (Seq.mp.liftTree CellShape.derive).mp h.first
  exact ((Seq.mp.liftTree CellSplit.derive).mp (Seq.pair t h.second)).intro.proof

private def atSlot {p q r : Formula} (i j : Nat) (d : Rule (conj p given) q)
    (s : (imp (conj p given) q).allowed i j = true) (h : given.occurs i = false)
    (e : q.change i j = r) : Rule (conj (p.change i j) given) r := by
  have t : Seq [] (all i (imp (conj p given) q)) := ⟨Tree.generalize i d⟩
  have v := t.inst j s
  simp only [conj,change,unchanged given i j h,e] at v
  exact v.proof

private def firstName := Digits.other (facts 122 160 161)
private def lastName := firstName.change 161 147

private def changeDigit : Rule (conj firstName given) (taken 123 160 161 127 98 97) := by
  apply atSlot 122 123 (cut single independent) (by decide) (by decide)
  simp [initial,taken,observed,insideAt,outsideAt,block,conj,ex,change,
    Edge.shift (i := 122) (by decide) (by decide),GraphMove.replace]

private def changeRemainder : Rule (conj lastName given) (taken 123 160 147 127 98 97) := by
  apply atSlot 161 147 changeDigit (by decide) (by decide)
  have a := unchanged (canonical .times 160) 161 147 (by decide)
  have b := unchanged (canonical .plus 160) 161 147 (by decide)
  simp [taken,observed,insideAt,outsideAt,block,edge,conj,ex,change,a,b]

def other : Rule (conj alternate given) second := by
  apply atSlot 160 146 changeRemainder (by decide) (by decide)
  have a := unchanged (canonical .times 160) 160 146 (by decide)
  have b := unchanged (canonical .plus 160) 160 146 (by decide)
  simp [second,taken,observed,insideAt,outsideAt,block,edge,conj,ex,change,a,b]

def inputs := conj laws (conj (facts 122 160 161) alternate)
def outputs := conj CellSplit.first second

private def bothAt : Rule (conj CellFrame.frame inputs) outputs := by
  let H := conj CellFrame.frame inputs
  have h : Seq [H] H := Seq.top
  have g : Seq [H] given := Seq.pair h.second.first h.first
  have x := (Seq.mp.liftTree single).mp (Seq.pair h.second.second.first g)
  have y := (Seq.mp.liftTree other).mp (Seq.pair h.second.second.second g)
  exact (Seq.pair x y).intro.proof

private def choose : Rule inputs (conj CellFrame.chosen inputs) := by
  have h : Seq [inputs] inputs := Seq.top
  have v := (Seq.mp.liftTree CellShape.derive).mp h.second.first
  have t := (Seq.mp.liftTree CellFrame.select).mp v.second.first
  exact (Seq.pair t h).intro.proof

private def removeFrame (k : Rule outputs Nested.dataAt) :
    Rule (conj CellFrame.chosen inputs) Nested.dataAt := by
  apply Edge.bind 90 (by decide) (by decide)
  apply Edge.bind 91 (by decide) (by decide)
  apply Edge.bind 92 (by decide) (by decide)
  apply Edge.bind 93 (by decide) (by decide)
  apply Edge.bind 94 (by decide) (by decide)
  exact cut bothAt k

def split (k : Rule outputs Nested.dataAt) : Rule ReadNested.queries Nested.dataAt := by
  have h : Seq [ReadNested.queries] ReadNested.queries := Seq.top
  have v : Seq [ReadNested.queries] inputs := Seq.pair h.first.second h.second.second.second
  exact ((Seq.mp.liftTree (cut choose (removeFrame k))).mp v).intro.proof

def uniqueDigit (k : Rule outputs Nested.dataAt) : Rule packed decode :=
  ReadNested.uniqueDigit (split k)

#print axioms single
#print axioms other
#print axioms uniqueDigit

end LTF.UD1.CellTwin
