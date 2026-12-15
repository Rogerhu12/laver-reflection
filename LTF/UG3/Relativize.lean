import LTF.U1.Rules

/-! Relativization in the pure calculus. A universal deduction needs
    coverage of possible counterexamples. For an existential deduction
    it suffices to find one witness in the structure whenever a witness
    exists. Bounded tests have both properties by a local range proof. -/
namespace LTF.UG3.Relativize
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula

def rel (v : Nat) : Formula → Formula
  | eq i j => eq i j
  | mem i j => mem i j
  | neg p => neg (rel v p)
  | imp p q => imp (rel v p) (rel v q)
  | all i p => all i (imp (mem i v) (rel v p))

abbrev Same (Γ : List Formula) (v : Nat) (p : Formula) := Seq Γ (iff p (rel v p))
def inside (v i : Nat) (p : Formula) := all i (imp (mem i v) p)
def someIn (v i : Nat) (p : Formula) := neg (inside v i (neg p))
def cover (v i : Nat) (p : Formula) := imp (inside v i p) (all i p)
def witnesses (v i : Nat) (p : Formula) := imp (ex i p) (someIn v i p)

variable {Γ : List Formula} {v i : Nat} {a b p q : Formula}

def same (p : Formula) : Seq Γ (iff p p) := Seq.pair (Seq.self p) (Seq.self p)
def member (v i j : Nat) : Same Γ v (mem i j) := same _
def equal (v i j : Nat) : Same Γ v (eq i j) := same _

def contra (d : Seq Γ (imp a b)) : Seq Γ (imp (neg b) (neg a)) :=
  Seq.intro (Seq.deny (d.weak.weak.mp Seq.top) Seq.top.weak)

def reverse (d : Seq Γ (iff a b)) : Seq Γ (iff (neg a) (neg b)) :=
  Seq.pair (contra d.second) (contra d.first)

def deny (h : Same Γ v p) : Same Γ v (neg p) := reverse h

def arrow (h : Seq Γ (iff a b)) (d : Seq (a::Γ) (iff p q)) :
    Seq Γ (iff (imp a p) (imp b q)) := by
  have u : Seq (imp a p::Γ) (imp b q) := by
    have r : Seq (b::imp a p::Γ) a := h.second.weak.weak.mp Seq.top
    have t : Seq (b::imp a p::Γ) (imp a p) := Seq.top.weak
    exact ((d.first.intro.weak.weak.mp r).mp (t.mp r)).intro
  have k : Seq (imp b q::Γ) (imp a p) := by
    have t : Seq (a::imp b q::Γ) (imp b q) := Seq.top.weak
    exact ((d.second.intro.weak.weak.mp Seq.top).mp
      (t.mp (h.first.weak.weak.mp Seq.top))).intro
  exact Seq.pair u.intro k.intro

def implication (h : Same Γ v a) (d : Same (a::Γ) v p) :
    Same Γ v (imp a p) := arrow h d

def both (h : Same Γ v a) (d : Same (a::Γ) v p) :
    Same Γ v (conj a p) := deny (implication h (deny d))

def equivalence (h : Same Γ v a) (d : Same Γ v p) :
    Same Γ v (iff a p) :=
  both (implication h d.weak) (implication d.weak h.weak.weak)

private def each (d : Seq Γ (imp p q)) (fr : Fresh i Γ) :
    Seq Γ (imp (all i p) (all i q)) := by
  have a : Seq (all i p::Γ) (all i p) := Seq.top
  exact (Seq.gen i (d.weak.mp a.spec) (fr.cons (by simp [occurs]))).intro

def localTest (d : Seq (mem i v::Γ) (iff p q)) (fr : Fresh i Γ) :
    Seq Γ (iff (inside v i p) (inside v i q)) := by
  have h := arrow (same (mem i v)) d
  exact Seq.pair (each h.first fr) (each h.second fr)

def narrow (p : Formula) (v : Nat) (fr : Fresh i Γ) :
    Seq Γ (imp (all i p) (inside v i p)) := by
  have a : Seq (all i p::Γ) (all i p) := Seq.top
  have b : Seq (all i p::Γ) (imp (mem i v) p) := Seq.intro a.spec.weak
  exact (Seq.gen i b (fr.cons (by simp [occurs]))).intro

def universal (d : Same (mem i v::Γ) v p) (k : Seq Γ (cover v i p))
    (fr : Fresh i Γ) : Same Γ v (all i p) := by
  have b := localTest d fr
  exact Seq.pair (Seq.intro (b.first.weak.mp ((narrow p v fr).weak.mp Seq.top)))
    (Seq.intro (k.weak.mp (b.second.weak.mp Seq.top)))

def existential (d : Same (mem i v::Γ) v p) (k : Seq Γ (witnesses v i p))
    (fr : Fresh i Γ) : Same Γ v (ex i p) := by
  have b := reverse (localTest (reverse d) fr)
  have r := contra (narrow (neg p) v fr)
  exact Seq.pair (Seq.intro (b.first.weak.mp (k.weak.mp Seq.top)))
    (Seq.intro (r.weak.mp (b.second.weak.mp Seq.top)))

def pack (i : Nat) (p q : Formula) (fr : Fresh i Γ) :
    Seq Γ (iff (neg (all i (imp p (neg q)))) (ex i (conj p q))) := by
  let a := imp p (neg q)
  have d := each (Seq.dne (Seq.top (Γ := Γ) (p := neg (neg a)))).intro fr
  have k : Seq Γ (imp a (neg (neg a))) := Seq.intro (Seq.deny Seq.top.weak Seq.top)
  exact Seq.pair (contra d) (contra (each k fr))

def coversWhen (p : Formula) (r : Seq Γ (imp a (mem i v))) (fr : Fresh i Γ) :
    Seq Γ (cover v i (imp a p)) := by
  have h : Seq (inside v i (imp a p)::Γ) (inside v i (imp a p)) := Seq.top
  have t : Seq (inside v i (imp a p)::Γ) (imp a p) :=
    Seq.intro ((h.spec.weak.mp (r.weak.weak.mp Seq.top)).mp Seq.top)
  exact (Seq.gen i t (fr.cons (by simp [inside,occurs]))).intro

def findsWhen (p : Formula) (r : Seq Γ (imp p (mem i v))) (fr : Fresh i Γ) :
    Seq Γ (witnesses v i p) := by
  have h : Seq (inside v i (neg p)::Γ) (inside v i (neg p)) := Seq.top
  have t : Seq (inside v i (neg p)::Γ) (neg p) :=
    Seq.deny Seq.top (h.spec.weak.mp (r.weak.weak.mp Seq.top))
  have u := (Seq.gen i t (fr.cons (by simp [inside,occurs]))).intro
  exact contra u

def underAll (h : Same (mem i v::Γ) v a) (d : Same (a::mem i v::Γ) v p)
    (r : Seq Γ (imp a (mem i v))) (fr : Fresh i Γ) : Same Γ v (all i (imp a p)) :=
  universal (implication h d) (coversWhen p r fr) fr

def underEx (h : Same (mem i v::Γ) v a) (d : Same (a::mem i v::Γ) v p)
    (r : Seq Γ (imp (conj a p) (mem i v))) (fr : Fresh i Γ) : Same Γ v (ex i (conj a p)) :=
  existential (both h d) (findsWhen _ r fr) fr

def witnessAt (h : Seq Γ (mem i v)) (d : Seq Γ p) : Seq Γ (someIn v i p) := by
  have a : Seq (inside v i (neg p)::Γ) (inside v i (neg p)) := Seq.top
  exact Seq.deny d.weak (a.spec.mp h.weak)

def useWitness (h : Seq Γ (someIn v i p)) (d : Seq (p::mem i v::Γ) q)
    (fr : Fresh i Γ) (fq : q.occurs i = false) : Seq Γ q := by
  have w := (pack i (mem i v) p fr).first.mp h
  apply Seq.obtainEx w _ fr fq
  have t : Seq (conj (mem i v) p::Γ) (conj (mem i v) p) := Seq.top
  exact (d.intro.intro.weak.mp t.first).mp t.second

end LTF.UG3.Relativize
