import LTF.UG2.Relativize

namespace LTF.UG2.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula

variable {Γ : List Formula} {a p q : Formula} {i : Nat}

def witnessRel (i : Nat) (m : Seq Γ a) (d : Seq Γ p) :
    Seq Γ (neg (all i (imp a (neg p)))) :=
  Seq.deny d.weak (Seq.top.spec.mp m.weak)

def obtainRel (h : Seq Γ (neg (all i (imp a (neg p)))))
    (k : Seq (conj a p::Γ) q) (fr : Fresh i Γ) (fv : q.occurs i = false) : Seq Γ q := by
  have n : Seq (neg q::Γ) (neg (conj a p)) :=
    Seq.deny (k.intro.weak.weak.mp Seq.top) Seq.top.weak
  have t : Seq (p::a::neg q::Γ) (conj a p) := Seq.pair Seq.top.weak Seq.top
  have u : Seq (a::neg q::Γ) (neg p) := Seq.deny t n.weak.weak
  exact Seq.raa (Seq.gen i u.intro (fr.cons fv)) h.weak

end LTF.UG2.Small
