import LTF.U1.Readout

/-! Substitution in a positive occurrence of a translated arithmetic term.
The ambient hypothesis stays outside all the arithmetic binders. -/
namespace LTF.UD1.View
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)

abbrev Map (h p q : Formula) := Rule h (imp p q)

variable {h a b c d : Formula}

def recast {Γ : List Formula} (s : Seq Γ a) (p : a = b) : Seq Γ b := p ▸ s

def same (a : Formula) : Map h a a :=
  (Seq.self (Γ := [h]) a).intro.proof

def thenMap (u : Map h a b) (v : Map h b c) : Map h a c := by
  have s : Seq [a,h] h := Seq.top.weak
  exact (((Seq.mp.liftTree v).mp s).mp (((Seq.mp.liftTree u).mp s).mp Seq.top)).intro.intro.proof

def liftRule (r : Rule a b) : Map h a b :=
  Tree.mp (.leaf (.const (imp a b) h)) r

def pair (u : Map h a b) (v : Map h c d) : Map h (conj a c) (conj b d) := by
  have s : Seq [conj a c,h] h := Seq.top.weak
  have t : Seq [conj a c,h] (conj a c) := Seq.top
  exact (Seq.pair (((Seq.mp.liftTree u).mp s).mp t.first)
    (((Seq.mp.liftTree v).mp s).mp t.second)).intro.intro.proof

def arr (u : Map h b a) (v : Map h c d) : Map h (imp a c) (imp b d) := by
  have s : Seq [b,imp a c,h] h := Seq.top.weak.weak
  have t : Seq [b,imp a c,h] (imp a c) := Seq.top.weak
  have y := t.mp (((Seq.mp.liftTree u).mp s).mp Seq.top)
  exact (((Seq.mp.liftTree v).mp s).mp y).intro.intro.intro.proof

def flipNeg (u : Map h a b) : Map h (neg b) (neg a) := by
  have s : Seq [a,neg b,h] h := Seq.top.weak.weak
  exact (Seq.deny (((Seq.mp.liftTree u).mp s).mp Seq.top) Seq.top.weak).intro.intro.proof

def bind (i : Nat) (f : h.occurs i = false) (u : Map h a b) :
    Map h (all i a) (all i b) := by
  have s : Seq [all i a,h] h := Seq.top.weak
  have t : Seq [all i a,h] (all i a) := Seq.top
  exact (Seq.gen i (((Seq.mp.liftTree u).mp s).mp t.spec)
    (by simp [Fresh,occurs,f])).intro.intro.proof

def someAt (i : Nat) (f : h.occurs i = false) (u : Map h a b) :
    Map h (ex i a) (ex i b) := flipNeg (bind i f (flipNeg u))

def guarded (i : Nat) (n a : Formula) := neg (all i (imp n (neg a)))

def guard (i : Nat) (f : h.occurs i = false) (n : Formula) (u : Map h a b) :
    Map h (guarded i n a) (guarded i n b) :=
  flipNeg (bind i f (arr (same n) (flipNeg u)))

def node (i : Nat) (a b r : Formula) := ex i (ex (i+1) (conj a (conj b r)))

def join (i : Nat) (f : h.occurs i = false) (g : h.occurs (i+1) = false)
    (u : Map h a b) (v : Map h c d) (r : Formula) :
    Map h (node i a c r) (node i b d r) :=
  someAt i f (someAt (i+1) g (pair u (pair v (same r))))

def withData (u : Rule h a) (v : Map h a b) : Rule h b := by
  have s : Seq [h] h := Seq.top
  exact (((Seq.mp.liftTree v).mp s).mp ((Seq.mp.liftTree u).mp s)).intro.proof

def strengthen (r : Rule c h) (u : Map h a b) : Map c a b := cut r u

def inward (i : Nat) (p q : Formula) : Rule (ex i (conj p q)) (guarded i p q) := by
  let H := all i (imp p (neg q))
  have s : Seq [H,ex i (conj p q)] H := Seq.top
  have r : Seq [H,ex i (conj p q)] (ex i (conj p q)) := Seq.top.weak
  have a : Seq [conj p q,H,ex i (conj p q)] (conj p q) := Seq.top
  have n := Seq.gen i (Seq.deny a.second (s.spec.weak.mp a.first))
    (by simp [Fresh,H,ex,occurs])
  exact (Seq.deny n r).intro.proof

def introGuard (i : Nat) (n p : Formula) : Rule (all i p) (all i (imp n p)) :=
  underAll i (.leaf (.const p n))

end LTF.UD1.View
