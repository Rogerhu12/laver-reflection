import LTF.C.Hilbert

/-! Renaming bound variables by proof, including under negative
occurrences. Two independently generated graph queries can use different
temporary slots for their ordered pairs. The checker for this conversion
has a soundness proof producing actual MP/generalization trees. -/
namespace LTF.C.Hilbert.Alpha
open Formula

def check : Nat → Formula → Formula → Bool
  | 0, p, q => decide (p = q)
  | n+1, neg p, neg q => check n q p
  | n+1, imp a b, imp c d => check n c a && check n b d
  | n+1, all i p, all j q =>
    let z := 128+n
    let t := q.change j z
    !(all i p).occurs j && !(all i p).occurs z &&
    p.allowed i z && t.allowed z j && decide (t.change z j = q) &&
    check n (p.change i z) t
  | _+1, p, q => decide (p = q)

variable {p q : Formula} {i j z : Nat}

private def same (h : decide (p = q) = true) : Tree (imp p q) :=
  of_decide_eq_true h ▸ (Seq.self (Γ:=[]) p).proof

private def binder (f : (all i p).occurs j = false) (k : (all i p).occurs z = false)
    (a : p.allowed i z = true) (b : (q.change j z).allowed z j = true)
    (e : (q.change j z).change z j = q)
    (d : Tree (imp (p.change i z) (q.change j z))) :
    Tree (imp (all i p) (all j q)) := by
  have h : Seq [all i p] (all i p) := Seq.top
  have r := (Seq.mp.liftTree d).mp (h.inst z a)
  have g := Seq.gen z r (by simp [Fresh,k])
  have y : Seq [all i p] q := e ▸ g.inst j b
  exact (Seq.gen j y (by simp [Fresh,f])).intro.proof

def sound (n : Nat) (p q : Formula) (h : check n p q = true) : Tree (imp p q) := by
  induction n generalizing p q with
  | zero => exact same h
  | succ n ih =>
    cases p <;> cases q <;> try exact same h
    case neg.neg a b =>
      have e : Seq [neg a] (neg b) := Seq.deny
        ((Seq.mp.liftTree (ih b a h)).mp Seq.top) Seq.top.weak
      exact e.intro.proof
    case imp.imp a b c d =>
      have s := Bool.and_eq_true_iff.mp h
      have x : Seq [c,imp a b] a := (Seq.mp.liftTree (ih c a s.1)).mp Seq.top
      have y : Seq [c,imp a b] d :=
        (Seq.mp.liftTree (ih b d s.2)).mp (Seq.top.weak.mp x)
      exact y.intro.intro.proof
    case all.all i a j b =>
      simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact binder (z:=128+n) h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 (ih _ _ h.2)

def convert {Γ : List Formula} (d : Seq Γ p) (h : check 32 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (sound _ _ _ h)).mp d

end LTF.C.Hilbert.Alpha
