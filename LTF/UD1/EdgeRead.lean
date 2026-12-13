import LTF.UD1.GraphLink

/-! Specialize all three aliases of an arithmetic observation to
low slot names and recover the original 160-scope B graph. -/
namespace LTF.UD1.Edge
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (Kind edge atScope canonical raw)
open GraphMove (replace)
open OpenB (read)

def low (x y z : Nat) := 8 ≤ x ∧ x < 140 ∧ 8 ≤ y ∧ y < 140 ∧ z < 140
def admissible (k : Kind) (x y z : Nat) :=
  (canonical k 160).allowed 140 x && (atScope k 160 x 141 142).allowed 141 y &&
  (atScope k 160 x y 142).allowed 142 z

private def first {k : Kind} {x y z : Nat} {Γ : List Formula} (d : Seq Γ (edge k x y z))
    (h : low x y z) (s : (canonical k 160).allowed 140 x = true) :
    Seq Γ (all 141 (imp (eq y 141)
      (all 142 (imp (eq z 142) (atScope k 160 x 141 142))))) := by
  unfold low at h
  have a : x ≠ 140 := by omega
  have b : y ≠ 140 := by omega
  have c : z ≠ 140 := by omega
  have e : 141 ≠ x := by omega
  have f : 142 ≠ x := by omega
  have t := d.inst x (by simp [allowed,e,f,s])
  have w : Seq Γ (imp (eq x x) (all 141 (imp (eq y 141)
      (all 142 (imp (eq z 142) (atScope k 160 x 141 142)))))) := by
    simpa [change,canonical,GraphLink.move (m := 160) (i := 140) k
      (by decide) (by decide),replace,a,b,c] using t
  exact w.mp (Seq.ax (.refl x))

private def second {k : Kind} {x y z : Nat} {Γ : List Formula}
    (d : Seq Γ (all 141 (imp (eq y 141)
      (all 142 (imp (eq z 142) (atScope k 160 x 141 142))))))
    (h : low x y z) (s : (atScope k 160 x 141 142).allowed 141 y = true) :
    Seq Γ (all 142 (imp (eq z 142) (atScope k 160 x y 142))) := by
  unfold low at h
  have a : x ≠ 141 := by omega
  have b : y ≠ 141 := by omega
  have c : z ≠ 141 := by omega
  have f : 142 ≠ y := by omega
  have t := d.inst y (by simp [allowed,f,s])
  have w : Seq Γ (imp (eq y y)
      (all 142 (imp (eq z 142) (atScope k 160 x y 142)))) := by
    simpa [change,GraphLink.move (m := 160) (i := 141) k
      (by decide) (by decide),replace,a,b,c] using t
  exact w.mp (Seq.ax (.refl y))

def lower {k : Kind} {x y z : Nat} (h : low x y z) (s : admissible k x y z = true) :
    Rule (edge k x y z) (atScope k 160 x y z) := by
  simp only [admissible,Bool.and_eq_true] at s
  let H := edge k x y z
  have d : Seq [H] H := Seq.top
  have t := second (first d h s.1.1) h s.1.2
  have p := t.inst z (by simp [allowed,s.2])
  unfold low at h
  have a : x ≠ 142 := by omega
  have b : y ≠ 142 := by omega
  have c : z ≠ 142 := by omega
  have w : Seq [H] (imp (eq z z) (atScope k 160 x y z)) := by
    simpa [change,GraphLink.move (m := 160) (i := 142) k
      (by decide) (by decide),replace,a,b,c] using p
  exact (w.mp (Seq.ax (.refl z))).intro.proof

def toGraph (k : Kind) (x y z : Fin 160) (h : low x.val y.val z.val)
    (s : admissible k x.val y.val z.val = true) :
    Rule (edge k x.val y.val z.val) (read (raw k x y z)) := by
  have u := h
  unfold low at u
  rw [GraphLink.literal k x y z (by omega) (by omega)]
  exact lower h s

#print axioms toGraph

end LTF.UD1.Edge
