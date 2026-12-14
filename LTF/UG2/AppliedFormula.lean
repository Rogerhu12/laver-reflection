import LTF.UG2.FrameTuple
import LTF.C.FastAlpha
import LTF.UG2.FixedFormula

/-! Specialize the fixed-formula rule to the actual restricted graph.
The four independently chosen parameters may coincide. -/
namespace LTF.UG2.AppliedFormula
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D)
open Descent (edge)
open FixedFormula (params result uses slots)
open Sat (legal)

set_option maxRecDepth 16384

def allowedNames : Formula → Bool
  | .eq i j | .mem i j => decide (i ∈ Alphabet.names) && decide (j ∈ Alphabet.names)
  | .neg p => allowedNames p
  | .imp p q => allowedNames p && allowedNames q
  | .all i p => decide (i ∈ Alphabet.names) && allowedNames p

theorem checkedNames (p : Formula) (h : allowedNames p = true) : legal p := by
  induction p with
  | eq i j | mem i j =>
    have k := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true k.1,of_decide_eq_true k.2⟩
  | neg p ih => exact ih h
  | imp p q ih jh =>
    have k := Bool.and_eq_true_iff.mp h
    exact ⟨ih k.1,jh k.2⟩
  | all i p ih =>
    have k := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true k.1,ih k.2⟩

def freeNames (p : Formula) := (Bindings.support p).all (fun i => decide (i ∈ slots))
theorem checkedFree (p : Formula) (h : freeNames p = true) : uses p :=
  fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)

def data := conj (edge 73 610 710) (conj (edge 73 611 711)
  (conj (edge 73 612 712) (edge 73 613 713)))
def shift (p : Formula) := ((p.change 5 73).change 3 D).change 4 107

def entry : Rule (valid 73 106) (imp data (shift params)) := by
  have h := Seq.mp.liftTree (Δ := []) (.generalize 610 (.generalize 611
    (.generalize 612 (.generalize 613 (.generalize 510 (.generalize 511
      (.generalize 512 (.generalize 513 FrameTuple.graph))))))))
  have u := (((h.inst 710 (by decide +kernel)).inst 711 (by decide +kernel)).inst 712
    (by decide +kernel)).inst 713 (by decide +kernel)
  exact ((((u.inst 610 (by decide +kernel)).inst 611 (by decide +kernel)).inst 612
    (by decide +kernel)).inst 613 (by decide +kernel)).proof

def ok (p : Formula) :=
  let z := imp OpenB.elementary (imp params (result p))
  (all 3 (all 4 z)).allowed 5 73 && (all 4 (z.change 5 73)).allowed 3 D &&
    ((z.change 5 73).change 3 D).allowed 4 107

def applied (p : Formula) (l : allowedNames p = true) (k : freeNames p = true)
    (h : ok p = true) : Rule (valid 73 106) (imp data (shift (result p))) := by
  have a := Bool.and_eq_true_iff.mp h
  have b := Bool.and_eq_true_iff.mp a.1
  let z := imp OpenB.elementary (imp params (result p))
  have f : Seq [] (all 5 (all 3 (all 4 z))) :=
    ⟨.generalize 5 (.generalize 3 (.generalize 4
      (FixedFormula.transfer p (checkedNames p l) (checkedFree p k))))⟩
  have d : Seq [] (imp (shift OpenB.elementary) (imp (shift params) (shift (result p)))) :=
    ((f.inst 73 b.1).inst D b.2).inst 107 a.2
  have t : Seq [valid 73 106] (shift OpenB.elementary) := ⟨FrameTuple.elementary⟩
  have r : Seq [valid 73 106] (imp data (shift params)) := ⟨entry⟩
  exact (((Seq.mp.liftTree d.proof).mp t).weak.mp (r.weak.mp Seq.top)).intro.intro.proof

def raised (p : Formula) (l : allowedNames p = true) (k : freeNames p = true)
    (h : ok p = true) : Seq []
    (all 610 (all 611 (all 612 (all 613 (all 710 (all 711 (all 712 (all 713
      (imp (valid 73 106) (imp data (shift (result p)))))))))))) :=
  ⟨.generalize 610 (.generalize 611 (.generalize 612 (.generalize 613
    (.generalize 710 (.generalize 711 (.generalize 712 (.generalize 713
      (applied p l k h))))))))⟩

def rename {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (ok : FastAlpha.agrees (max p.bound q.bound) p q) : Seq Γ q :=
  (Seq.mp.liftTree (FastAlpha.convert (max p.bound q.bound) p q ok)).mp d

end LTF.UG2.AppliedFormula
