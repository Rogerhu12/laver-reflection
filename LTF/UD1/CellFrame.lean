import LTF.UD1.EdgeShift
import LTF.UD1.CellShape

/-! Select a common unit, radix, row offset, address and scale from
one actual strict remainder test. The complete equation need not be
opened yet, and no numerical evaluation of exponentiation is used. -/
namespace LTF.UD1.CellFrame
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (edge)
open GraphForm (unitAt)
open CellShape (radix offset indexAt scale upperRemainder)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def base (u b : Nat) := conj (unitAt u) (edge .plus 70 u b)
def place (a i : Nat) := conj (edge .times 70 120 a) (edge .plus 121 a i)
def values (u b a i p : Nat) :=
  conj (base u b) (conj (place a i) (edge .power b i p))
def frame := values 90 91 92 93 94
def chosen := ex 90 (ex 91 (ex 92 (ex 93 (ex 94 frame))))

private def baseAt : Rule (radix 166 164) (ex 90 (base 90 164)) := by
  let H := radix 166 164
  let B := conj (eq 70 166) (conj (unitAt 167) (edge .plus 166 167 164))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex 90 (base 90 164)) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 167 B,H] B := Seq.top
    have k := Edge.move v.second.second (Edge.flip v.first) (Seq.ax (.refl 167))
      (Seq.ax (.refl 164)) (by unfold Edge.valid LinkUnique.outside; decide)
    apply Edge.exposeName 167 (Seq.pair v.second.first k)
    · simp [base,unitAt,vacuous,succAt,iff,conj,change,
        Edge.shift (i := 90) (by decide) (by decide),GraphMove.replace]
    · simp [base,unitAt,vacuous,succAt,iff,conj,allowed,
        Edge.permit (i := 90) (j := 167) (by decide) (by decide) (by decide)]
  exact d.intro.proof

private def offsetAt : Rule (offset 168 167) (edge .times 70 120 167) := by
  let H := offset 168 167
  let B := conj (eq 70 168) (conj (eq 120 169) (edge .times 168 169 167))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (edge .times 70 120 167) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 169 B,H] B := Seq.top
    exact Edge.move v.second.second (Edge.flip v.first) (Edge.flip v.second.first)
      (Seq.ax (.refl 167)) (by unfold Edge.valid LinkUnique.outside; decide)
  exact d.intro.proof

private def addressAt : Rule (indexAt 166 165) (ex 92 (place 92 165)) := by
  let H := indexAt 166 165
  let B := conj (eq 121 166) (conj (offset 168 167) (edge .plus 166 167 165))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex 92 (place 92 165)) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 167 B,H] B := Seq.top
    have a := (Seq.mp.liftTree offsetAt).mp v.second.first
    have k := Edge.move v.second.second (Edge.flip v.first) (Seq.ax (.refl 167))
      (Seq.ax (.refl 165)) (by unfold Edge.valid LinkUnique.outside; decide)
    apply Edge.exposeName 167 (Seq.pair a k)
    · simp [place,conj,change,Edge.shift (i := 92) (by decide) (by decide),GraphMove.replace]
    · simp [place,conj,allowed,
        Edge.permit (i := 92) (j := 167) (by decide) (by decide) (by decide)]
  exact d.intro.proof

private def holdPower : Rule (values 90 164 92 165 163)
    (ex 94 (values 90 164 92 165 94)) := by
  have h : Seq [values 90 164 92 165 163] (values 90 164 92 165 163) := Seq.top
  have d : Seq [values 90 164 92 165 163] (ex 94 (values 90 164 92 165 94)) := by
    apply Edge.exposeName 163 h
    · simp [values,base,place,unitAt,vacuous,succAt,iff,conj,change,
        Edge.shift (i := 94) (by decide) (by decide),GraphMove.replace]
    · simp [values,base,place,unitAt,vacuous,succAt,iff,conj,allowed,
        Edge.permit (i := 94) (j := 163) (by decide) (by decide) (by decide)]
  exact d.intro.proof

private def holdIndex : Rule (ex 94 (values 90 164 92 165 94))
    (ex 93 (ex 94 (values 90 164 92 93 94))) := by
  let H := ex 94 (values 90 164 92 165 94)
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex 93 (ex 94 (values 90 164 92 93 94))) := by
    apply Edge.exposeName 165 h
    · simp [H,ex,values,base,place,unitAt,vacuous,succAt,iff,conj,change,
        Edge.shift (i := 93) (by decide) (by decide),GraphMove.replace]
    · simp [values,base,place,unitAt,vacuous,succAt,iff,ex,conj,allowed,
        Edge.permit (i := 93) (j := 165) (by decide) (by decide) (by decide)]
  exact d.intro.proof

private def gather : Rule (values 90 164 92 165 163) chosen := by
  let H := values 90 164 92 165 163
  have h : Seq [H] H := Seq.top
  have t := Seq.witness 92 ((Seq.mp.liftTree (cut holdPower holdIndex)).mp h)
  have d : Seq [H] (ex 91 (ex 92 (ex 93 (ex 94 frame)))) := by
    apply Edge.exposeName 164 t
    · simp [frame,ex,values,base,place,unitAt,vacuous,succAt,iff,conj,change,
        Edge.shift (i := 91) (by decide) (by decide),GraphMove.replace]
    · simp [frame,values,base,place,unitAt,vacuous,succAt,iff,ex,conj,allowed,
        Edge.permit (i := 91) (j := 164) (by decide) (by decide) (by decide)]
  exact (Seq.witness 90 d).intro.proof

private def scaleAt : Rule (scale 164 163) chosen := by
  let H := scale 164 163
  let B := conj (radix 166 164) (conj (indexAt 166 165) (edge .power 164 165 163))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] chosen := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 165 B,H] B := Seq.top
    have b := (Seq.mp.liftTree baseAt).mp v.first
    have a := (Seq.mp.liftTree addressAt).mp v.second.first
    apply Seq.obtainEx b _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx a.weak _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree gather).mp
      (Seq.pair Seq.top.weak (Seq.pair Seq.top v.second.second.weak.weak))
  exact d.intro.proof

def select : Rule upperRemainder chosen := by
  let H := upperRemainder
  let B := conj (eq 161 162) (conj (scale 164 163) (mem 162 163))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] chosen := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 163 B,H] B := Seq.top
    exact (Seq.mp.liftTree scaleAt).mp v.second.first
  exact d.intro.proof

#print axioms select

end LTF.UD1.CellFrame
