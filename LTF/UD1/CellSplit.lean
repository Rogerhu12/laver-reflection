import LTF.UD1.CellMatch

/-! Read one full decomposition with the fixed radix and scale.
The two multiplication outputs and the intermediate quotient are
kept as witnesses. The final sum is identified with the original
code at slot 2, not a second choice of the numeral. -/
namespace LTF.UD1.CellSplit
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (edge)
open CellShape (radix scale innerProduct innerSum outerProduct outerSum query)
open CellMatch (given)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def block (b q r z t : Nat) := conj (edge .times b q t) (edge .plus r t z)
def insideAt (x q h t : Nat) := block 91 q x h t
def outsideAt (r h p z : Nat) := block 94 h r z p
def observed (x q r h p t : Nat) := conj (mem x 91) (conj (mem r 94)
  (conj (outsideAt r h p 2) (insideAt x q h t)))
def taken (x q r h p t : Nat) := ex p (ex h (ex t (observed x q r h p t)))

private def product : Rule (conj innerProduct given) (edge .times 91 160 169) := by
  let H := conj innerProduct given
  let B := conj (radix 172 170) (conj (eq 160 171) (edge .times 170 171 169))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (edge .times 91 160 169) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 171 B,H] B := Seq.top
    have p := (Seq.mp.liftTree CellMatch.base170).mp (Seq.pair v.first h.second.weak.weak)
    exact Edge.move v.second.second p (Edge.flip v.second.first) (Seq.ax (.refl 169))
      (by unfold Edge.valid LinkUnique.outside; decide)
  exact d.intro.proof

private def reading (h : Nat) := ex 95 (insideAt 122 160 h 95)

private def inner : Rule (conj innerSum given) (reading 167) := by
  let H := conj innerSum given
  let B := conj (eq 122 168) (conj innerProduct (edge .plus 168 169 167))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (reading 167) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 169 B,H] B := Seq.top
    have p := (Seq.mp.liftTree product).mp (Seq.pair v.second.first h.second.weak.weak)
    have t := Edge.move v.second.second (Edge.flip v.first) (Seq.ax (.refl 169))
      (Seq.ax (.refl 167)) (by unfold Edge.valid LinkUnique.outside; decide)
    apply Edge.exposeName 169 (Seq.pair p t)
    · simp [insideAt,block,conj,change,Edge.shift (i := 95) (by decide) (by decide),
        GraphMove.replace]
    · simp [insideAt,block,conj,allowed,
        Edge.permit (i := 95) (j := 169) (by decide) (by decide) (by decide)]
  exact d.intro.proof

private def scaled := ex 126 (conj (edge .times 94 126 165) (reading 126))

private def scaleBy : Rule (conj outerProduct given) scaled := by
  let H := conj outerProduct given
  let B := conj (scale 168 166) (conj innerSum (edge .times 166 167 165))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] scaled := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 167 B,H] B := Seq.top
    have p := (Seq.mp.liftTree CellMatch.power166).mp (Seq.pair v.first h.second.weak.weak)
    have t := Edge.move v.second.second p (Seq.ax (.refl 167))
      (Seq.ax (.refl 165)) (by unfold Edge.valid LinkUnique.outside; decide)
    have u := (Seq.mp.liftTree inner).mp (Seq.pair v.second.first h.second.weak.weak)
    apply Edge.exposeName 167 (Seq.pair t u)
    · simp [reading,insideAt,block,ex,conj,change,
        Edge.shift (i := 126) (by decide) (by decide),GraphMove.replace]
    · simp [reading,insideAt,block,ex,conj,allowed,
        Edge.permit (i := 126) (j := 167) (by decide) (by decide) (by decide)]
  exact d.intro.proof

private def finalAt (p z : Nat) := conj (outsideAt 161 126 p z) (reading 126)
private def sumAt (z : Nat) := ex 96 (ex 126 (finalAt 96 z))

private def addRest : Rule (conj outerSum given) (sumAt 163) := by
  let H := conj outerSum given
  let B := conj (eq 161 164) (conj outerProduct (edge .plus 164 165 163))
  let R := conj (edge .times 94 126 165) (reading 126)
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (sumAt 163) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 165 B,H] B := Seq.top
    have p := (Seq.mp.liftTree scaleBy).mp (Seq.pair v.second.first h.second.weak.weak)
    have t := Edge.move v.second.second (Edge.flip v.first) (Seq.ax (.refl 165))
      (Seq.ax (.refl 163)) (by unfold Edge.valid LinkUnique.outside; decide)
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    have u : Seq [R,B,ex 165 B,H] R := Seq.top
    have y : Seq [R,B,ex 165 B,H] (finalAt 165 163) :=
      Seq.pair (Seq.pair u.first t.weak) u.second
    apply Edge.exposeName 165 (Seq.witness 126 y)
    · simp [finalAt,reading,insideAt,outsideAt,block,ex,conj,change,
        Edge.shift (i := 96) (by decide) (by decide),GraphMove.replace]
    · simp [finalAt,reading,insideAt,outsideAt,block,ex,conj,allowed,
        Edge.permit (i := 96) (j := 165) (by decide) (by decide) (by decide)]
  exact d.intro.proof

private def pin : Rule (conj (eq 163 2) (sumAt 163)) (sumAt 2) := by
  let H := conj (eq 163 2) (sumAt 163)
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (sumAt 2) := by
    apply Seq.obtainEx h.second _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [finalAt 96 163,ex 126 (finalAt 96 163),H]
    have v : Seq Γ (finalAt 96 163) := Seq.top
    have t := Edge.move v.first.second (Seq.ax (.refl 161)) (Seq.ax (.refl 96))
      h.first.weak.weak (by unfold Edge.valid LinkUnique.outside; decide)
    exact Seq.witness 96 (Seq.witness 126 (Seq.pair (Seq.pair v.first.first t) v.second))
  exact d.intro.proof

def equation : Rule (conj CellShape.identity given) (sumAt 2) := by
  let H := conj CellShape.identity given
  let B := conj (eq 2 162) (conj outerSum (eq 162 163))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (sumAt 2) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 163 B,H] B := Seq.top
    have p := (Seq.mp.liftTree addRest).mp (Seq.pair v.second.first h.second.weak.weak)
    have t := Edge.flip (Edge.chain v.first v.second.second)
    exact (Seq.mp.liftTree pin).mp (Seq.pair t p)
  exact d.intro.proof

def first := taken 122 160 161 126 96 95

private def bounds := conj (mem 122 91) (mem 161 94)
private def collect : Rule (conj (sumAt 2) bounds) first := by
  let H := conj (sumAt 2) bounds
  have h : Seq [H] H := Seq.top
  have d : Seq [H] first := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [finalAt 96 2,ex 126 (finalAt 96 2),H]
    have v : Seq Γ (finalAt 96 2) := Seq.top
    apply Seq.obtainEx v.second _ (fresh (by decide)) (by decide)
    have b : Seq (insideAt 122 160 126 95::Γ) bounds := h.second.weak.weak.weak
    exact Seq.witness 96 (Seq.witness 126 (Seq.witness 95
      (Seq.pair b.first (Seq.pair b.second (Seq.pair v.first.weak Seq.top)))))
  exact d.intro.proof

def derive : Rule (conj query given) first := by
  let H := conj query given
  have h : Seq [H] H := Seq.top
  have a := (Seq.mp.liftTree CellMatch.digitBound).mp (Seq.pair h.first.first h.second)
  have b := (Seq.mp.liftTree CellMatch.remainderBound).mp (Seq.pair h.first.second.first h.second)
  have e := (Seq.mp.liftTree equation).mp (Seq.pair h.first.second.second h.second)
  exact ((Seq.mp.liftTree collect).mp (Seq.pair e (Seq.pair a b))).intro.proof

#print axioms equation
#print axioms derive

end LTF.UD1.CellSplit
