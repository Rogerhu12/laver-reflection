import LTF.UD1.EdgeRead
import LTF.UD1.CellSplit

/-! The D08 update reuses the old remainder unchanged. Name the
old quotient by 110 and the old remainder by 129. Read the arithmetic
observations obtained during D09 back into the original B graphs. -/
namespace LTF.UD1.CellRead
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (edge)
open OpenB (read)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def add (x y z : Fin 160) := read (B.ArithGraph.addition x y z)
def mul (x y z : Fin 160) := read (B.ArithGraph.multiplication x y z)
def pow (x y z : Fin 160) := read (B.ArithGraph.exponentiation x y z)

def rawFrame := conj (conj (GraphForm.unitAt 90) (add 70 90 91))
  (conj (conj (mul 70 120 92) (add 121 92 93)) (pow 91 93 94))
def rawPoint := conj (mem 122 91) (conj (mem 129 94)
  (conj (conj (mul 94 126 96) (add 129 96 2))
    (conj (mul 91 110 95) (add 122 95 126))))
def observation := conj rawFrame (conj (inductiveAtZero.change 0 129) rawPoint)
def detail := ex 96 (ex 126 (ex 95 (ex 110 (ex 129 observation))))
def exposed := ex 90 (ex 91 (ex 92 (ex 93 (ex 94 detail))))

private def add91 : Rule (edge .plus 70 90 91) (add 70 90 91) :=
  Edge.toGraph .plus 70 90 91 (by unfold Edge.low; decide) (by decide +kernel)

private def mul92 : Rule (edge .times 70 120 92) (mul 70 120 92) :=
  Edge.toGraph .times 70 120 92 (by unfold Edge.low; decide) (by decide +kernel)

private def add93 : Rule (edge .plus 121 92 93) (add 121 92 93) :=
  Edge.toGraph .plus 121 92 93 (by unfold Edge.low; decide) (by decide +kernel)

private def pow94 : Rule (edge .power 91 93 94) (pow 91 93 94) :=
  Edge.toGraph .power 91 93 94 (by unfold Edge.low; decide) (by decide +kernel)

private def mul96 : Rule (edge .times 94 126 96) (mul 94 126 96) :=
  Edge.toGraph .times 94 126 96 (by unfold Edge.low; decide) (by decide +kernel)

private def add2 : Rule (edge .plus 129 96 2) (add 129 96 2) :=
  Edge.toGraph .plus 129 96 2 (by unfold Edge.low; decide) (by decide +kernel)

private def mul95 : Rule (edge .times 91 110 95) (mul 91 110 95) :=
  Edge.toGraph .times 91 110 95 (by unfold Edge.low; decide) (by decide +kernel)

private def add126 : Rule (edge .plus 122 95 126) (add 122 95 126) :=
  Edge.toGraph .plus 122 95 126 (by unfold Edge.low; decide) (by decide +kernel)

def frame : Rule CellFrame.frame rawFrame := by
  have h : Seq [CellFrame.frame] CellFrame.frame := Seq.top
  have b := (Seq.mp.liftTree add91).mp h.first.second
  have x := (Seq.mp.liftTree mul92).mp h.second.first.first
  have y := (Seq.mp.liftTree add93).mp h.second.first.second
  have z := (Seq.mp.liftTree pow94).mp h.second.second
  exact (Seq.pair (Seq.pair h.first.first b) (Seq.pair (Seq.pair x y) z)).intro.proof

private def initial := CellSplit.observed 122 160 161 126 96 95
private def shifted := CellSplit.observed 122 110 129 126 96 95
private def relabel := conj initial (conj (eq 160 110) (eq 161 129))

private def shift : Rule relabel shifted := by
  have h : Seq [relabel] relabel := Seq.top
  have old := h.first.second
  have r : Seq [relabel] (mem 129 94) := eqMove h.second.second old.first rfl
  have a := old.second.first
  have b := old.second.second
  have z := Edge.move a.second h.second.second (Seq.ax (.refl 96))
    (Seq.ax (.refl 2)) (by unfold Edge.valid LinkUnique.outside; decide)
  have y := Edge.move b.first (Seq.ax (.refl 91)) h.second.first
    (Seq.ax (.refl 95)) (by unfold Edge.valid LinkUnique.outside; decide)
  exact (Seq.pair h.first.first (Seq.pair r
    (Seq.pair (Seq.pair a.first z) (Seq.pair y b.second)))).intro.proof

private def point : Rule shifted (conj (inductiveAtZero.change 0 129) rawPoint) := by
  have h : Seq [shifted] shifted := Seq.top
  have a := h.second.second.first
  have b := h.second.second.second
  have p := (Seq.mp.liftTree mul96).mp a.first
  have q := (Seq.mp.liftTree add2).mp a.second
  have x := (Seq.mp.liftTree mul95).mp b.first
  have y := (Seq.mp.liftTree add126).mp b.second
  have n : Seq [shifted] (inductiveAtZero.change 0 129) := Alpha.convert q.first (by decide)
  have r : Seq [shifted] rawPoint := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair (Seq.pair p q) (Seq.pair x y)))
  exact (Seq.pair n r).intro.proof

private def prepare : Rule (conj initial rawFrame) (ex 110 (ex 129 observation)) := by
  let H := conj initial rawFrame
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex 110 (ex 129 observation)) := by
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 160 110)) _
      (fresh (by decide)) (by simp [ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 161 129)) _
      (fresh (by decide)) (by simp [ex,occurs])
    have v : Seq [eq 161 129,eq 160 110,H] relabel :=
      Seq.pair h.first.weak.weak (Seq.pair Seq.top.weak Seq.top)
    have t := (Seq.mp.liftTree (cut shift point)).mp v
    exact Seq.witness 110 (Seq.witness 129 (Seq.pair h.second.weak.weak t))
  exact d.intro.proof

private def collect : Rule (conj CellSplit.first rawFrame) detail := by
  let H := conj CellSplit.first rawFrame
  have h : Seq [H] H := Seq.top
  have d : Seq [H] detail := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by simp [detail,ex,occurs])
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by simp [detail,ex,occurs])
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by simp [detail,ex,occurs])
    let Γ := [initial,ex 95 initial,ex 126 (ex 95 initial),H]
    have u : Seq Γ (conj initial rawFrame) := Seq.pair Seq.top h.second.weak.weak.weak
    exact Seq.witness 96 (Seq.witness 126 (Seq.witness 95 ((Seq.mp.liftTree prepare).mp u)))
  exact d.intro.proof

private def inputs := conj CellShape.query laws

private def packageAt : Rule (conj CellFrame.frame inputs) exposed := by
  let H := conj CellFrame.frame inputs
  have h : Seq [H] H := Seq.top
  have t : Seq [H] CellMatch.given := Seq.pair h.second.second h.first
  have y := (Seq.mp.liftTree CellSplit.derive).mp (Seq.pair h.second.first t)
  have b := (Seq.mp.liftTree frame).mp h.first
  have r := (Seq.mp.liftTree collect).mp (Seq.pair y b)
  exact (Seq.witness 90 (Seq.witness 91 (Seq.witness 92
    (Seq.witness 93 (Seq.witness 94 r))))).intro.proof

private def unpack : Rule (conj CellFrame.chosen inputs) exposed := by
  apply Edge.bind 90 (by decide +kernel) (by simp [exposed,ex,occurs])
  apply Edge.bind 91 (by decide +kernel) (by simp [exposed,ex,occurs])
  apply Edge.bind 92 (by decide +kernel) (by simp [exposed,ex,occurs])
  apply Edge.bind 93 (by decide +kernel) (by simp [exposed,ex,occurs])
  apply Edge.bind 94 (by decide +kernel) (by simp [exposed,ex,occurs])
  exact packageAt

def derive : Rule (conj (Comparison.facts 122 160 161) laws) exposed := by
  let H := conj (Comparison.facts 122 160 161) laws
  have h : Seq [H] H := Seq.top
  have q := (Seq.mp.liftTree CellShape.derive).mp h.first
  have c := (Seq.mp.liftTree CellFrame.select).mp q.second.first
  exact ((Seq.mp.liftTree unpack).mp (Seq.pair c (Seq.pair q h.second))).intro.proof

#print axioms frame
#print axioms derive

end LTF.UD1.CellRead
