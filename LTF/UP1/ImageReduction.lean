import LTF.UP1.ImageGraphs

/-! Reuse the full pure-ZF common-column argument in each endomorphism
image. Only the generator and its left-power graph are substituted. The
carrier, multiplication, unit and descent principle stay unchanged. -/
namespace LTF.UP1.ImageReduction
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (I R edge)
open Stage (elt mul g)
open Orbit (Q)
open Right (P L)
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def rebase (p : Formula) := (p.change g 114).change Q 112

structure Names (p : Formula) : Prop where
  gen : p.allowed g 114 = true
  graph : (p.change g 114).allowed Q 112 = true
  zero : (rebase p).occurs 0 = false
  column : (rebase p).occurs R = false
  power : (rebase p).occurs P = false
  row : (rebase p).occurs L = false

private def substitute (p : Formula) (h : Names p) (d : Rule Reduction.data p) :
    Rule (rebase Reduction.data) (rebase p) := by
  let k := Tree.generalize g (Tree.generalize Q d)
  have t : Seq [] (all Q (imp (Reduction.data.change g 114) (p.change g 114))) :=
    (Seq.mp.liftTree k).inst 114 (by
      change (true && (true && p.allowed g 114)) = true
      exact h.gen)
  have s : Seq [] (imp (rebase Reduction.data) (rebase p)) :=
    t.inst 112 (by
      change (true && (p.change g 114).allowed Q 112) = true
      exact h.graph)
  exact s.proof

def input := conj Reduction.data
  (conj (endo 110) (conj (edge 110 g 114) (neg (eq 114 I))))
def withGraph := conj input (Composition.equation 112)

private def core := conj (conj (elt I) (elt 114))
  (conj Stage.total (conj Stage.units Stage.ld))

private def prepared := conj core (conj HeightInduction.inductionOnSets
  (conj ImagePowers.result (conj (ex 1 ImageReturn.positive) (neg (eq 114 I)))))

private def prepare : Rule withGraph prepared := by
  have h : Seq [withGraph] withGraph := Seq.top
  have d := h.first.first
  have e := h.first.second.first
  have v := (Seq.mp.liftTree ImagePowers.derive).mp
    (Seq.pair d (Seq.pair e (Seq.pair h.first.second.second.first h.second)))
  have a : Seq [withGraph] core :=
    Seq.pair (Seq.pair d.second.first.first.first v.first) d.second.first.second
  have b := (Seq.mp.liftTree ImageReturn.derive).mp
    (Seq.pair d.second.second.second.second.first
      (Seq.pair e.second.first (Seq.pair h.second v.second.first)))
  exact (Seq.pair a (Seq.pair d.second.second.first
    (Seq.pair v (Seq.pair b h.first.second.second.second)))).intro.proof

private def allData := [ImageGraphs.row,Stage.column 114,ImageGraphs.seed,vacuous 0,prepared]

private def assemble : Seq allData (rebase Reduction.data) := by
  have l : Seq allData ImageGraphs.row := Seq.top
  have r : Seq allData (Stage.column 114) := Seq.top.weak
  have p : Seq allData ImageGraphs.seed := Seq.top.weak.weak
  have z : Seq allData (vacuous 0) := Seq.top.weak.weak.weak
  have h : Seq allData prepared := Seq.top.weak.weak.weak.weak
  have v := h.second.second.first
  have a := (Seq.mp.liftTree ImageGraphs.atZero).mp (Seq.pair v.second.second.first p)
  have b := (Seq.mp.liftTree ImageGraphs.move).mp (Seq.pair r v.second.second.second)
  have j := (Seq.mp.liftTree ImageGraphs.powers).mp p
  have f := ((Seq.mp.liftTree ImageGraphs.nonzero).mp p).mp h.second.second.second.second
  have n : Seq allData (imp (vacuous 0) Statement.inductiveAtZero) :=
    (Seq.mp.liftTree Induction.natBase).inst 0 (by decide)
  have k := Seq.pair (Seq.pair r (Seq.pair l a)) (Seq.pair v.second.first (Seq.pair b j))
  exact Seq.pair (n.mp z) (Seq.pair h.first
    (Seq.pair h.second.first (Seq.pair k (Seq.pair h.second.second.second.first f))))

def applyGraph (p : Formula) (h : Names p) (d : Rule Reduction.data p) :
    Rule withGraph (rebase p) := by
  have a : Seq [prepared] prepared := Seq.top
  have r := (Seq.mp.liftTree ImageGraphs.column).mp
    (Seq.pair a.first.second.first a.first.first.second)
  have b : Seq allData (rebase p) := (Seq.mp.liftTree (substitute p h d)).mp assemble
  have m : Seq [prepared] (rebase p) := by
    apply Seq.obtainEx (Seq.ax .empty) _ (fresh (by decide)) h.zero
    apply Seq.obtainEx ((Seq.mp.liftTree ImageGraphs.seedExists).mp Seq.top) _
      (fresh (by decide)) h.power
    apply Seq.obtainEx r.weak.weak _ (fresh (by decide)) h.column
    exact Seq.obtainEx (Seq.mp.liftTree ImageGraphs.emptyRow) b (fresh (by decide)) h.row
  exact cut prepare m.intro.proof

def output (p : Formula) := ex 112 (conj (Composition.equation 112) (rebase p))

/-- No injectivity or surjectivity of the endomorphism is required. -/
def transfer (p : Formula) (h : Names p) (d : Rule Reduction.data p) :
    Rule input (output p) := by
  let Γ := [Composition.equation 112,input]
  have a : Seq Γ (Composition.equation 112) := Seq.top
  have u := (Seq.mp.liftTree (applyGraph p h d)).mp (Seq.pair Seq.top.weak a)
  have b : Seq Γ (output p) := Seq.witness 112 (Seq.pair a u)
  exact (Seq.obtainEx (Seq.mp.liftTree Composition.compose) b
    (fresh (by decide)) (by simp [output,ex,occurs])).intro.proof

private def baseTicket : Rule Reduction.data halfTicket :=
  cut (keep First.derive) secondTraversal

/-- Both traversals in the image are tied to one composite graph. -/
def ticket : Rule input (output halfTicket) :=
  transfer halfTicket (by constructor <;> decide) baseTicket

#check applyGraph
#check transfer
#check ticket
#print axioms ticket

end LTF.UP1.ImageReduction
