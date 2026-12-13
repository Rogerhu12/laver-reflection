import LTF.UD1.MulGap
import LTF.UD1.BlockBound

/-! Lexicographic strict order for two decompositions r+b*q.
The first branch compares quotients. At equal quotients the two
products coincide and comparison reduces to the remainders. -/
namespace LTF.UD1.BlockOrder
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open AddBlocks (add)

private def sums (a b m x y : Fin 165) := conj (add a m x) (add b m y)
private def strictAt (a b x y : Nat) := imp (mem a b) (mem x y)

private def plus : Rule (sums 162 158 140 150 149) (strictAt 162 158 150 149) := by
  let H := sums 162 158 140 150 149
  have h : Seq [H] H := Seq.top
  exact ((Seq.mp.liftTree AddMono.derive).mp h).second.first.intro.proof

private def step0 : Rule (sums 139 158 140 150 149) (strictAt 139 158 150 149) := by
  have t : Seq [] (imp (sums 139 158 140 150 149) (strictAt 139 158 150 149)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 162 plus)) 139 (by decide +kernel) (by decide +kernel)
  exact t.proof

private def step1 : Rule (sums 139 138 140 150 149) (strictAt 139 138 150 149) := by
  have t : Seq [] (imp (sums 139 138 140 150 149) (strictAt 139 138 150 149)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 158 step0)) 138 (by decide +kernel) (by decide +kernel)
  exact t.proof

private def step2 : Rule (sums 139 138 143 150 149) (strictAt 139 138 150 149) := by
  have t : Seq [] (imp (sums 139 138 143 150 149) (strictAt 139 138 150 149)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 140 step1)) 143 (by decide +kernel) (by decide +kernel)
  exact t.proof

private def step3 : Rule (sums 139 138 143 151 149) (strictAt 139 138 151 149) := by
  have t : Seq [] (imp (sums 139 138 143 151 149) (strictAt 139 138 151 149)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 150 step2)) 151 (by decide +kernel) (by decide +kernel)
  exact t.proof

private def step4 : Rule (sums 139 138 143 151 152) (strictAt 139 138 151 152) := by
  have t : Seq [] (imp (sums 139 138 143 151 152) (strictAt 139 138 151 152)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 149 step3)) 152 (by decide +kernel) (by decide +kernel)
  exact t.proof

def leftBlock := conj (mem 139 140) (conj MulCompare.shortGraph (add 139 143 151))
def rightBlock := conj (mem 138 140) (conj MulOrder.graph (add 138 142 152))
def inputs := conj addLaw (conj leftBlock rightBlock)

def quotients : Rule inputs (imp (mem 145 141) (mem 151 152)) := by
  let Γ := [mem 145 141,inputs]
  have h : Seq Γ inputs := Seq.top.weak
  have x := h.second.first
  have y := h.second.second
  have s : Seq Γ MulGap.situation := Seq.pair h.first (Seq.pair x.first
    (Seq.pair Seq.top (Seq.pair x.second.first (Seq.pair y.second.first x.second.second))))
  have b := (Seq.mp.liftTree MulGap.derive).mp s
  exact ((Seq.mp.liftTree BlockBound.derive).mp (Seq.pair b y.second.second)).intro.intro.proof

def remainders : Rule inputs (imp (eq 145 141) (imp (mem 139 138) (mem 151 152))) := by
  let Γ := [eq 145 141,inputs]
  have h : Seq Γ inputs := Seq.top.weak
  have x := h.second.first
  have y := h.second.second
  have c : Seq Γ MulCompare.equalIndices :=
    Seq.pair Seq.top (Seq.pair x.second.first y.second.first)
  have e := (Seq.mp.liftTree MulCompare.equalProduct).mp c
  have z : Seq Γ (add 138 143 152) :=
    Inst.substitute e y.second.second (by decide +kernel) (by decide +kernel)
  exact ((Seq.mp.liftTree step4).mp (Seq.pair x.second.second z)).intro.intro.proof

def exclusions (q q' r r' : Nat) :=
  conj (neg (mem q q')) (imp (eq q q') (neg (mem r r')))

def sameValue : Rule (conj inputs (eq 151 152)) (exclusions 145 141 139 138) := by
  let H := conj inputs (eq 151 152)
  have h : Seq [H] H := Seq.top
  have n : Seq [H] (neg (mem 151 152)) :=
    Seq.deny h.second.weak ((Seq.mp.liftTree BlockBound.distinct).mp Seq.top)
  have a := (Seq.mp.liftTree quotients).mp h.first
  have b := (Seq.mp.liftTree remainders).mp h.first
  have x : Seq [H] (neg (mem 145 141)) := Seq.deny (a.weak.mp Seq.top) n.weak
  have y : Seq [H] (imp (eq 145 141) (neg (mem 139 138))) :=
    Seq.intro (Seq.deny ((b.weak.mp Seq.top).weak.mp Seq.top) n.weak.weak)
  exact (Seq.pair x y).intro.proof

#print axioms quotients
#print axioms remainders
#print axioms sameValue

end LTF.UD1.BlockOrder
