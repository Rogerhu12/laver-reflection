import LTF.C.PointCut
import LTF.C.FixedMotion

/-! Derive the ordered prefix and the two right-power clauses from
the actual embedding and sequence of the fixed unary formula. -/
namespace LTF.C.Hilbert.PointSequence
open Formula OpenB LTF

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def matrix := conj StrictTail.chain PointCut.facts
def vars := [33,34,36,53,27,51]
def witnesses := Height.block vars matrix
def terminal := all 30 (all 31 (imp (StrictTail.natural 30)
  (imp (succAt 30 31) (imp (succAt 31 0) witnesses))))
def facts := conj PointCut.order terminal

private def law : Tree (imp tailPremise ChainTail.laws) := by
  have h : Seq [tailPremise] tailPremise := Seq.top
  have s : Seq [tailPremise] ChainTail.single := Alpha.convert h.second.first.first.second (by decide +kernel)
  have r : Seq [tailPremise] ChainTail.ranged := Alpha.convert h.second.first.second (by decide +kernel)
  have t := (Seq.mp.liftTree (Alpha.sound 64 iteration ChainTail.iteration
    (by decide +kernel))).mp h.second.second
  exact (Seq.pair h.first (Seq.pair s (Seq.pair r t))).intro.proof

private def source := conj natArg (conj tailPremise low)

private def order : Tree (imp source (imp Growth.conclusion PointCut.order)) := by
  let Γ := [Growth.conclusion, source]
  have h : Seq Γ source := Seq.top.weak
  have n : Seq Γ Statement.inductiveAtZero := Alpha.convert h.first (by decide +kernel)
  have o : Seq Γ AllEarlier.ordinals := Alpha.convert h.second.second.first.second.first (by decide +kernel)
  have l := (Seq.mp.liftTree law).mp h.second.first
  have t := (Seq.mp.liftTree NatTrans.derive).mp n
  have p := ((Seq.mp.liftTree Predecessor.derive).mp t).mp l
  have u := (((Seq.mp.liftTree AllEarlier.neighbors).mp p).mp l.second.second.first).mp Seq.top
  have a := (Seq.mp.liftTree AllEarlier.derive).mp
    (Seq.pair u (Seq.pair l.second.first (Seq.pair l.second.second.first o)))
  have r : Seq Γ (imp Statement.inductiveAtZero (all 5 (imp (succAt 0 5)
      (StrictTail.natural 5)))) := (Seq.mp.liftTree Induction.natStep).inst 0 (by decide)
  have k : Seq Γ (imp (succAt 0 6) (StrictTail.natural 6)) := (r.mp n).inst 6 (by decide)
  have w : Seq Γ (imp (StrictTail.natural 6) (transitive 6)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 6 (by decide)
  exact (Seq.pair (w.mp (k.mp l.first)) (Seq.pair p a)).intro.intro.proof

private def retain : Tree (imp StrictTail.chain (imp PointCut.result witnesses)) := by
  let Γ := [PointCut.result,StrictTail.chain]
  have w : Seq Γ witnesses := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
    let Δ := PointCut.facts :: ex 51 PointCut.facts :: ex 27 (ex 51 PointCut.facts) :: Γ
    have h : Seq Δ matrix := Seq.pair Seq.top.weak.weak.weak.weak Seq.top
    exact Seq.witness 33 (Seq.witness 34 (Seq.witness 36 (Seq.witness 53
      (Seq.witness 27 (Seq.witness 51 h)))))
  exact w.intro.intro.proof

private def attach : Tree (imp PointCut.order (imp (succAt 0 6)
    (imp PointCut.guards (imp StrictTail.chain witnesses)))) := by
  let Γ := [StrictTail.chain,PointCut.guards,succAt 0 6,PointCut.order]
  have h : Seq Γ PointCut.input := Seq.pair Seq.top.weak.weak.weak
    (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))
  have r := (Seq.mp.liftTree PointCut.derive).mp h
  exact (((Seq.mp.liftTree retain).mp Seq.top).mp r).intro.intro.intro.intro.proof

def transfer : Tree (imp PointCut.order (imp (succAt 0 6) (imp StrictTail.result terminal))) := by
  let Γ := [succAt 31 0,succAt 30 31,StrictTail.natural 30,StrictTail.result,succAt 0 6,PointCut.order]
  have t : Seq Γ StrictTail.result := Seq.top.weak.weak.weak
  have o : Seq Γ PointCut.order := Seq.top.weak.weak.weak.weak.weak
  have g : Seq Γ PointCut.guards := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have a := ((t.spec.spec.mp g.first).mp g.second.first).mp g.second.second
  have k := (((Seq.mp.liftTree attach).mp o).mp Seq.top.weak.weak.weak.weak).mp g
  have d : Seq (StrictTail.chain::Γ) witnesses := k.weak.mp Seq.top
  have q := (Height.unpack [33,34,36] d (by decide +kernel)).intro.mp a
  have s := Seq.gen 31 q.intro.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 30 s (fresh (by decide +kernel))).intro.intro.intro.proof

def collect : Seq context facts := by
  have a : Seq context natArg := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have b : Seq context low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have c : Seq context sequenceDomain := Seq.top.weak.weak.weak.weak.weak
  have t : Seq context tailPremise := Seq.pair c (Seq.pair Seq.top.weak.weak.weak.weak Seq.top.weak.weak.weak)
  have z := FixedMotion.collect.second.first
  have u := ((Seq.mp.liftTree order).mp (Seq.pair a (Seq.pair t b))).mp z.first
  exact Seq.pair u ((((Seq.mp.liftTree transfer).mp u).mp c).mp z.second)

def universalize {p : Formula} (d : Tree p) : (n : Nat) → Tree (block p n)
  | 0 => d
  | n+1 => Tree.generalize n (universalize d n)

def data : Tree (universal facts) := universalize collect.proof 10
def checkedFacts : Checked (universal facts) := compile data

theorem dataPrf : B.Prf .zf (code data) (toB (universal facts)).code = true := checked data

#check checkedFacts
#print axioms checkedFacts
#check dataPrf
#print axioms dataPrf
end LTF.C.Hilbert.PointSequence
