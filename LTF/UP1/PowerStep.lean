import LTF.UP1.Multiply
import LTF.UP1.Add
import LTF.UP1.Classify

/-!
# Doubling the value of the translated power graph

The final step of the longer graph is the multiplication derived from
the given addition graph. The same base, including its numeral test,
is used on both sides.
-/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural state)
open OpenB (read)
open EntryCanon (query)

namespace PowerStep

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 112 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

private def p := neg (all 0 (imp (vacuous 0) (neg (succAt 0 162))))
private def r := read (B.ArithGraph.multiplication (163 : Fin 165) 158 164)
private def two := read (B.ArithGraph.numeral 2 (158 : Fin 160))
private def product := read (B.ArithGraph.multiplication (113 : Fin 165) 158 111)
private def pow (i z : Fin 160) := read (B.ArithGraph.exponentiation (158 : Fin 160) i z)

private def leftEntry := read (B.ArithGraph.entry (160 : Fin 164) 161 163)
private def rightEntry := read (B.ArithGraph.entry (160 : Fin 165) 162 164)
private def rawSteps (i : Nat) := all 161 (imp (mem 161 i) (all 162 (imp (succAt 161 162)
  (all 163 (imp leftEntry (all 164 (imp rightEntry r)))))))
private def matrix (i z : Fin 161) := conj (read (B.ArithGraph.pairsOnly (160 : Fin 161) i))
  (conj (read (B.ArithGraph.totalSingle (160 : Fin 161) i)) (conj
    (read (B.ArithGraph.starts (fun _ a => B.ArithGraph.numeral 1 a) (158 : Fin 161) 160))
    (conj (rawSteps i.val) (read (B.ArithGraph.entry (160 : Fin 161) i z)))))

private def opening : Rule (rawSteps 156) (Append.steps r 160 156) := by
  let Γ := [query 160 162 164,query 160 161 163,succAt 161 162,mem 161 156,rawSteps 156]
  have h : Seq Γ (rawSteps 156) := Seq.top.weak.weak.weak.weak
  have a : Seq Γ leftEntry :=
    convert (Seq.top.weak : Seq Γ (query 160 161 163)) (by decide +kernel)
  have b : Seq Γ rightEntry :=
    convert (Seq.top : Seq Γ (query 160 162 164)) (by decide +kernel)
  have t := (h.spec.mp Seq.top.weak.weak.weak).spec.mp Seq.top.weak.weak
  have w := Seq.gen 164 ((t.spec.mp a).spec.mp b).intro (fresh (by decide +kernel))
  have x := Seq.gen 163 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 162 x.intro (fresh (by decide +kernel))
  exact (Seq.gen 161 y.intro (fresh (by decide +kernel))).intro.proof

private def closing : Rule (Append.steps r 160 155) (rawSteps 155) := by
  let Γ := [rightEntry,leftEntry,succAt 161 162,mem 161 155,Append.steps r 160 155]
  have h : Seq Γ (Append.steps r 160 155) := Seq.top.weak.weak.weak.weak
  have a : Seq Γ (query 160 161 163) := convert (Seq.top.weak : Seq Γ leftEntry) (by decide +kernel)
  have b : Seq Γ (query 160 162 164) := convert (Seq.top : Seq Γ rightEntry) (by decide +kernel)
  have t := (h.spec.mp Seq.top.weak.weak.weak).spec.mp Seq.top.weak.weak
  have w := Seq.gen 164 ((t.spec.mp a).spec.mp b).intro (fresh (by decide +kernel))
  have x := Seq.gen 163 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 162 x.intro (fresh (by decide +kernel))
  exact (Seq.gen 161 y.intro (fresh (by decide +kernel))).intro.proof

private def unpack : Rule (matrix 156 113) (state p r 160 156 113) := by
  let a := matrix 156 113
  have h : Seq [a] a := Seq.top
  have g : Seq [a] (Append.graph 160 156) :=
    Seq.pair (convert h.first (by decide +kernel)) (convert h.second.first (by decide +kernel))
  have b : Seq [a] (Append.starts p 160) := convert h.second.second.first (by decide +kernel)
  have t := (Seq.mp.liftTree opening).mp h.second.second.second.first
  have z : Seq [a] (query 160 156 113) := convert h.second.second.second.second (by decide +kernel)
  exact (Seq.pair g (Seq.pair b (Seq.pair t z))).intro.proof

private def pack : Rule (state p r 160 155 111) (matrix 155 111) := by
  let a := state p r 160 155 111
  have h : Seq [a] a := Seq.top
  have t := (Seq.mp.liftTree closing).mp h.second.second.first
  have w : Seq [a] (matrix 155 111) :=
    Seq.pair (convert h.first.first (by decide +kernel)) (Seq.pair (convert h.first.second (by decide +kernel))
      (Seq.pair (convert h.second.first (by decide +kernel))
        (Seq.pair t (convert h.second.second.second (by decide +kernel)))))
  exact w.intro.proof

private theorem nameInput : (neg (state p r 60 156 113)).change 60 160 =
    neg (state p r 160 156 113) := by decide +kernel

private theorem nameOutput : (neg (state p r 160 155 111)).change 160 65 =
    neg (state p r 65 155 111) := by decide +kernel

private def atSixty : Rule (ex 160 (state p r 160 156 113))
    (ex 60 (state p r 60 156 113)) := by
  let a := all 60 (neg (state p r 60 156 113))
  let Γ := [a,ex 160 (state p r 160 156 113)]
  have h : Seq Γ a := Seq.top
  have u := h.inst 160 (by decide +kernel)
  rw [nameInput] at u
  exact (Seq.deny (Seq.gen 160 u (fresh (by decide +kernel))) Seq.top.weak).intro.proof

private def atGraph : Rule (ex 65 (state p r 65 155 111))
    (ex 160 (state p r 160 155 111)) := by
  let a := all 160 (neg (state p r 160 155 111))
  let Γ := [a,ex 65 (state p r 65 155 111)]
  have h : Seq Γ a := Seq.top
  have u := h.inst 65 (by decide +kernel)
  rw [nameOutput] at u
  exact (Seq.deny (Seq.gen 65 u (fresh (by decide +kernel))) Seq.top.weak).intro.proof

private def partialProduct := read (B.ArithGraph.multiplication (113 : Fin 165) 158 164)

private theorem firstSlot : (neg r).change 163 113 = neg partialProduct := by decide +kernel
private theorem lastSlot : (neg partialProduct).change 164 111 = neg product := by decide +kernel

private def lastLink : Rule product (Append.link r) := by
  let Γ := [neg r,eq 164 111,eq 163 113,product]
  have x : Seq Γ (eq 163 113) := Seq.top.weak.weak
  have y : Seq Γ (eq 164 111) := Seq.top.weak
  have n : Seq Γ (neg r) := Seq.top
  have u := eqMove x n (by decide +kernel)
  rw [firstSlot] at u
  have v := eqMove y u (by decide +kernel)
  rw [lastSlot] at v
  have w := Seq.raa (Seq.top.weak.weak.weak : Seq Γ product) v
  have b := Seq.gen 164 w.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 163 b (fresh (by decide +kernel))).intro.proof

private def numeric := conj (natural 156) (conj (succAt 156 155)
  (conj (natural 113) (conj (natural 111) (twice 113 111))))
private def instanceData := conj two (pow 156 113)
private def nextData := conj two (pow 155 111)

private def longer : Rule (conj numeric instanceData) nextData := by
  let a := conj numeric instanceData
  have h : Seq [a] a := Seq.top
  have b : Seq [a] product :=
    (Seq.mp.liftTree Multiply.byTwo).mp (Seq.pair h.second.first h.first.second.second)
  have t := (Seq.mp.liftTree lastLink).mp b
  have d : Seq [a] (ex 160 (matrix 156 113)) := h.second.second.second.second
  have u := (Seq.mp.liftTree (cut (Stage.liftEx 160 unpack) atSixty)).mp d
  have k : Append.Clear p r := by constructor <;> decide
  have v := (Seq.mp.liftTree (Append.append p r k)).mp
    (Seq.pair h.first.first (Seq.pair h.first.second.first
      (Seq.pair h.first.second.second.second.first (Seq.pair t u))))
  have z := (Seq.mp.liftTree (cut atGraph (Stage.liftEx 160 pack))).mp v
  have l : Seq [a] (imp (natural 156) (all 5 (imp (succAt 156 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 156 (by decide +kernel)
  have m : Seq [a] (imp (succAt 156 155) (natural 155)) :=
    (l.mp h.first.first).inst 155 (by decide +kernel)
  have n : Seq [a] (nat 155) := convert (m.mp h.first.second.first) (by decide +kernel)
  have w : Seq [a] (pow 155 111) := Seq.pair h.second.second.first (Seq.pair n z)
  exact (Seq.pair h.second.first w).intro.proof

def step : Rule (conj (conj (natural 156) (conj (succAt 156 155)
    (conj (natural 113) (conj (natural 111) (twice 113 111)))))
    (pow2 156 113)) (pow2 155 111) := by
  let a := conj numeric (pow2 156 113)
  have h : Seq [a] a := Seq.top
  have m : Seq [instanceData,a] nextData :=
    (Seq.mp.liftTree longer).mp (Seq.pair h.first.weak Seq.top)
  exact (Seq.obtainEx h.second (Seq.witness 158 m)
    (fresh (by decide +kernel)) (by decide +kernel)).intro.proof

private def smaller := conj (nat 156) (pow2 156 113)
private def args := conj (natural 113) (conj (natural 111) (twice 113 111))

private theorem nextSlot : (neg (conj (nat 156) (pow2 156 111))).change 156 155 =
    neg (conj (nat 155) (pow2 155 111)) := by decide +kernel

private def successor : Rule (conj smaller args) (dyadic 111) := by
  let a := conj smaller args
  have h : Seq [a] a := Seq.top
  have n : Seq [a] (natural 156) := convert h.first.first (by decide +kernel)
  let t := Tree.generalize 0 Orbit.successorExists
  have b : Seq [a] (imp (natural 156) (ex 5 (succAt 156 5))) :=
    (Seq.mp.liftTree t).inst 156 (by decide +kernel)
  have s : Seq [a] (ex 155 (succAt 156 155)) := convert (b.mp n) (by decide +kernel)
  have k : Seq [a] (imp (natural 156) (all 5 (imp (succAt 156 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 156 (by decide +kernel)
  have l : Seq [a] (imp (succAt 156 155) (natural 155)) := (k.mp n).inst 155 (by decide +kernel)
  let Γ := [succAt 156 155,a]
  have y : Seq Γ (nat 155) := convert (l.weak.mp Seq.top) (by decide +kernel)
  have q : Seq Γ numeric := Seq.pair n.weak (Seq.pair Seq.top h.second.weak)
  have r := (Seq.mp.liftTree step).mp (Seq.pair q h.first.second.weak)
  let f := all 156 (neg (conj (nat 156) (pow2 156 111)))
  have d : Seq Γ (dyadic 111) := by
    apply Seq.deny (Seq.pair y r).weak
    have v := (Seq.top : Seq (f::Γ) f).inst 155 (by decide +kernel)
    rw [nextSlot] at v
    exact v
  exact (Seq.obtainEx s d (fresh (by decide +kernel)) (by decide +kernel)).intro.proof

def double : Rule (conj (natural 113) (conj (natural 111) (twice 113 111)))
    (imp (dyadic 113) (dyadic 111)) := by
  have x : Seq [dyadic 113,args] (dyadic 113) := Seq.top
  have t : Seq [smaller,dyadic 113,args] (dyadic 111) :=
    (Seq.mp.liftTree successor).mp (Seq.pair Seq.top Seq.top.weak.weak)
  exact (Seq.obtainEx x t (fresh (by decide +kernel)) (by decide +kernel)).intro.intro.proof

def doubling : Classify.doubling := by
  let a := conj (nat 111) (conj (nat 113) (conj (pos 113) (twice 113 111)))
  have h : Seq [a] a := Seq.top
  have n : Seq [a] (natural 111) := convert h.first (by decide +kernel)
  have m : Seq [a] (natural 113) := convert h.second.first (by decide +kernel)
  have b := (Seq.mp.liftTree Add.strict).mp h.second.second
  have d := (Seq.mp.liftTree double).mp (Seq.pair m (Seq.pair n h.second.second.second))
  exact (Seq.pair b d).intro.proof

end PowerStep

/-- P05. Both the initial power and the arithmetic induction step are
supplied as closed derivations of the translated graph predicates. -/
def classify : Rule families classified := Classify.fromDoubling PowerStep.doubling

end LTF.UP1
