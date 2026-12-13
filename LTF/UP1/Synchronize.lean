import LTF.UP1.Traversal

/-! The two least hits determine both endpoints of the same addition
graph. All variables, including the induction indices, are ZF slots. -/

namespace LTF.UP1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural)
open Descent (I edge)
open Orbit (Q)

namespace Traversal

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def terminal := [position 1 180,input]

private def identify : Seq terminal (eq 180 14) := by
  have h : Seq terminal input := Seq.top.weak
  have x : Seq terminal (position 1 180) := Seq.top
  have a : Seq terminal (iff (edge Q 180 I) (Half.value 1 I)) :=
    x.second.second.second.inst I (by decide)
  have e := a.second.mp h.second.first.second.second.second.second.first
  have b : Seq terminal (imp (mem 180 14) (neg (edge Q 180 I))) :=
    h.second.first.first.first.second.second.inst 180 (by decide)
  exact x.second.second.first.mp (Seq.deny e.weak (b.weak.mp Seq.top))

def sumAtFirstHit : Rule input (Add.iteration 113 1 14) := by
  have h : Seq [input] input := Seq.top
  have x : Seq terminal (position 1 180) := Seq.top
  have r : Seq terminal (Add.iteration 113 1 14) :=
    eqMove identify x.second.first (by decide)
  exact (Seq.obtainEx ((Seq.mp.liftTree reach).mp h) r
    (fresh (by decide)) (by decide)).intro.proof

private def reshape {p q r : Formula} :
    Rule (ex 65 (conj (conj p q) r)) (ex 65 (conj p (conj q r))) := by
  have h : Seq [conj (conj p q) r] (conj (conj p q) r) := Seq.top
  exact Stage.liftEx 65 (Seq.pair h.first.first (Seq.pair h.first.second h.second)).intro.proof

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 112 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

private def record := conj (natural 113) (Add.iteration 113 113 111)
private def readDouble : Rule record (twice 113 111) := by
  have h : Seq [record] record := Seq.top
  have f := (Seq.mp.liftTree reshape).mp h.second
  have w := Seq.pair h.first (Seq.pair h.first f)
  have d : Seq [record] (twice 113 111) :=
    convert w (by decide)
  exact d.intro.proof

private def finish : Rule input (imp (succAt 14 111) (twice 113 111)) := by
  let Γ := [succAt 14 111,input]
  have h : Seq Γ input := Seq.top.weak
  have n := (Seq.mp.liftTree offset).mp h
  have a : Seq Γ (imp (natural 14) (all 5 (imp (succAt 14 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 14 (by decide)
  have b : Seq Γ (imp (succAt 14 111) (natural 111)) :=
    (a.mp h.second.first.first.first.first).inst 111 (by decide)
  have k := b.mp (Seq.top : Seq Γ (succAt 14 111))
  let t := Tree.generalize 4 (Tree.generalize 5 (Tree.generalize 180
    (Tree.generalize 181 (Tree.generalize 152 Add.advance))))
  have d : Seq Γ (imp (conj (natural 1) (conj (succAt 1 113)
      (conj (natural 111) (conj (succAt 14 111) (Add.iteration 113 1 14)))))
      (Add.iteration 113 113 111)) :=
    (((((Seq.mp.liftTree t).inst 1 (by decide)).inst 113 (by decide)).inst 14
      (by decide)).inst 111 (by decide)).inst 113 (by decide)
  have w := (Seq.mp.liftTree sumAtFirstHit).mp h
  have v := d.mp (Seq.pair h.second.first.first.second.second.first
    (Seq.pair h.second.second (Seq.pair k (Seq.pair Seq.top w))))
  exact ((Seq.mp.liftTree readDouble).mp (Seq.pair n v)).intro.intro.proof

def equation := all 14 (all 1 (all 65 (imp (conj First.ticket Half.output)
  (all 113 (imp (succAt 1 113) (all 111 (imp (succAt 14 111) (twice 113 111))))))))

def synchronize : Rule Reduction.data equation := by
  let Γ := [succAt 1 113,conj First.ticket Half.output,Reduction.data]
  have h : Seq Γ input := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have v := (Seq.mp.liftTree finish).mp h
  have u := Seq.gen 111 v (fresh (by decide))
  have a := Seq.gen 113 u.intro (fresh (by decide))
  have b := Seq.gen 65 a.intro (fresh (by decide))
  have c := Seq.gen 1 b (fresh (by decide))
  exact (Seq.gen 14 c (fresh (by decide))).intro.proof

#check synchronize
#print axioms synchronize
end Traversal
end LTF.UP1
