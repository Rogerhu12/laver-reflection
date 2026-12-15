import LTF.TOPJOIN.Signs

/-! Implication and universal quantification on a fixed source.
The signed table and the code bound are unchanged. -/
namespace LTF.TOP3.Command.Pinned
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X n m i j k q p r d v a b : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {e : Edit P} {atom : M → M → Prop} {w u z : Pinned L P}

variable (g : Good L e atom v d)
include g

theorem implication (hd : lt d H) (hc : lt (arrow a b) d) :
    Arrow (signs L P v hd a) (signs L P v hd b) (signs L P v hd (arrow a b)) := by
  have ha := lt_trans (Height.left a b) hc
  have hb := lt_trans (Height.right a b) hc
  have hr := aboveBoth hd hc
  let A := (hull L P (le_of_lt (affordable hd ha)) (Pos v a)).weaken (leftRank a b)
  let B := (hull L P (le_of_lt (affordable hd hb)) (Pos v b)).deny.weaken (rightRank a b)
  have m := (g.pairRep hd ha hb (le_of_lt hr)).deny (succ_le_of_lt hr)
  have p := (g.rep hd hc).change
    (V := Denied L P (S (bothRank a b)) (fun z => Pos v a z ∧ Neg v b z)) (by
      rintro _ ⟨_,_,_,rfl,f⟩
      rw [g.atArrow hc f,depthImp,bothRank])
  change Reject ((pull (tests L P v hd a).pos).both (pull (tests L P v hd b).neg))
    (pull (tests L P v hd (arrow a b)).pos)
  rw [testPos _ _ _ _ ha,testNeg _ _ _ _ hb,testPos _ _ _ _ hc,
    p.test_eq m (le_of_lt (affordable hd hc)) (succ_le_of_lt hr)]
  exact reject (A.both B) L hr

theorem universal (hd : lt d H) (hc : lt (quant i a) d) :
    ∃ K, Universal (Test.top (frame L P)) (alter e i)
      (signs L P v hd a) (signs L P v hd (quant i a)) K := by
  have ha := lt_trans (Height.sub i a) hc
  have hr : lt (S (depth a)) H := by
    have t := affordable hd hc
    rw [depthAll] at t
    exact lt_trans (lt_succ_self _) t
  let A := (hull L P (le_of_lt (affordable hd ha)) (Pos v a)).deny
  have m := ((g.repNeg hd ha).project e i).deny (succ_le_of_lt hr)
  have p := (g.rep hd hc).change
    (V := Denied L P (S (S (depth a))) (Projected L e (S (depth a)) i (Neg v a))) (by
      rintro _ ⟨_,_,_,rfl,f⟩
      rw [g.atQuant hc f,depthAll])
  refine ⟨pull ((e.counter i A).test L (le_of_lt hr)),?_,?_⟩
  · change Reject _ (pull (tests L P v hd (quant i a)).pos)
    rw [testPos _ _ _ _ hc,p.test_eq m (le_of_lt (affordable hd hc)) (succ_le_of_lt hr)]
    exact reject (e.counter i A) L hr
  intro w _
  change _ ↔ ∃ u, alter e i w u ∧ Test.top (frame L P) u ∧ pull (tests L P v hd a).neg u
  rw [testNeg _ _ _ _ ha]
  exact project e i A L (le_of_lt hr) w

theorem logic (hd : lt d H)
    (raw : Logic d (Test.top (Point.frame L P)) (tests L P v hd) e.under) :
    Logic d (Test.top (frame L P)) (signs L P v hd) (alter e) where
  expressed := by
    have f : Valid (Test.top (frame L P)) (signs L P v hd) =
        Valid (Test.top (Point.frame L P)) (tests L P v hd) :=
      funext fun n => funext fun a => propext (valid hd v a n)
    rw [f]
    exact raw.expressed
  imp := fun {_ _} h => implication g hd h
  flip := by
    intro a h
    exact congrArg (pull (L := L) (P := P)) (raw.flip h)
  self := fun {_} h {w} _ => raw.self h (w := w.point) trivial
  change := fun _ => changes _ _
  all := fun {_ _} h => universal g hd h

#print axioms logic
end LTF.TOP3.Command.Pinned
