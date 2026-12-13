import LTF.UG1.FixedCore

namespace LTF.UG1.Fixed
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)
open LTF.UG1.Limit (updated off node law fresh witnessAt)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {Γ : List Formula} {p q : Formula} {xs : List Nat}

private def arrArgs (xs : List Nat) (p q : Formula) (v t : Nat) :=
  [law v t 53 (Limit.arr 51 52),all 10 (meaning xs p v t 51 10),
   all 10 (meaning xs q v t 52 10)]
private def negArgs (xs : List Nat) (p : Formula) (v t : Nat) :=
  [law v t 53 (Limit.notAt 51),all 10 (meaning xs p v t 51 10)]

private def arrLaw (v t : Nat) (ok : clear (10::xs) (arrArgs xs p q v t) = true) :
    Seq (arrArgs xs p q v t) (all 10 (meaning xs (imp p q) v t 53 10)) := by
  let Δ := arrArgs xs p q v t
  have a : Seq Δ (law v t 53 (Limit.arr 51 52)) := Seq.top
  have b : Seq Δ (all 10 (meaning xs p v t 51 10)) := Seq.top.weak
  have c : Seq Δ (all 10 (meaning xs q v t 52 10)) := Seq.top.weak.weak
  have r : Seq (row xs v 10::Δ) (row xs v 10) := Seq.top
  have h := a.spec.weak.mp r.first
  have l := (expose xs b.spec).weak.mp r
  have u := (expose xs c.spec).weak.mp r
  have x : Seq (row xs v 10::Δ) (imp (query t 53 10) (imp (Rel p v) (Rel q v))) :=
    Seq.intro (Seq.intro (u.first.weak.weak.mp ((h.first.weak.weak.mp Seq.top.weak).mp
      (l.second.weak.weak.mp Seq.top))))
  have y : Seq (row xs v 10::Δ) (imp (imp (Rel p v) (Rel q v)) (query t 53 10)) := by
    apply Seq.intro
    apply h.second.weak.mp
    apply Seq.intro
    have k : Seq (query t 51 10::imp (Rel p v) (Rel q v)::row xs v 10::Δ)
        (imp (Rel p v) (Rel q v)) := Seq.top.weak
    exact u.second.weak.weak.mp (k.mp (l.first.weak.weak.mp Seq.top))
  exact close (Seq.pair x y).intro (10::xs) ok

private def negLaw (v t : Nat) (ok : clear (10::xs) (negArgs xs p v t) = true) :
    Seq (negArgs xs p v t) (all 10 (meaning xs (neg p) v t 53 10)) := by
  let Δ := negArgs xs p v t
  have a : Seq Δ (law v t 53 (Limit.notAt 51)) := Seq.top
  have b : Seq Δ (all 10 (meaning xs p v t 51 10)) := Seq.top.weak
  have r : Seq (row xs v 10::Δ) (row xs v 10) := Seq.top
  have h := a.spec.weak.mp r.first
  have l := (expose xs b.spec).weak.mp r
  have x : Seq (row xs v 10::Δ) (imp (query t 53 10) (neg (Rel p v))) :=
    Seq.intro (Seq.deny (l.second.weak.weak.mp Seq.top) (h.first.weak.weak.mp Seq.top.weak))
  have y : Seq (row xs v 10::Δ) (imp (neg (Rel p v)) (query t 53 10)) :=
    Seq.intro (h.second.weak.mp (Seq.deny (l.first.weak.weak.mp Seq.top) Seq.top.weak))
  exact close (Seq.pair x y).intro (10::xs) ok

def arrOK (xs : List Nat) (p q : Formula) :=
  toName xs p 51 && toName xs q 52 &&
  clear (10::xs) (arrArgs xs p q 3 8) && clear (10::xs) (arrArgs xs p q 4 9) &&
  clear [52,53] [coded xs p 51] && clear [53] [coded xs q 52] &&
  clear [51,52] [ex 53 (coded xs (imp p q) 53)]

def arrow (a : Code xs p) (b : Code xs q) (ok : arrOK xs p q = true) :
    Code xs (imp p q) := by
  simp only [arrOK,Bool.and_eq_true] at ok
  have l := named a 51 ok.1.1.1.1.1.1
  have r := named b 52 ok.1.1.1.1.1.2
  have h : Seq [fixed] fixed := Seq.top
  have t := h.second.second.second.first.spec.spec
  let W := ex 53 (coded xs (imp p q) 53)
  have d : Seq [fixed] W := by
    have f : Fresh 51 [fixed] := fresh (by decide +kernel)
    have g : Fresh 52 [fixed] := fresh (by decide +kernel)
    have j : Fresh 53 [fixed] := fresh (by decide +kernel)
    have y := ok.1.1.2
    have z := ok.1.2
    have o := ok.2
    simp only [clear,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
      Bool.not_eq_true'] at y z o
    apply Seq.obtainEx (Seq.mp.liftTree l |>.mp h) _ f o.1
    have s : Seq [coded xs p 51,fixed] (coded xs p 51) := Seq.top
    apply Seq.obtainEx ((Seq.mp.liftTree r).mp h.weak) _ (g.cons y.1) o.2
    have u : Seq [coded xs q 52,coded xs p 51,fixed] (coded xs q 52) := Seq.top
    have v := t.weak.weak.mp (Seq.pair s.first.weak u.first)
    apply Seq.obtainEx v _ ((j.cons y.2).cons z) (by simp [W,ex,occurs])
    let Δ := [node 53 (Limit.arr 51 52),coded xs q 52,coded xs p 51,fixed]
    have w : Seq Δ (node 53 (Limit.arr 51 52)) := Seq.top
    have x1 := (arrLaw 3 8 ok.1.1.1.1.2).intro.intro.intro.proof
    have x2 := (arrLaw 4 9 ok.1.1.1.2).intro.intro.intro.proof
    have left := (((Seq.mp.liftTree x1).mp u.second.first.weak).mp s.second.first.weak.weak).mp
      w.second.first
    have right := (((Seq.mp.liftTree x2).mp u.second.second.weak).mp s.second.second.weak.weak).mp
      w.second.second
    exact Seq.witness 53 (Seq.pair w.first (Seq.pair left right))
  exact d.intro.proof

def negOK (xs : List Nat) (p : Formula) :=
  toName xs p 51 && clear (10::xs) (negArgs xs p 3 8) &&
  clear (10::xs) (negArgs xs p 4 9) && !(coded xs p 51).occurs 53 &&
  !(ex 53 (coded xs (neg p) 53)).occurs 51

def negative (a : Code xs p) (ok : negOK xs p = true) : Code xs (neg p) := by
  simp only [negOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have h : Seq [fixed] fixed := Seq.top
  have t := h.second.second.second.second.first.spec
  have d : Seq [fixed] (ex 53 (coded xs (neg p) 53)) := by
    apply Seq.obtainEx ((Seq.mp.liftTree (named a 51 ok.1.1.1.1)).mp h) _
      (fresh (by decide +kernel)) ok.2
    have s : Seq [coded xs p 51,fixed] (coded xs p 51) := Seq.top
    have j : Fresh 53 [fixed] := fresh (by decide +kernel)
    apply Seq.obtainEx (t.weak.mp s.first) _ (j.cons ok.1.2) (by simp [ex,occurs])
    let Δ := [node 53 (Limit.notAt 51),coded xs p 51,fixed]
    have w : Seq Δ (node 53 (Limit.notAt 51)) := Seq.top
    have x1 := (negLaw 3 8 ok.1.1.1.2).intro.intro.proof
    have x2 := (negLaw 4 9 ok.1.1.2).intro.intro.proof
    have left := ((Seq.mp.liftTree x1).mp s.second.first.weak).mp w.second.first
    have right := ((Seq.mp.liftTree x2).mp s.second.second.weak).mp w.second.second
    exact Seq.witness 53 (Seq.pair w.first (Seq.pair left right))
  exact d.intro.proof

end LTF.UG1.Fixed
