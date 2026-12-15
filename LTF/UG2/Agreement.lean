import LTF.UG2.TransferImage

/-! Restricted traces inherit preservation of equality on lower squares.
This needs the elementary transfer of just the formula same, applied to
the two arguments and the level itself. -/
namespace LTF.UG2.Agreement
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare)
open Descent (edge)
open Relation (fresh)
open TransferCell (same probe atLevel flip)
open TransferImage (description pairs value given)

set_option maxRecDepth 8192

def entries := conj (edge 73 81 84) (conj (edge 73 82 85) (edge 73 83 86))
def transport := all 81 (all 82 (all 83 (all 84 (all 85 (all 86
  (imp entries (imp (same 81 82 83) (same 84 85 86))))))))
def grows := conj (edge 73 81 84) (all 87 (imp (mem 87 81) (mem 87 84)))
def source := conj transport (conj description (tests 81 pairs))
def values := conj (value 82 85) (value 83 86)
def localData := conj grows (conj values (conj source (same 81 82 83)))

private def cellAt (u v : Nat) := imp (given u v) (iff (probe 41 u) (cell v))
private def reading : Seq [] (all 64 (all 67 (cellAt 64 67))) :=
  ⟨.generalize 64 (.generalize 67 TransferImage.visible)⟩

def move : Rule localData (tests 81 (iff (probe 41 82) (probe 41 83))) := by
  let Γ := [inSquare 81,localData]
  have h : Seq Γ localData := Seq.top.weak
  have k : Seq Γ (inSquare 81) := Seq.top
  have a := h.second.first.first
  have b := h.second.first.second
  have f := h.second.second.first
  have d : Seq Γ entries :=
    Seq.pair h.first.first (Seq.pair a.second.first b.second.first)
  have s := (f.first.spec.spec.spec.spec.spec.spec.mp d).mp h.second.second.second
  have p : Seq Γ (imp (mem 15 81) (mem 15 84)) := h.first.second.inst 15 (by decide +kernel)
  have q : Seq Γ (imp (mem 16 81) (mem 16 84)) := h.first.second.inst 16 (by decide +kernel)
  have w := s.spec.spec.mp (Seq.pair (p.mp k.first) (q.mp k.second))
  have u : Seq [] (cellAt 82 85) := (reading.inst 82 (by decide +kernel)).inst 85 (by decide +kernel)
  have v : Seq [] (cellAt 83 86) := (reading.inst 83 (by decide +kernel)).inst 86 (by decide +kernel)
  have r := f.second.second.spec.spec.mp k
  have i := (Seq.mp.liftTree u.proof).mp (Seq.pair r (Seq.pair f.second.first a))
  have j := (Seq.mp.liftTree v.proof).mp (Seq.pair r (Seq.pair f.second.first b))
  have m := TransferCell.chain (TransferCell.chain i w) (flip j)
  exact (Seq.gen 15 (Seq.gen 16 m.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def total := all 82 (imp (mem 82 D) (ex 85 (value 82 85)))
def info := conj total (conj source (ex 84 grows))
def derive : Rule info (atLevel 81 D 41) := by
  let a := conj (mem 82 D) (mem 83 D)
  let Γ := [same 81 82 83,a,info]
  have h : Seq Γ info := Seq.top.weak.weak
  have d : Seq Γ a := Seq.top.weak
  have e : Seq Γ (same 81 82 83) := Seq.top
  have k : Seq Γ (imp (mem 83 D) (ex 85 (value 83 85))) := h.first.inst 83 (by decide +kernel)
  have l : Seq Γ (ex 86 (value 83 86)) := Alpha.convert (k.mp d.second) (by decide +kernel)
  have r : Seq Γ (tests 81 (iff (probe 41 82) (probe 41 83))) := by
    apply Seq.obtainEx h.second.second _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (h.first.spec.mp d.first).weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx l.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    have w : Seq (value 83 86::value 82 85::grows::Γ) localData :=
      Seq.pair Seq.top.weak.weak (Seq.pair (Seq.pair Seq.top.weak Seq.top)
        (Seq.pair h.second.first.weak.weak.weak e.weak.weak.weak))
    exact (Seq.mp.liftTree move).mp w
  exact (Seq.gen 82 (Seq.gen 83 r.intro.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def level (v : Fin 140) := ex 128 (layer 128 v)
def localLaw (x : Nat) := all 81 (imp (level 81) (atLevel 81 D x))
def admissibleLevels (x : Nat) := all 81 (imp (level 81) (TransferCell.admissible 81 D x))
def wallet (x : Nat) := conj (localLaw x)
  (conj (admissibleLevels x) (TransferCell.preserves D x))
def sites := all 81 (imp (level 81) (conj (mem 81 D) (conj (Focus.sub 81 D)
  (conj (tests 81 pairs) (ex 84 grows)))))
def mapData := conj total (conj (conj transport description) sites)

private def test : Rule (conj description (conj (mem 81 D) (Focus.sub 81 D)))
    (all 87 (imp (mem 87 81) (iff (edge 41 81 87)
      (ex 18 (conj (edge 73 81 18) (mem 87 18)))))) := by
  let p := conj description (conj (mem 81 D) (Focus.sub 81 D))
  have h : Seq [p] p := Seq.top
  have a : Seq [p] (imp (conj (mem 81 D) (mem 87 D))
      (iff (edge 41 81 87) (ex 18 (conj (edge 73 81 18) (mem 87 18))))) :=
    (h.first.inst 81 (by decide +kernel)).inst 87 (by decide +kernel)
  have b : Seq [p] (imp (mem 87 81) (mem 87 D)) := h.second.second.inst 87 (by decide +kernel)
  exact (Seq.gen 87 (Seq.intro (a.weak.mp (Seq.pair h.second.first.weak
    (b.weak.mp Seq.top)))) (fresh (by decide +kernel))).intro.proof

private def atLevels : Rule mapData (admissibleLevels 41) := by
  let Γ := [level 81,mapData]
  have h : Seq Γ mapData := Seq.top.weak
  have a := h.second.second.spec.mp Seq.top
  have t := (Seq.mp.liftTree test).mp
    (Seq.pair h.second.first.second (Seq.pair a.first a.second.first))
  have e : Seq Γ (TransferCell.expands 81 41) := by
    apply Seq.obtainEx a.second.second.second _ (fresh (by decide +kernel)) (by decide +kernel)
    have b : Seq (grows::Γ) grows := Seq.top
    have z := Seq.witness 84 (Seq.pair b.first.weak (b.second.spec.weak.mp Seq.top))
    have q := (t.weak.weak.spec.mp Seq.top).second.mp (Alpha.convert z (by decide +kernel))
    exact Seq.gen 87 q.intro (fresh (by decide +kernel))
  have d := Seq.pair a.first (Seq.pair a.second.first (Seq.pair a.second.second.first e))
  exact (Seq.gen 81 d.intro (fresh (by decide +kernel))).intro.proof

private def growth : Rule (conj (TransferCell.admissible 81 D 41) mapData)
    (ex 84 grows) := by
  let p := conj (TransferCell.admissible 81 D 41) mapData
  have h : Seq [p] p := Seq.top
  have a := h.first
  have t := (Seq.mp.liftTree test).mp
    (Seq.pair h.second.second.first.second (Seq.pair a.first a.second.first))
  have k : Seq [p] (imp (mem 81 D) (ex 85 (value 81 85))) :=
    h.second.first.inst 81 (by decide +kernel)
  have v : Seq [p] (ex 84 (value 81 84)) := Alpha.convert (k.mp a.first) (by decide +kernel)
  have r : Seq [value 81 84,p] (value 81 84) := Seq.top
  have d : Seq [value 81 84,p] grows := by
    apply Seq.pair r.second.first
    apply Seq.gen 87 _ (fresh (by decide +kernel))
    apply Seq.intro
    have b : Seq [mem 87 81,value 81 84,p] (ex 18 (conj (edge 73 81 18) (mem 87 18))) :=
      (t.weak.weak.spec.mp Seq.top).first.mp
        (a.second.second.second.weak.weak.spec.mp Seq.top)
    apply Seq.obtainEx b _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [conj (edge 73 81 18) (mem 87 18),mem 87 81,value 81 84,p]
    have m : Seq Γ (conj (edge 73 81 18) (mem 87 18)) := Seq.top
    exact eqMove (r.weak.weak.second.second.spec.mp m.first) m.second rfl
  exact (Seq.obtainEx v (Seq.witness 84 d) (fresh (by decide +kernel)) (by decide +kernel)).intro.proof

private def holds : Rule mapData (TransferCell.preserves D 41) := by
  let Γ := [TransferCell.admissible 81 D 41,mapData]
  have h : Seq Γ mapData := Seq.top.weak
  have a : Seq Γ (TransferCell.admissible 81 D 41) := Seq.top
  have b := (Seq.mp.liftTree growth).mp (Seq.pair a h)
  have f := h.second.first
  have d : Seq Γ info := Seq.pair h.first
    (Seq.pair (Seq.pair f.first (Seq.pair f.second a.second.second.first)) b)
  exact (Seq.gen 81 ((Seq.mp.liftTree derive).mp d).intro (fresh (by decide +kernel))).intro.proof

def fromMap : Rule mapData (wallet 41) := by
  have h : Seq [mapData] mapData := Seq.top
  have a := (Seq.mp.liftTree atLevels).mp h
  have z := (Seq.mp.liftTree holds).mp h
  have d := Seq.gen 81 (Seq.intro (z.weak.spec.mp
    (a.weak.spec.mp Seq.top))) (fresh (by decide +kernel))
  exact (Seq.pair d (Seq.pair a z)).intro.proof

end LTF.UG2.Agreement
