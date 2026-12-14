import LTF.C.DiagFormation
import LTF.C.Bounded64
import LTF.C.Bounded70
import LTF.C.Bounded75
import LTF.C.Bounded81
import LTF.C.Bounded85
import LTF.C.Bounded89
import LTF.C.Bounded94
import LTF.C.Bounded100
import LTF.C.Bounded105
namespace LTF.C.Hilbert.C2.DiagSyntax
open Formula EntryCanon
open Geometry (Rule)
open Triple (pack)
open LimitCodes (chain invert)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def arrows {Γ : List Formula} {p q r s : Formula}
    (a : Seq Γ (iff p q)) (b : Seq Γ (iff r s)) :
    Seq Γ (iff (imp p r) (imp q s)) := by
  have f : Seq [q,imp p r] (imp p r) := Seq.top.weak
  have g : Seq [p,imp q s] (imp q s) := Seq.top.weak
  have x : Seq (q::imp p r::Γ) s :=
    b.first.weak.weak.mp ((Seq.top.weak : Seq (q::imp p r::Γ) (imp p r)).mp
      (a.second.weak.weak.mp Seq.top))
  have y : Seq (p::imp q s::Γ) r :=
    b.second.weak.weak.mp ((Seq.top.weak : Seq (p::imp q s::Γ) (imp q s)).mp
      (a.first.weak.weak.mp Seq.top))
  exact Seq.pair x.intro.intro y.intro.intro

def read60 : Rule state (eval mean60 60) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard60 := h.second.second.second.second.first
  have a := h.second.second.second.first.spec.mp t.first
  have d := (((a.inst 20 (by decide)).inst 20 (by decide)).inst 60 (by decide)).mp g
  have r : Seq Γ (DiagCodes.eqReading 20 20) :=
    ((Seq.mp.liftTree DiagCodes.eqReadRule).inst 20 (by decide)).inst 20 (by decide)
  have k := (((((r.inst 10 (by decide)).inst 50 (by decide)).inst 50
    (by decide)).mp (Seq.pair h.first.second.first h.first.second.first)).mp t.first.first.second).mp
      (Seq.pair t.second.first t.second.first)
  have w : Seq Γ (iff (query 8 60 10) mean60) := chain d k
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read61 : Rule state (eval mean61 61) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard61 := h.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 60 (by decide)).inst 61 (by decide)).mp g
  have b := ((Seq.mp.liftTree read60).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 61 10) mean61) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read62 : Rule state (eval mean62 62) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard62 := h.second.second.second.second.second.second.first
  have a := (Seq.mp.liftTree LimitCodes.earlier).mp (h.second.second.first.first.spec.mp t.first)
  have d := (((a.inst 20 (by decide)).inst 23 (by decide)).inst 62 (by decide)).mp g
  have r : Seq Γ (LimitCodes.reading 20 23) :=
    ((Seq.mp.liftTree LimitCodes.readRule).inst 20 (by decide)).inst 23 (by decide)
  have k := (((((r.inst 10 (by decide)).inst 50 (by decide)).inst 52
    (by decide)).mp (Seq.pair h.first.second.first h.first.second.second.second.first)).mp t.first.first.second).mp
      (Seq.pair t.second.first t.second.second.second)
  have w : Seq Γ (iff (query 8 62 10) mean62) := chain d k
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read63 : Rule state (eval mean63 63) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard63 := h.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 62 (by decide)).inst 61 (by decide)).inst 63 (by decide)).mp g
  have b := ((Seq.mp.liftTree read62).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read61).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 63 10) mean63) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read64 : Rule state (eval mean64 64) := by
  have h : Seq [state] state := Seq.top
  have b := (Seq.mp.liftTree read63).mp h
  have d : Seq [state] Bounded64.input := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first.second.first (Seq.pair h.second.second.second.second.second.second.second.second.first b)))
  exact ((Seq.mp.liftTree Bounded64.derive).mp d).intro.proof

def read65 : Rule state (eval mean65 65) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard65 := h.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 64 (by decide)).inst 65 (by decide)).mp g
  have b := ((Seq.mp.liftTree read64).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 65 10) mean65) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read66 : Rule state (eval mean66 66) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard66 := h.second.second.second.second.second.second.second.second.second.second.first
  have a := (Seq.mp.liftTree LimitCodes.earlier).mp (h.second.second.first.first.spec.mp t.first)
  have d := (((a.inst 21 (by decide)).inst 20 (by decide)).inst 66 (by decide)).mp g
  have r : Seq Γ (LimitCodes.reading 21 20) :=
    ((Seq.mp.liftTree LimitCodes.readRule).inst 21 (by decide)).inst 20 (by decide)
  have k := (((((r.inst 10 (by decide)).inst 51 (by decide)).inst 50
    (by decide)).mp (Seq.pair h.first.second.second.first h.first.second.first)).mp t.first.first.second).mp
      (Seq.pair t.second.second.first t.second.first)
  have w : Seq Γ (iff (query 8 66 10) mean66) := chain d k
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read67 : Rule state (eval mean67 67) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard67 := h.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.second.first.spec.mp t.first
  have d := (((a.inst 23 (by decide)).inst 21 (by decide)).inst 67 (by decide)).mp g
  have r : Seq Γ (DiagCodes.eqReading 23 21) :=
    ((Seq.mp.liftTree DiagCodes.eqReadRule).inst 23 (by decide)).inst 21 (by decide)
  have k := (((((r.inst 10 (by decide)).inst 52 (by decide)).inst 51
    (by decide)).mp (Seq.pair h.first.second.second.second.first h.first.second.second.first)).mp t.first.first.second).mp
      (Seq.pair t.second.second.second t.second.second.first)
  have w : Seq Γ (iff (query 8 67 10) mean67) := chain d k
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read68 : Rule state (eval mean68 68) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard68 := h.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (Seq.mp.liftTree LimitCodes.earlier).mp (h.second.second.first.first.spec.mp t.first)
  have d := (((a.inst 23 (by decide)).inst 20 (by decide)).inst 68 (by decide)).mp g
  have r : Seq Γ (LimitCodes.reading 23 20) :=
    ((Seq.mp.liftTree LimitCodes.readRule).inst 23 (by decide)).inst 20 (by decide)
  have k := (((((r.inst 10 (by decide)).inst 52 (by decide)).inst 50
    (by decide)).mp (Seq.pair h.first.second.second.second.first h.first.second.first)).mp t.first.first.second).mp
      (Seq.pair t.second.second.second t.second.first)
  have w : Seq Γ (iff (query 8 68 10) mean68) := chain d k
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read69 : Rule state (eval mean69 69) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard69 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 68 (by decide)).inst 67 (by decide)).inst 69 (by decide)).mp g
  have b := ((Seq.mp.liftTree read68).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read67).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 69 10) mean69) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read70 : Rule state (eval mean70 70) := by
  have h : Seq [state] state := Seq.top
  have b := (Seq.mp.liftTree read69).mp h
  have d : Seq [state] Bounded70.input := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first.second.first (Seq.pair h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first b)))
  exact ((Seq.mp.liftTree Bounded70.derive).mp d).intro.proof

def read71 : Rule state (eval mean71 71) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard71 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 70 (by decide)).inst 71 (by decide)).mp g
  have b := ((Seq.mp.liftTree read70).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 71 10) mean71) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read72 : Rule state (eval mean72 72) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard72 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 66 (by decide)).inst 71 (by decide)).inst 72 (by decide)).mp g
  have b := ((Seq.mp.liftTree read66).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read71).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 72 10) mean72) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read73 : Rule state (eval mean73 73) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard73 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 72 (by decide)).inst 73 (by decide)).mp g
  have b := ((Seq.mp.liftTree read72).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 73 10) mean73) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read74 : Rule state (eval mean74 74) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard74 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 62 (by decide)).inst 73 (by decide)).inst 74 (by decide)).mp g
  have b := ((Seq.mp.liftTree read62).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read73).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 74 10) mean74) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read75 : Rule state (eval mean75 75) := by
  have h : Seq [state] state := Seq.top
  have b := (Seq.mp.liftTree read74).mp h
  have d : Seq [state] Bounded75.input := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first.second.first (Seq.pair h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first b)))
  exact ((Seq.mp.liftTree Bounded75.derive).mp d).intro.proof

def read76 : Rule state (eval mean76 76) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard76 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 75 (by decide)).inst 76 (by decide)).mp g
  have b := ((Seq.mp.liftTree read75).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 76 10) mean76) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read77 : Rule state (eval mean77 77) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard77 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 65 (by decide)).inst 76 (by decide)).inst 77 (by decide)).mp g
  have b := ((Seq.mp.liftTree read65).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read76).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 77 10) mean77) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read78 : Rule state (eval mean78 78) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard78 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 77 (by decide)).inst 78 (by decide)).mp g
  have b := ((Seq.mp.liftTree read77).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 78 10) mean78) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read79 : Rule state (eval mean79 79) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard79 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 78 (by decide)).inst 79 (by decide)).mp g
  have b := ((Seq.mp.liftTree read78).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 79 10) mean79) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read80 : Rule state (eval mean80 80) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard80 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 68 (by decide)).inst 79 (by decide)).inst 80 (by decide)).mp g
  have b := ((Seq.mp.liftTree read68).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read79).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 80 10) mean80) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read81 : Rule state (eval mean81 81) := by
  have h : Seq [state] state := Seq.top
  have b := (Seq.mp.liftTree read80).mp h
  have d : Seq [state] Bounded81.input := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first.second.first (Seq.pair h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first b)))
  exact ((Seq.mp.liftTree Bounded81.derive).mp d).intro.proof

def read82 : Rule state (eval mean82 82) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard82 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 81 (by decide)).inst 82 (by decide)).mp g
  have b := ((Seq.mp.liftTree read81).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 82 10) mean82) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read83 : Rule state (eval mean83 83) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard83 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (Seq.mp.liftTree LimitCodes.earlier).mp (h.second.second.first.first.spec.mp t.first)
  have d := (((a.inst 20 (by decide)).inst 21 (by decide)).inst 83 (by decide)).mp g
  have r : Seq Γ (LimitCodes.reading 20 21) :=
    ((Seq.mp.liftTree LimitCodes.readRule).inst 20 (by decide)).inst 21 (by decide)
  have k := (((((r.inst 10 (by decide)).inst 50 (by decide)).inst 51
    (by decide)).mp (Seq.pair h.first.second.first h.first.second.second.first)).mp t.first.first.second).mp
      (Seq.pair t.second.first t.second.second.first)
  have w : Seq Γ (iff (query 8 83 10) mean83) := chain d k
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read84 : Rule state (eval mean84 84) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard84 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 83 (by decide)).inst 61 (by decide)).inst 84 (by decide)).mp g
  have b := ((Seq.mp.liftTree read83).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read61).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 84 10) mean84) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read85 : Rule state (eval mean85 85) := by
  have h : Seq [state] state := Seq.top
  have b := (Seq.mp.liftTree read84).mp h
  have d : Seq [state] Bounded85.input := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first.second.first (Seq.pair h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first b)))
  exact ((Seq.mp.liftTree Bounded85.derive).mp d).intro.proof

def read86 : Rule state (eval mean86 86) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard86 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 85 (by decide)).inst 86 (by decide)).mp g
  have b := ((Seq.mp.liftTree read85).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 86 10) mean86) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read87 : Rule state (eval mean87 87) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard87 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.second.first.spec.mp t.first
  have d := (((a.inst 21 (by decide)).inst 23 (by decide)).inst 87 (by decide)).mp g
  have r : Seq Γ (DiagCodes.eqReading 21 23) :=
    ((Seq.mp.liftTree DiagCodes.eqReadRule).inst 21 (by decide)).inst 23 (by decide)
  have k := (((((r.inst 10 (by decide)).inst 51 (by decide)).inst 52
    (by decide)).mp (Seq.pair h.first.second.second.first h.first.second.second.second.first)).mp t.first.first.second).mp
      (Seq.pair t.second.second.first t.second.second.second)
  have w : Seq Γ (iff (query 8 87 10) mean87) := chain d k
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read88 : Rule state (eval mean88 88) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard88 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 66 (by decide)).inst 87 (by decide)).inst 88 (by decide)).mp g
  have b := ((Seq.mp.liftTree read66).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read87).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 88 10) mean88) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read89 : Rule state (eval mean89 89) := by
  have h : Seq [state] state := Seq.top
  have b := (Seq.mp.liftTree read88).mp h
  have d : Seq [state] Bounded89.input := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first.second.first (Seq.pair h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first b)))
  exact ((Seq.mp.liftTree Bounded89.derive).mp d).intro.proof

def read90 : Rule state (eval mean90 90) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard90 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 89 (by decide)).inst 90 (by decide)).mp g
  have b := ((Seq.mp.liftTree read89).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 90 10) mean90) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read91 : Rule state (eval mean91 91) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard91 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 68 (by decide)).inst 90 (by decide)).inst 91 (by decide)).mp g
  have b := ((Seq.mp.liftTree read68).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read90).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 91 10) mean91) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read92 : Rule state (eval mean92 92) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard92 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 91 (by decide)).inst 92 (by decide)).mp g
  have b := ((Seq.mp.liftTree read91).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 92 10) mean92) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read93 : Rule state (eval mean93 93) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard93 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 83 (by decide)).inst 92 (by decide)).inst 93 (by decide)).mp g
  have b := ((Seq.mp.liftTree read83).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read92).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 93 10) mean93) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read94 : Rule state (eval mean94 94) := by
  have h : Seq [state] state := Seq.top
  have b := (Seq.mp.liftTree read93).mp h
  have d : Seq [state] Bounded94.input := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first.second.first (Seq.pair h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first b)))
  exact ((Seq.mp.liftTree Bounded94.derive).mp d).intro.proof

def read95 : Rule state (eval mean95 95) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard95 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 94 (by decide)).inst 95 (by decide)).mp g
  have b := ((Seq.mp.liftTree read94).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 95 10) mean95) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read96 : Rule state (eval mean96 96) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard96 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 86 (by decide)).inst 95 (by decide)).inst 96 (by decide)).mp g
  have b := ((Seq.mp.liftTree read86).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read95).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 96 10) mean96) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read97 : Rule state (eval mean97 97) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard97 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 96 (by decide)).inst 97 (by decide)).mp g
  have b := ((Seq.mp.liftTree read96).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 97 10) mean97) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read98 : Rule state (eval mean98 98) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard98 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 97 (by decide)).inst 98 (by decide)).mp g
  have b := ((Seq.mp.liftTree read97).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 98 10) mean98) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read99 : Rule state (eval mean99 99) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard99 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 66 (by decide)).inst 98 (by decide)).inst 99 (by decide)).mp g
  have b := ((Seq.mp.liftTree read66).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read98).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 99 10) mean99) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read100 : Rule state (eval mean100 100) := by
  have h : Seq [state] state := Seq.top
  have b := (Seq.mp.liftTree read99).mp h
  have d : Seq [state] Bounded100.input := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first.second.first (Seq.pair h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first b)))
  exact ((Seq.mp.liftTree Bounded100.derive).mp d).intro.proof

def read101 : Rule state (eval mean101 101) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard101 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 100 (by decide)).inst 101 (by decide)).mp g
  have b := ((Seq.mp.liftTree read100).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 101 10) mean101) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read102 : Rule state (eval mean102 102) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard102 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 101 (by decide)).inst 102 (by decide)).mp g
  have b := ((Seq.mp.liftTree read101).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 102 10) mean102) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read103 : Rule state (eval mean103 103) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard103 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := (Seq.mp.liftTree LimitCodes.earlier).mp (h.second.second.first.first.spec.mp t.first)
  have d := (((a.inst 23 (by decide)).inst 21 (by decide)).inst 103 (by decide)).mp g
  have r : Seq Γ (LimitCodes.reading 23 21) :=
    ((Seq.mp.liftTree LimitCodes.readRule).inst 23 (by decide)).inst 21 (by decide)
  have k := (((((r.inst 10 (by decide)).inst 52 (by decide)).inst 51
    (by decide)).mp (Seq.pair h.first.second.second.second.first h.first.second.second.first)).mp t.first.first.second).mp
      (Seq.pair t.second.second.second t.second.second.first)
  have w : Seq Γ (iff (query 8 103 10) mean103) := chain d k
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read104 : Rule state (eval mean104 104) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard104 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  have a := h.second.second.first.second.second.spec.mp t.first
  have d := (((a.inst 103 (by decide)).inst 102 (by decide)).inst 104 (by decide)).mp g
  have b := ((Seq.mp.liftTree read103).mp h).spec.spec.spec.spec.mp t
  have c := ((Seq.mp.liftTree read102).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 104 10) mean104) := chain d (arrows b c)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

def read105 : Rule state (eval mean105 105) := by
  have h : Seq [state] state := Seq.top
  have b := (Seq.mp.liftTree read104).mp h
  have d : Seq [state] Bounded105.input := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first.second.first (Seq.pair h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first b)))
  exact ((Seq.mp.liftTree Bounded105.derive).mp d).intro.proof

def read106 : Rule state (eval mean106 106) := by
  let Γ := [pack 10 50 51 52,state]
  have h : Seq Γ state := Seq.top.weak
  have t : Seq Γ (pack 10 50 51 52) := Seq.top
  have g : Seq Γ guard106 := h.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second
  have a := (h.second.second.first.second.first.spec.mp t.first).first
  have d := ((a.inst 105 (by decide)).inst 106 (by decide)).mp g
  have b := ((Seq.mp.liftTree read105).mp h).spec.spec.spec.spec.mp t
  have w : Seq Γ (iff (query 8 106 10) mean106) := chain d (invert b)
  have v := Seq.gen 52 w.intro (fresh (by decide +kernel))
  have y := Seq.gen 51 v (fresh (by decide +kernel))
  have z := Seq.gen 50 y (fresh (by decide +kernel))
  exact (Seq.gen 10 z (fresh (by decide +kernel))).intro.proof

#print axioms read82
#print axioms read106
end LTF.C.Hilbert.C2.DiagSyntax
