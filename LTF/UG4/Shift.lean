import LTF.UG4.Atoms
import LTF.UG4.Update

/-! Actual quantifier witnesses, including arbitrary new values in the
target level. In particular they need not be images of source values. -/
namespace LTF.UG4.Transfer.Syntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Junk (clearSlots)
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

def revised (k : Nat) := conj (maps 40 6 50) (all 36 (all 37
  (imp (conj (neg (eq 36 k)) (query 10 36 37)) (query 40 36 37))))
def literal (k : Nat) := all 40 (imp (revised k) (query 51 32 40))
def tested (k : Nat) := token 33 (literal k)
def updated (k : Nat) := conj (revised k) (query 40 k 63)
def supplyAt (k : Nat) := all 63 (imp (mem 63 50) (ex 40 (updated k)))
def foundAt (k : Nat) := all 40 (imp (revised k) (ex 63 (query 40 k 63)))
def frame (k : Nat) := conj (supplyAt k) (foundAt k)

private def universal : Tree (all 30 (imp (mem 30 6) (imp syntaxData
    (imp (mem 32 7) (ex 33 (tested 30)))))) := by
  let Γ := [SyntaxTags.allCode,mem 32 7,syntaxData,mem 30 6]
  have v : Seq Γ syntaxData := Seq.top.weak.weak
  have a : Seq Γ Quantified.ag := Seq.pair Seq.top.weak.weak.weak
    (Seq.pair Seq.top.weak Seq.top)
  have d := v.second.second.second.spec.spec.spec.mp a
  have h : Seq (g::Γ) g := Seq.top
  have t := (lawsHere h).second.second.second.second.spec.spec.spec.mp a.weak
  have z : Seq Γ (verified 33 (literal 30)) := sealEvaluation (by decide +kernel) t
  have u : Seq Γ (ex 33 (tested 30)) := Seq.witness 33 (Seq.pair d z)
  have x := Seq.obtainEx (Seq.mp.liftTree SyntaxTags.allExists) u
    (clearSlots (by decide)) (by simp [ex,occurs])
  exact .generalize 30 x.intro.intro.intro.proof

private def obtainValue : Tree (all 30 (imp (mem 30 6) (imp g (frame 30)))) := by
  let Γ := [g,mem 30 6]
  have h : Seq Γ g := Seq.top
  have m : Seq Γ (mem 30 6) := Seq.top.weak
  have t := (((Seq.mp.liftTree LTF.UG4.Update.derive).spec.mp m).spec.mp h.second.first)
  have a : Seq Γ (supplyAt 30) := Alpha.convert t (by decide +kernel)
  have b : Seq Γ (foundAt 30) := by
    apply Seq.gen 40 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    let Δ := revised 30::Γ
    have d : Seq Δ (revised 30) := Seq.top
    have l : Seq Δ (imp (mem 30 6) (ex 37 (conj (query 40 30 37)
        (all 38 (imp (query 40 30 38) (eq 37 38)))))) :=
      d.first.first.second.inst 30 (by decide)
    have p : Seq Δ (ex 37 (query 40 30 37)) :=
      (Seq.mp.liftTree (Stage.liftEx 37 LTF.U1.project)).mp (l.mp m.weak)
    exact Alpha.convert p (by decide)
  exact .generalize 30 (Seq.pair a b).intro.intro.proof

def slotRule (k : Nat) := imp basis (imp (mem 32 7) (ex 33 (tested k)))
def shiftRule (k : Nat) := imp basis (imp g (frame k))

private def ne2021 : Seq [basis] (neg (eq 20 21)) := Seq.top.first.first.second.second.first
private def ne2023 : Seq [basis] (neg (eq 20 23)) := by
  have h : Seq [basis] (mem 20 23) := Seq.top.first.first.first
  have t : Seq [basis] (neg (mem 23 23)) :=
    (Seq.mp.liftTree (.generalize 20 CriticalMove.noSelf)).inst 23 (by decide)
  exact Seq.deny (eqMove (Seq.top : Seq [eq 20 23,basis] (eq 20 23)) h.weak rfl) t.weak
private def ne2123 : Seq [basis] (neg (eq 21 23)) := by
  have h : Seq [basis] (mem 21 23) := Seq.top.first.first.second.first
  have t : Seq [basis] (neg (mem 23 23)) :=
    (Seq.mp.liftTree (.generalize 20 CriticalMove.noSelf)).inst 23 (by decide)
  exact Seq.deny (eqMove (Seq.top : Seq [eq 21 23,basis] (eq 21 23)) h.weak rfl) t.weak


private def ne2120 : Seq [basis] (neg (eq 21 20)) := by
  have e : Seq [eq 21 20,basis] (eq 21 20) := Seq.top
  have h : Seq [eq 21 20,basis] (neg (eq 20 20)) :=
    eqMove e ne2021.weak rfl
  exact Seq.deny (Seq.ax (.refl 20)) h

private def ne2320 : Seq [basis] (neg (eq 23 20)) := by
  have e : Seq [eq 23 20,basis] (eq 23 20) := Seq.top
  have h : Seq [eq 23 20,basis] (neg (eq 20 20)) :=
    eqMove e ne2023.weak rfl
  exact Seq.deny (Seq.ax (.refl 20)) h

private def ne2321 : Seq [basis] (neg (eq 23 21)) := by
  have e : Seq [eq 23 21,basis] (eq 23 21) := Seq.top
  have h : Seq [eq 23 21,basis] (neg (eq 21 21)) :=
    eqMove e ne2123.weak rfl
  exact Seq.deny (Seq.ax (.refl 21)) h

def patch (k x y z : Nat) := imp basis (imp g (imp (updated k) (atValues 40 x y z)))

def slot20 : Tree (slotRule 20) := by
  have h : Seq [basis] (imp (mem 20 6) (imp syntaxData
      (imp (mem 32 7) (ex 33 (tested 20))))) :=
    (Seq.mp.liftTree universal).inst 20 (by decide +kernel)
  exact ((h.mp number20).mp Seq.top.second).intro.proof

def shift20 : Tree (shiftRule 20) := by
  have h : Seq [basis] (imp (mem 20 6) (imp g (frame 20))) :=
    (Seq.mp.liftTree obtainValue).inst 20 (by decide +kernel)
  exact (h.mp number20).intro.proof

def patch20 : Tree (patch 20 63 61 62) := by
  let Γ := [updated 20,g,basis]
  have d : Seq Γ (updated 20) := Seq.top
  have h : Seq Γ g := Seq.top.weak
  have m21 : Seq Γ (imp (conj (neg (eq 21 20)) (query 10 21 61)) (query 40 21 61)) :=
    (d.first.second.inst 21 (by decide)).inst 61 (by decide)
  have t21 := m21.mp (Seq.pair ne2120.weak.weak h.second.second.second.first)
  have m23 : Seq Γ (imp (conj (neg (eq 23 20)) (query 10 23 62)) (query 40 23 62)) :=
    (d.first.second.inst 23 (by decide)).inst 62 (by decide)
  have t23 := m23.mp (Seq.pair ne2320.weak.weak h.second.second.second.second)
  have u := Seq.pair d.second (Seq.pair t21 t23)
  exact (Seq.pair h.first (Seq.pair d.first.first u)).intro.intro.intro.proof

def slot21 : Tree (slotRule 21) := by
  have h : Seq [basis] (imp (mem 21 6) (imp syntaxData
      (imp (mem 32 7) (ex 33 (tested 21))))) :=
    (Seq.mp.liftTree universal).inst 21 (by decide +kernel)
  exact ((h.mp number21).mp Seq.top.second).intro.proof

def shift21 : Tree (shiftRule 21) := by
  have h : Seq [basis] (imp (mem 21 6) (imp g (frame 21))) :=
    (Seq.mp.liftTree obtainValue).inst 21 (by decide +kernel)
  exact (h.mp number21).intro.proof

def patch21 : Tree (patch 21 60 63 62) := by
  let Γ := [updated 21,g,basis]
  have d : Seq Γ (updated 21) := Seq.top
  have h : Seq Γ g := Seq.top.weak
  have m20 : Seq Γ (imp (conj (neg (eq 20 21)) (query 10 20 60)) (query 40 20 60)) :=
    (d.first.second.inst 20 (by decide)).inst 60 (by decide)
  have t20 := m20.mp (Seq.pair ne2021.weak.weak h.second.second.first)
  have m23 : Seq Γ (imp (conj (neg (eq 23 21)) (query 10 23 62)) (query 40 23 62)) :=
    (d.first.second.inst 23 (by decide)).inst 62 (by decide)
  have t23 := m23.mp (Seq.pair ne2321.weak.weak h.second.second.second.second)
  have u := Seq.pair t20 (Seq.pair d.second t23)
  exact (Seq.pair h.first (Seq.pair d.first.first u)).intro.intro.intro.proof

def slot23 : Tree (slotRule 23) := by
  have h : Seq [basis] (imp (mem 23 6) (imp syntaxData
      (imp (mem 32 7) (ex 33 (tested 23))))) :=
    (Seq.mp.liftTree universal).inst 23 (by decide +kernel)
  exact ((h.mp number23).mp Seq.top.second).intro.proof

def shift23 : Tree (shiftRule 23) := by
  have h : Seq [basis] (imp (mem 23 6) (imp g (frame 23))) :=
    (Seq.mp.liftTree obtainValue).inst 23 (by decide +kernel)
  exact (h.mp number23).intro.proof

def patch23 : Tree (patch 23 60 61 63) := by
  let Γ := [updated 23,g,basis]
  have d : Seq Γ (updated 23) := Seq.top
  have h : Seq Γ g := Seq.top.weak
  have m20 : Seq Γ (imp (conj (neg (eq 20 23)) (query 10 20 60)) (query 40 20 60)) :=
    (d.first.second.inst 20 (by decide)).inst 60 (by decide)
  have t20 := m20.mp (Seq.pair ne2023.weak.weak h.second.second.first)
  have m21 : Seq Γ (imp (conj (neg (eq 21 23)) (query 10 21 61)) (query 40 21 61)) :=
    (d.first.second.inst 21 (by decide)).inst 61 (by decide)
  have t21 := m21.mp (Seq.pair ne2123.weak.weak h.second.second.second.first)
  have u := Seq.pair t20 (Seq.pair t21 d.second)
  exact (Seq.pair h.first (Seq.pair d.first.first u)).intro.intro.intro.proof

def beneath (j : Nat) := imp g (imp (mem 63 j) (mem 63 50))

def below60 : Tree (beneath 60) := by
  have h : Seq [g] g := Seq.top
  have r : Seq [g] (imp (query 10 20 60) (mem 60 50)) :=
    (h.second.first.second.inst 20 (by decide)).inst 60 (by decide)
  have t : Seq [g] (imp (mem 60 50) (all 41 (imp (mem 41 60) (mem 41 50)))) :=
    h.first.first.inst 60 (by decide)
  exact ((t.mp (r.mp h.second.second.first)).inst 63 (by decide)).intro.proof

def below61 : Tree (beneath 61) := by
  have h : Seq [g] g := Seq.top
  have r : Seq [g] (imp (query 10 21 61) (mem 61 50)) :=
    (h.second.first.second.inst 21 (by decide)).inst 61 (by decide)
  have t : Seq [g] (imp (mem 61 50) (all 41 (imp (mem 41 61) (mem 41 50)))) :=
    h.first.first.inst 61 (by decide)
  exact ((t.mp (r.mp h.second.second.second.first)).inst 63 (by decide)).intro.proof

def below62 : Tree (beneath 62) := by
  have h : Seq [g] g := Seq.top
  have r : Seq [g] (imp (query 10 23 62) (mem 62 50)) :=
    (h.second.first.second.inst 23 (by decide)).inst 62 (by decide)
  have t : Seq [g] (imp (mem 62 50) (all 41 (imp (mem 41 62) (mem 41 50)))) :=
    h.first.first.inst 62 (by decide)
  exact ((t.mp (r.mp h.second.second.second.second)).inst 63 (by decide)).intro.proof

end LTF.UG4.Transfer.Syntax
