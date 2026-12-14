import LTF.UG1.RelTruth

/-! The five constructor tags are pairwise disjoint. Foundation on a
two-element set gives cancellation of the von Neumann successor. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace Truth
open Restriction (unordered)

private def pair := unordered 62 60 61 63
private def noCycle : Rule (mem 60 61) (neg (mem 61 60)) := by
  let Γ := [pair,mem 60 61]
  have h : Seq Γ pair := Seq.top
  have v : Seq [mem 60 61] (ex 62 pair) :=
    fastConvert (((Seq.ax .pair).inst 60 (by decide +kernel)).inst 61 (by decide +kernel)) (by decide +kernel)
  have a : Seq Γ (iff (mem 60 62) (imp (neg (eq 60 60)) (eq 60 61))) :=
    h.inst 60 (by decide +kernel)
  have b : Seq Γ (iff (mem 61 62) (imp (neg (eq 61 60)) (eq 61 61))) :=
    h.inst 61 (by decide +kernel)
  have i := a.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 60)) Seq.top))
  have j := b.second.mp (Seq.intro (Seq.ax (.refl 61)))
  have u : Seq Γ (neg (all 7 (neg (mem 7 62)))) := by
    have n : Seq (all 7 (neg (mem 7 62))::Γ) (all 7 (neg (mem 7 62))) := Seq.top
    exact Seq.deny i.weak (n.inst 60 (by decide +kernel))
  have m := (foundationAt 62 (by decide +kernel)).mp u
  have d : Seq Γ (neg (mem 61 60)) := by
    apply Seq.obtainEx m _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Δ := memberMin 62::Γ
    have p : Seq Δ (memberMin 62) := Seq.top
    have e : Seq Δ (iff (mem 1 62) (imp (neg (eq 1 60)) (eq 1 61))) :=
      h.weak.inst 1 (by decide +kernel)
    apply splitCase (e.first.mp p.first)
    · have q : Seq (eq 1 60::Δ) (eq 1 60) := Seq.top
      have r : Seq Δ (imp (mem 61 1) (neg (mem 61 62))) := p.second.inst 61 (by decide +kernel)
      have c : Seq (eq 1 60::Δ) (imp (mem 61 60) (neg (mem 61 62))) :=
        eqMove q r.weak (by decide +kernel)
      exact Seq.deny j.weak.weak.weak (c.weak.mp Seq.top)
    · have q : Seq (eq 1 61::Δ) (eq 1 61) := Seq.top
      have r : Seq Δ (imp (mem 60 1) (neg (mem 60 62))) := p.second.inst 60 (by decide +kernel)
      have c : Seq (eq 1 61::Δ) (imp (mem 60 61) (neg (mem 60 62))) :=
        eqMove q r.weak (by decide +kernel)
      exact Seq.boom i.weak.weak (c.mp Seq.top.weak.weak.weak)
  exact (Seq.obtainEx v d (clearSlots (by decide +kernel)) (by decide +kernel)).intro.proof

private def cancel : Rule (succAt 60 15) (imp (succAt 61 15) (eq 60 61)) := by
  let Γ := [neg (eq 60 61),succAt 61 15,succAt 60 15]
  have n : Seq Γ (neg (eq 60 61)) := Seq.top
  have a : Seq Γ (succAt 60 15) := Seq.top.weak.weak
  have b : Seq Γ (succAt 61 15) := Seq.top.weak
  have i : Seq Γ (iff (mem 60 15) (imp (neg (mem 60 60)) (eq 60 60))) := a.inst 60 (by decide +kernel)
  have j : Seq Γ (iff (mem 61 15) (imp (neg (mem 61 61)) (eq 61 61))) := b.inst 61 (by decide +kernel)
  have x : Seq Γ (iff (mem 60 15) (imp (neg (mem 60 61)) (eq 60 61))) := b.inst 60 (by decide +kernel)
  have y : Seq Γ (iff (mem 61 15) (imp (neg (mem 61 60)) (eq 61 60))) := a.inst 61 (by decide +kernel)
  have f := x.first.mp (i.second.mp (Seq.intro (Seq.ax (.refl 60))))
  have g := y.first.mp (j.second.mp (Seq.intro (Seq.ax (.refl 61))))
  have k : Seq (eq 61 60::Γ) (eq 60 61) :=
    back (i := 61) (j := 60) Seq.top (Seq.ax (.refl 60)) rfl
  have l := Seq.raa (f.weak.mp Seq.top) n.weak
  have r := Seq.raa (g.weak.mp Seq.top) (Seq.deny k n.weak).weak
  exact (Seq.raa r ((Seq.mp.liftTree noCycle).mp l)).intro.intro.proof

def number (k x : Nat) := fromB (B.nm k x)
private theorem freeNum (k : Nat) {x y : Nat} (h : y ≠ x) : (number k x).occurs y = false := by
  rw [number,← occurs_toB,roundtrip]
  exact B.nm_free k x y h

private def predAt (k x : Nat) := conj (number k x) (succAt x 15)
private theorem tiny (k : Nat) (h : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

private def prior (k : Nat) (h : k < 4) : Rule (number (k+1) 15) (ex 60 (predAt k 60)) := by
  let p := number (k+1) 15
  have a : Seq [p] (neg (all 0 (imp (number k 0) (neg (succAt 0 15))))) := Seq.top
  have z : Seq [p] (ex 0 (predAt k 0)) := by
    let n := all 0 (neg (predAt k 0))
    have u : Seq [n,p] n := Seq.top
    have d : Seq [number k 0,n,p] (neg (succAt 0 15)) :=
      Seq.deny (Seq.pair Seq.top.weak Seq.top) u.spec.weak.weak
    exact Seq.deny (Seq.gen 0 d.intro (by simp [Fresh,n,p,occurs,freeNum])) a.weak
  have t : Seq [p] (ex 60 (predAt k 60)) :=
    fastConvert z (by rcases tiny k h with rfl|rfl|rfl|rfl <;> decide +kernel)
  exact t.intro.proof

private def clash (i j : Nat) := imp (number i 15) (neg (number j 15))

private def zeroDiff (k : Nat) (h : k < 4) : Tree (clash 0 (k+1)) := by
  let Γ := [number (k+1) 15,number 0 15]
  have a : Seq Γ (vacuous 15) := Seq.top.weak
  have d : Seq Γ (neg (eq 15 15)) := by
    apply Seq.obtainEx ((Seq.mp.liftTree (prior k h)).mp Seq.top) _
      (clearSlots (by rcases tiny k h with rfl|rfl|rfl|rfl <;> decide +kernel)) (by decide +kernel)
    have u : Seq (predAt k 60::Γ) (predAt k 60) := Seq.top
    have i : Seq (predAt k 60::Γ) (iff (mem 60 15)
        (imp (neg (mem 60 60)) (eq 60 60))) := u.second.inst 60 (by decide +kernel)
    exact Seq.boom (i.second.mp (Seq.intro (Seq.ax (.refl 60)))) (a.weak.inst 60 (by decide +kernel))
  exact (Seq.deny (Seq.ax (.refl 15)) d).intro.proof

private def nextDiff (i j : Nat) (a : i < 4) (b : j < 4)
    (r : Tree (clash i j)) : Tree (clash (i+1) (j+1)) := by
  let Γ := [number (j+1) 15,number (i+1) 15]
  have l := (Seq.mp.liftTree (prior i a)).mp (Seq.top.weak : Seq Γ (number (i+1) 15))
  have k : Seq Γ (ex 61 (predAt j 61)) :=
    fastConvert ((Seq.mp.liftTree (prior j b)).mp (Seq.top : Seq Γ (number (j+1) 15)))
      (by rcases tiny j b with rfl|rfl|rfl|rfl <;> decide +kernel)
  have g : Seq Γ (imp (number i 61) (neg (number j 61))) := by
    have t : Seq Γ (all 61 (imp (number i 61) (neg (number j 61)))) :=
      fastConvert (Seq.mp.liftTree (Tree.generalize 15 r)) (by
        rcases tiny i a with rfl|rfl|rfl|rfl <;>
          rcases tiny j b with rfl|rfl|rfl|rfl <;> decide +kernel)
    exact t.spec
  have d : Seq Γ (neg (eq 15 15)) := by
    apply Seq.obtainEx l _ _ (by decide +kernel)
    · apply Seq.obtainEx k.weak _ _ (by decide +kernel)
      · let Δ := predAt j 61::predAt i 60::Γ
        have x : Seq Δ (predAt i 60) := Seq.top.weak
        have y : Seq Δ (predAt j 61) := Seq.top
        have e := ((Seq.mp.liftTree cancel).mp x.second).mp y.second
        have sc : (number i 60).change 60 61 = number i 61 := by
          rcases tiny i a with rfl|rfl|rfl|rfl <;> rfl
        have z : Seq Δ (number i 61) := by
          rw [← sc]
          exact eqMove e x.first (by rcases tiny i a with rfl|rfl|rfl|rfl <;> decide +kernel)
        exact Seq.boom y.first (g.weak.weak.mp z)
      · simp [Fresh,predAt,Γ,conj,occurs,freeNum,succAt,Formula.iff]
    · simp [Fresh,Γ,freeNum]
  exact (Seq.deny (Seq.ax (.refl 15)) d).intro.proof

private def increasing : ∀ i j : Nat, i < j → j ≤ 4 → Tree (clash i j)
  | 0, 0, h, _ => False.elim (Nat.lt_irrefl 0 h)
  | 0, j+1, _, b => zeroDiff j (by omega)
  | i+1, 0, h, _ => False.elim (Nat.not_lt_zero _ h)
  | i+1, j+1, h, b => nextDiff i j (by omega) (by omega) (increasing i j (by omega) (by omega))

def different (i j : Nat) (a : i ≤ 4) (b : j ≤ 4) (n : i ≠ j) : Tree (clash i j) := by
  exact if h : i < j then increasing i j h b else by
    have k : Seq [number j 15,number i 15] (neg (number i 15)) :=
      (Seq.mp.liftTree (increasing j i (by omega) a)).mp Seq.top
    exact (Seq.deny Seq.top.weak k).intro.proof

end Truth
end LTF.UG1.Rel
