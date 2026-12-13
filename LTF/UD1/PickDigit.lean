import LTF.UD1.Growth
import LTF.UD1.GuardBounds

/-! D08. If the current index has a preimage, use the product at a
single such pair. Injectivity identifies the arguments of every other
query. Outside the image the empty digit is in range and suffices. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Growth
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh give)
open PackingPrefix (address)
open Radix (mul add)

private def atIndex (a b i : Fin 160) :=
  ex 127 (conj (mul 70 a 127) (add b 127 i))
private def pairAt (a b : Nat) := conj (mem a 70) (mem b 70)
private def matching (a b : Fin 160) := conj rowCol
  (conj address (conj (pairAt a b) (atIndex a b 128)))
def injective := all 120 (all 121 (all 123 (all 124 (all 128
  (imp (matching 123 124) (conj (eq 120 123) (eq 121 124)))))))
private def active := conj (pairAt 144 145) (conj (atIndex 144 145 146) (eq 146 4))
private def located := ex 144 (ex 145 (ex 146 active))
private def uniqueAt (d : Nat) := all 126 (imp (mem 126 70)
  (imp (represents 144 145 126) (eq d 126)))
private def hit := conj (mem 123 70) (uniqueAt 123)
private def result := conj (mem 122 70) (conj (represents 144 145 122)
  (all 123 (imp (mem 123 70) (imp (represents 144 145 123) (eq 122 123)))))

private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d


private def product : Rule (conj total active) (ex 123 hit) := by
  let H := conj total active
  have h : Seq [H] H := Seq.top
  have t : Seq [H] (imp (pairAt 144 145) (ex 122 result)) :=
    exactAt ((h.first.inst 144 (by decide +kernel)).inst 145 (by decide +kernel)) (by decide +kernel)
  have d : Seq [H] (ex 123 hit) := by
    apply Seq.obtainEx (t.mp h.second.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    have r : Seq [result,H] result := Seq.top
    have w : Seq [result,H] (imp (mem 126 70)
        (imp (represents 144 145 126) (eq 122 126))) :=
      exactAt (r.second.second.inst 126 (by decide +kernel)) (by decide +kernel)
    have v : Seq [result,H] (uniqueAt 122) := Seq.gen 126 w (fresh (by decide +kernel))
    exact give 122 (Seq.pair r.first v) (by decide +kernel) (by decide +kernel)
  exact d.intro.proof

private def same := conj injective (conj active hit)
private def ctx := [Digits.product,mem 122 70,eq 128 4,address,rowCol,same]

private def arguments : Seq ctx (conj (eq 120 144) (eq 121 145)) := by
  have h : Seq ctx same := Seq.top.weak.weak.weak.weak.weak
  have a := h.second.first
  have t : Seq ctx (imp (matching 144 145) (conj (eq 120 144) (eq 121 145))) :=
    exactAt (((h.first.spec.spec.inst 144 (by decide +kernel)).inst 145 (by decide +kernel)).spec) (by decide +kernel)
  have v : Seq ctx (imp (eq 128 4) (eq 4 128)) :=
    ((Seq.mp.liftTree Iteration.reverseEq).inst 128 (by decide +kernel)).inst 4 (by decide +kernel)
  have e : Seq ctx (eq 146 128) := eqMove (v.mp Seq.top.weak.weak) a.second.second rfl
  have x : Seq ctx (atIndex 144 145 128) :=
    exactAt (eqMove e a.second.first (by decide +kernel)) (by decide +kernel)
  exact t.mp (Seq.pair Seq.top.weak.weak.weak.weak
    (Seq.pair Seq.top.weak.weak.weak (Seq.pair a.first x)))

private def agree : Rule same agrees := by
  have h : Seq ctx same := Seq.top.weak.weak.weak.weak.weak
  have k : Seq ctx (imp (mem 122 70) (imp Digits.product (eq 123 122))) := by
    have t : Seq ctx (imp (mem 122 70) (imp (represents 144 145 122) (eq 123 122))) :=
      exactAt (h.second.second.second.inst 122 (by decide +kernel)) (by decide +kernel)
    have p : Seq (Digits.product::mem 122 70::ctx) Digits.product := Seq.top
    have a : Seq (Digits.product::mem 122 70::ctx) (represents 144 121 122) :=
      exactAt (eqMove arguments.first.weak.weak p (by decide +kernel)) (by decide +kernel)
    have b : Seq (Digits.product::mem 122 70::ctx) (represents 144 145 122) :=
      exactAt (eqMove arguments.second.weak.weak a (by decide +kernel)) (by decide +kernel)
    exact ((t.weak.weak.mp Seq.top.weak).mp b).intro.intro
  have d := (k.mp (Seq.top.weak : Seq ctx (mem 122 70))).mp (Seq.top : Seq ctx Digits.product)
  have q := Seq.gen 122 d.intro.intro (fresh (by decide +kernel))
  have r := Seq.gen 128 q.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 120 (Seq.gen 121 r.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def available := conj injective total

private def assigned : Rule available (imp located (ex 123 picked)) := by
  let Γ := [active,available]
  have h : Seq Γ available := Seq.top.weak
  have a : Seq Γ active := Seq.top
  have p := (Seq.mp.liftTree product).mp (Seq.pair h.second a)
  have d : Seq Γ (ex 123 picked) := by
    apply Seq.obtainEx p _ (fresh (by decide +kernel)) (by decide +kernel)
    have t : Seq (hit::Γ) hit := Seq.top
    have s := (Seq.mp.liftTree agree).mp (Seq.pair h.first.weak (Seq.pair a.weak t))
    exact Seq.witness 123 (Seq.pair t.first s)
  have m := OpenB.hide 146 d (fresh (by decide +kernel)) (by decide +kernel)
  have n := OpenB.hide 145 m (fresh (by decide +kernel)) (by decide +kernel)
  exact (OpenB.hide 144 n (fresh (by decide +kernel)) (by decide +kernel)).intro.intro.proof

private def present : Rule rowCol (imp address (imp (eq 128 4) located)) := by
  let Γ := [eq 128 4,address,rowCol]
  have r : Seq Γ rowCol := Seq.top.weak.weak
  have a : Seq Γ address := Seq.top.weak
  have e : Seq Γ (eq 128 4) := Seq.top
  have t : Seq Γ (ex 146 (conj rowCol (conj (atIndex 120 121 146) (eq 146 4)))) :=
    give 128 (Seq.pair r (Seq.pair a e)) (by decide +kernel) (by decide +kernel)
  have v : Seq Γ (ex 145 (ex 146 (conj (pairAt 120 145)
      (conj (atIndex 120 145 146) (eq 146 4))))) :=
    give 121 t (by decide +kernel) (by decide +kernel)
  have d : Seq Γ located := give 120 v (by decide +kernel) (by decide +kernel)
  exact d.intro.intro.intro.proof

private def unused : Rule (neg located) agrees := by
  let Γ := [eq 128 4,address,rowCol,neg located]
  have h : Seq Γ (neg located) := Seq.top.weak.weak.weak
  have r : Seq Γ rowCol := Seq.top.weak.weak
  have v := (((Seq.mp.liftTree present).mp r).mp (Seq.top.weak : Seq Γ address)).mp
    (Seq.top : Seq Γ (eq 128 4))
  have d : Seq Γ (all 122 (imp (mem 122 70) (imp Digits.product (eq 123 122)))) :=
    Seq.boom v h
  have q := Seq.gen 128 d.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 120 (Seq.gen 121 q.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def outside : Rule sized (imp (neg located) (ex 123 picked)) := by
  let Γ := [neg located,sized]
  have s : Seq Γ sized := Seq.top.weak
  have z : Seq Γ (ex 123 (vacuous 123)) := Alpha.convert (Seq.ax .empty) (by decide +kernel)
  have v : Seq Γ (imp (vacuous 123) (mem 123 70)) :=
    (Seq.gen 125 ((Seq.mp.liftTree GuardBounds.outputZero).mp s)
      (fresh (by decide +kernel))).inst 123 (by decide +kernel)
  have a : Seq Γ agrees := (Seq.mp.liftTree unused).mp Seq.top
  have d : Seq Γ (ex 123 picked) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 123 (Seq.pair (v.weak.mp Seq.top) a.weak)
  exact d.intro.intro.proof

def select (inj : Rule addLaw injective) : Rule arithmetic (ex 123 picked) := by
  have h : Seq [arithmetic] arithmetic := Seq.top
  have i := (Seq.mp.liftTree inj).mp h.second.first
  have a := (Seq.mp.liftTree assigned).mp (Seq.pair i h.first.second.first)
  have b := (Seq.mp.liftTree outside).mp h.first.first
  have n : Seq [neg (ex 123 picked),arithmetic] (neg located) :=
    Seq.deny (a.weak.weak.mp Seq.top) Seq.top.weak
  exact (Seq.raa (b.weak.mp n) Seq.top).intro.proof

#print axioms select

end LTF.UD1.Growth
