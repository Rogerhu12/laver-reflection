import LTF.D.Top

/-! Derive the first six coordinates from a coded column and its
endpoints. The strict inequality at the upper cap uses index 5 < H. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (column)

variable {n : Nat} {Γ : Context n} {H s U x y t : Term n}

def reported (H s U t : Term n) : Form n :=
  .and (.lt (num 5) H) (.and (column H s U) (readF s U H t))

def aligned (s U x y : Term n) (j : Nat) : Form n :=
  .and (readF s U (num j) y) (.lt x y)

theorem shiftReported (h : Proof Γ (reported H s U t)) :
    Proof (raiseCtx Γ) (reported H.lift s.lift U.lift t.lift) :=
  .pair (shiftLess h.fst) (.pair (shiftColumn h.snd.fst) (shiftRead h.snd.snd))

theorem shiftAligned {j : Nat} (h : Proof Γ (aligned s U x y j)) :
    Proof (raiseCtx Γ) (aligned s.lift U.lift x.lift y.lift j) :=
  .pair (shiftRead h.fst) (shiftLess h.snd)

theorem numeralBound (j l : Nat) (e : j ≤ l) (h : Proof Γ (.lt (num l) H)) :
    Proof Γ (.lt (num j) H) := by
  induction e with
  | refl => exact h
  | step e ih =>
    exact ih (ltTrans (rightLt (selfNext _) (sym (.base (.numeral _)))) h)

theorem align {j : Nat} (r : Proof Γ (readings s U (num j) x y)) :
    Proof Γ (aligned s U x y (j+1)) := by
  have v := Proof.replace (readF s.lift U.lift (var 0) y.lift)
    (sym (Proof.base (Γ := Γ) (.numeral j)))
  simp only [Form.inst, readSub, Term.sub, unplug] at v
  exact .pair (v r.snd.fst) r.snd.snd

theorem following (j : Nat) (e : j ≤ 5) (h : Proof Γ (reported H s U t))
    (r : Proof Γ (readF s U (num j) x)) :
    Proof Γ (.ex (aligned s.lift U.lift x.lift (var 0) (j+1))) := by
  apply withWitness (nextAt h.snd.fst (numeralBound j 5 e h.fst) r)
  exact align (j := j) (.here _ _)

def start : Form 5 :=
  .and (reported (var 4) (var 3) (var 2) (var 0))
    (readF (var 3) (var 2) (num 0) (var 1))

/-- Slots 4 through 0 hold the five freshly extracted coordinates.
The marked endpoints play no role in the digit or order predicates. -/
def picked : Band 10 :=
  ⟨num 0,num 0,var 7,var 6,var 4,var 3,var 2,var 1,var 0,var 5⟩

def result : Form 10 :=
  .and (picked.digits (var 8)) (.and picked.inc (.lt picked.f picked.cap))

def values : Form 5 := .ex (.ex (.ex (.ex (.ex result))))

theorem extract : Proof [] (.imp start values) := by
  have g := Proof.here start []
  have h0 : Proof [start] (reported (var 4) (var 3) (var 2) (var 0)) := g.fst
  have a0 : Proof [start] (readF (var 3) (var 2) (num 0) (var 1)) := g.snd
  apply Proof.intro
  let Δ0 := [start]
  let p1 := aligned (var 4 : Term 6) (var 3) (var 2) (var 0) 1
  apply withWitness (following 0 (by decide) h0 a0)
  let Δ1 := p1 :: raiseCtx Δ0
  have h1 := (shiftReported h0).more p1
  have v1 := Proof.here p1 (raiseCtx Δ0)
  let p2 := aligned (var 5 : Term 7) (var 4) (var 1) (var 0) 2
  apply withWitness (following 1 (by decide) h1 v1.fst)
  let Δ2 := p2 :: raiseCtx Δ1
  have h2 := (shiftReported h1).more p2
  have v2 := Proof.here p2 (raiseCtx Δ1)
  let p3 := aligned (var 6 : Term 8) (var 5) (var 1) (var 0) 3
  apply withWitness (following 2 (by decide) h2 v2.fst)
  let Δ3 := p3 :: raiseCtx Δ2
  have h3 := (shiftReported h2).more p3
  have v3 := Proof.here p3 (raiseCtx Δ2)
  let p4 := aligned (var 7 : Term 9) (var 6) (var 1) (var 0) 4
  apply withWitness (following 3 (by decide) h3 v3.fst)
  let Δ4 := p4 :: raiseCtx Δ3
  have h4 := (shiftReported h3).more p4
  have v4 := Proof.here p4 (raiseCtx Δ3)
  let p5 := aligned (var 8 : Term 10) (var 7) (var 1) (var 0) 5
  apply withWitness (following 4 (by decide) h4 v4.fst)
  let Δ5 := p5 :: raiseCtx Δ4
  have h5 := (shiftReported h4).more p5
  have v5 := Proof.here p5 (raiseCtx Δ4)
  have z := beforeTop h5.snd.fst h5.snd.snd h5.fst v5.fst
  have w0 := (shiftRead ((shiftRead ((shiftRead ((shiftRead ((shiftRead a0).more p1)).more p2)).more p3)).more p4)).more p5
  have w1 := (shiftAligned ((shiftAligned ((shiftAligned ((shiftAligned v1).more p2)).more p3)).more p4)).more p5
  have w2 := (shiftAligned ((shiftAligned ((shiftAligned v2).more p3)).more p4)).more p5
  have w3 := (shiftAligned ((shiftAligned v3).more p4)).more p5
  have w4 := (shiftAligned v4).more p5
  have digits : Proof Δ5 (picked.digits (var 8)) :=
    .pair w0 (.pair w1.fst (.pair w2.fst (.pair w3.fst (.pair w4.fst v5.fst))))
  have inc : Proof Δ5 picked.inc :=
    .pair w1.snd (.pair w2.snd (.pair w3.snd (.pair w4.snd v5.snd)))
  exact .pair digits (.pair inc z)

def sentence : Form 0 := close (Form.imp start values)

theorem proof : PA sentence := closeProof extract

end LTF.D.Internal.Coordinates
