import LTF.U1.Geometry
import LTF.U1.Adjunction
import LTF.C.AtomicClause
import LTF.C.Growth

/-! Twenty distinct names in one internal natural. The open interface
retains only zero and the twenty successor equations. Membership and
inequality are derivations from these equations, not extra hypotheses. -/
namespace LTF.UG2.Alphabet
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Junk (clearSlots add adjoin)
set_option maxRecDepth 16384

def names : List Nat := [7,8,9,10,11,12,15,16,76,77,79,81,82,83,84,87,110,111,112,113]
def key (x : Nat) := 300+x

def pack : List Formula → Formula
  | [] => eq 6 6
  | p::ps => conj p (pack ps)

def conditions := pack [
  vacuous 307, succAt 307 308, succAt 308 309,
  succAt 309 310, succAt 310 311, succAt 311 312,
  succAt 312 315, succAt 315 316, succAt 316 376,
  succAt 376 377, succAt 377 379, succAt 379 381,
  succAt 381 382, succAt 382 383, succAt 383 384,
  succAt 384 387, succAt 387 410, succAt 410 411,
  succAt 411 412, succAt 412 413, succAt 413 6]

private def tick : Nat → Nat
  | 0 => 307
  | 1 => 308
  | 2 => 309
  | 3 => 310
  | 4 => 311
  | 5 => 312
  | 6 => 315
  | 7 => 316
  | 8 => 376
  | 9 => 377
  | 10 => 379
  | 11 => 381
  | 12 => 382
  | 13 => 383
  | 14 => 384
  | 15 => 387
  | 16 => 410
  | 17 => 411
  | 18 => 412
  | 19 => 413
  | _ => 6

private theorem index (x : Nat) (h : x ∈ names) :
    names.idxOf x < 20 ∧ tick (names.idxOf x) = key x := by
  simp [names] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem away (i : Nat) : tick i ≠ 7 := by
  unfold tick
  split <;> decide

private def zero : Seq [conditions] (vacuous 307) :=
  (Seq.top : Seq [conditions] conditions).first

private def nextAt : (i : Nat) → i < 20 → Seq [conditions] (succAt (tick i) (tick (i+1)))
  | 0, _ => (Seq.top : Seq [conditions] conditions).second.first
  | 1, _ => (Seq.top : Seq [conditions] conditions).second.second.first
  | 2, _ => (Seq.top : Seq [conditions] conditions).second.second.second.first
  | 3, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.first
  | 4, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.first
  | 5, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.first
  | 6, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.first
  | 7, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.first
  | 8, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.first
  | 9, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.first
  | 10, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.second.first
  | 11, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.second.second.first
  | 12, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.second.second.second.first
  | 13, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  | 14, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  | 15, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  | 16, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  | 17, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  | 18, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  | 19, _ => (Seq.top : Seq [conditions] conditions).second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.second.first
  | n+20, h => False.elim (by omega)

private def readAt (z i : Nat) (h : i < 20) : Seq [conditions]
    (iff (mem z (tick (i+1))) (imp (neg (mem z (tick i))) (eq z (tick i)))) := by
  simpa only [succAt,change,iff,conj,↓reduceIte,if_neg (away i),if_neg (away (i+1))]
    using (nextAt i h).inst z rfl

private def earlier (i : Nat) : (j : Nat) → i < j → j ≤ 20 →
    Seq [conditions] (mem (tick i) (tick j))
  | 0, h, _ => False.elim (by omega)
  | j+1, h, b => by
    have u := (readAt (tick i) j (by omega)).second
    by_cases e : i = j
    · subst j
      exact u.mp (Seq.intro (Seq.ax (.refl (tick i))))
    · have m := earlier i j (by omega) (by omega)
      exact u.mp (Seq.intro (Seq.boom m.weak Seq.top))

def memKey (x : Nat) (h : x ∈ names) : Rule conditions (mem (key x) 6) := by
  have a := index x h
  have d := earlier (names.idxOf x) 20 a.1 (by decide +kernel)
  rw [a.2] at d
  exact d.intro.proof

private def noMember (y : Nat) : Seq [conditions] (neg (mem y y)) := by
  have d : Seq [conditions] (all 20 (neg (mem 20 20))) :=
    Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)
  simpa only [change,↓reduceIte] using d.inst y rfl

def neKey (x y : Nat) (hx : x ∈ names) (hy : y ∈ names) (h : x ≠ y) :
    Rule conditions (neg (eq (key x) (key y))) := by
  have a := index x hx
  have b := index y hy
  have k : key x ≠ key y := by unfold key; omega
  have z : names.idxOf x ≠ names.idxOf y := by
    intro e
    exact k (a.2.symm.trans ((congrArg tick e).trans b.2))
  let Γ := [eq (key x) (key y),conditions]
  have e : Seq Γ (eq (key x) (key y)) := Seq.top
  have m : Seq Γ (mem (key y) (key y)) := by
    by_cases v : names.idxOf x < names.idxOf y
    · have d := earlier (names.idxOf x) (names.idxOf y) v (by omega)
      rw [a.2,b.2] at d
      simpa only [change,↓reduceIte,if_neg (Ne.symm k)] using eqMove e d.weak rfl
    · have d := earlier (names.idxOf y) (names.idxOf x) (by omega) (by omega)
      rw [a.2,b.2] at d
      simpa only [change,↓reduceIte,if_neg (Ne.symm k)] using eqMove e d.weak rfl
  exact (Seq.deny m (noMember (key y)).weak).intro.proof

private def natAt (i : Nat) := Statement.inductiveAtZero.change 0 i

private def origin : Seq [conditions] (natAt 307) := by
  have t : Seq [conditions] (Induction.base Statement.inductiveAtZero) :=
    Seq.mp.liftTree Induction.natBase
  have h : Seq [conditions] (imp (vacuous 307) (natAt 307)) := t.inst 307 (by decide +kernel)
  exact h.mp zero

private def progress : Seq [conditions] (Induction.step Statement.inductiveAtZero) :=
  Seq.mp.liftTree Induction.natStep

private def nat1 : Seq [conditions] (natAt 308) := by
  have t : Seq [conditions] (imp (natAt 307) (all 5 (imp (succAt 307 5) (natAt 5)))) :=
    progress.inst 307 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 307 308) (natAt 308)) :=
    (t.mp origin).inst 308 (by decide +kernel)
  exact q.mp (nextAt 0 (by decide +kernel))

private def nat2 : Seq [conditions] (natAt 309) := by
  have t : Seq [conditions] (imp (natAt 308) (all 5 (imp (succAt 308 5) (natAt 5)))) :=
    progress.inst 308 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 308 309) (natAt 309)) :=
    (t.mp nat1).inst 309 (by decide +kernel)
  exact q.mp (nextAt 1 (by decide +kernel))

private def nat3 : Seq [conditions] (natAt 310) := by
  have t : Seq [conditions] (imp (natAt 309) (all 5 (imp (succAt 309 5) (natAt 5)))) :=
    progress.inst 309 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 309 310) (natAt 310)) :=
    (t.mp nat2).inst 310 (by decide +kernel)
  exact q.mp (nextAt 2 (by decide +kernel))

private def nat4 : Seq [conditions] (natAt 311) := by
  have t : Seq [conditions] (imp (natAt 310) (all 5 (imp (succAt 310 5) (natAt 5)))) :=
    progress.inst 310 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 310 311) (natAt 311)) :=
    (t.mp nat3).inst 311 (by decide +kernel)
  exact q.mp (nextAt 3 (by decide +kernel))

private def nat5 : Seq [conditions] (natAt 312) := by
  have t : Seq [conditions] (imp (natAt 311) (all 5 (imp (succAt 311 5) (natAt 5)))) :=
    progress.inst 311 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 311 312) (natAt 312)) :=
    (t.mp nat4).inst 312 (by decide +kernel)
  exact q.mp (nextAt 4 (by decide +kernel))

private def nat6 : Seq [conditions] (natAt 315) := by
  have t : Seq [conditions] (imp (natAt 312) (all 5 (imp (succAt 312 5) (natAt 5)))) :=
    progress.inst 312 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 312 315) (natAt 315)) :=
    (t.mp nat5).inst 315 (by decide +kernel)
  exact q.mp (nextAt 5 (by decide +kernel))

private def nat7 : Seq [conditions] (natAt 316) := by
  have t : Seq [conditions] (imp (natAt 315) (all 5 (imp (succAt 315 5) (natAt 5)))) :=
    progress.inst 315 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 315 316) (natAt 316)) :=
    (t.mp nat6).inst 316 (by decide +kernel)
  exact q.mp (nextAt 6 (by decide +kernel))

private def nat8 : Seq [conditions] (natAt 376) := by
  have t : Seq [conditions] (imp (natAt 316) (all 5 (imp (succAt 316 5) (natAt 5)))) :=
    progress.inst 316 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 316 376) (natAt 376)) :=
    (t.mp nat7).inst 376 (by decide +kernel)
  exact q.mp (nextAt 7 (by decide +kernel))

private def nat9 : Seq [conditions] (natAt 377) := by
  have t : Seq [conditions] (imp (natAt 376) (all 5 (imp (succAt 376 5) (natAt 5)))) :=
    progress.inst 376 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 376 377) (natAt 377)) :=
    (t.mp nat8).inst 377 (by decide +kernel)
  exact q.mp (nextAt 8 (by decide +kernel))

private def nat10 : Seq [conditions] (natAt 379) := by
  have t : Seq [conditions] (imp (natAt 377) (all 5 (imp (succAt 377 5) (natAt 5)))) :=
    progress.inst 377 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 377 379) (natAt 379)) :=
    (t.mp nat9).inst 379 (by decide +kernel)
  exact q.mp (nextAt 9 (by decide +kernel))

private def nat11 : Seq [conditions] (natAt 381) := by
  have t : Seq [conditions] (imp (natAt 379) (all 5 (imp (succAt 379 5) (natAt 5)))) :=
    progress.inst 379 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 379 381) (natAt 381)) :=
    (t.mp nat10).inst 381 (by decide +kernel)
  exact q.mp (nextAt 10 (by decide +kernel))

private def nat12 : Seq [conditions] (natAt 382) := by
  have t : Seq [conditions] (imp (natAt 381) (all 5 (imp (succAt 381 5) (natAt 5)))) :=
    progress.inst 381 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 381 382) (natAt 382)) :=
    (t.mp nat11).inst 382 (by decide +kernel)
  exact q.mp (nextAt 11 (by decide +kernel))

private def nat13 : Seq [conditions] (natAt 383) := by
  have t : Seq [conditions] (imp (natAt 382) (all 5 (imp (succAt 382 5) (natAt 5)))) :=
    progress.inst 382 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 382 383) (natAt 383)) :=
    (t.mp nat12).inst 383 (by decide +kernel)
  exact q.mp (nextAt 12 (by decide +kernel))

private def nat14 : Seq [conditions] (natAt 384) := by
  have t : Seq [conditions] (imp (natAt 383) (all 5 (imp (succAt 383 5) (natAt 5)))) :=
    progress.inst 383 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 383 384) (natAt 384)) :=
    (t.mp nat13).inst 384 (by decide +kernel)
  exact q.mp (nextAt 13 (by decide +kernel))

private def nat15 : Seq [conditions] (natAt 387) := by
  have t : Seq [conditions] (imp (natAt 384) (all 5 (imp (succAt 384 5) (natAt 5)))) :=
    progress.inst 384 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 384 387) (natAt 387)) :=
    (t.mp nat14).inst 387 (by decide +kernel)
  exact q.mp (nextAt 14 (by decide +kernel))

private def nat16 : Seq [conditions] (natAt 410) := by
  have t : Seq [conditions] (imp (natAt 387) (all 5 (imp (succAt 387 5) (natAt 5)))) :=
    progress.inst 387 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 387 410) (natAt 410)) :=
    (t.mp nat15).inst 410 (by decide +kernel)
  exact q.mp (nextAt 15 (by decide +kernel))

private def nat17 : Seq [conditions] (natAt 411) := by
  have t : Seq [conditions] (imp (natAt 410) (all 5 (imp (succAt 410 5) (natAt 5)))) :=
    progress.inst 410 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 410 411) (natAt 411)) :=
    (t.mp nat16).inst 411 (by decide +kernel)
  exact q.mp (nextAt 16 (by decide +kernel))

private def nat18 : Seq [conditions] (natAt 412) := by
  have t : Seq [conditions] (imp (natAt 411) (all 5 (imp (succAt 411 5) (natAt 5)))) :=
    progress.inst 411 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 411 412) (natAt 412)) :=
    (t.mp nat17).inst 412 (by decide +kernel)
  exact q.mp (nextAt 17 (by decide +kernel))

private def nat19 : Seq [conditions] (natAt 413) := by
  have t : Seq [conditions] (imp (natAt 412) (all 5 (imp (succAt 412 5) (natAt 5)))) :=
    progress.inst 412 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 412 413) (natAt 413)) :=
    (t.mp nat18).inst 413 (by decide +kernel)
  exact q.mp (nextAt 18 (by decide +kernel))

private def nat20 : Seq [conditions] (natAt 6) := by
  have t : Seq [conditions] (imp (natAt 413) (all 5 (imp (succAt 413 5) (natAt 5)))) :=
    progress.inst 413 (by decide +kernel)
  have q : Seq [conditions] (imp (succAt 413 6) (natAt 6)) :=
    (t.mp nat19).inst 6 (by decide +kernel)
  exact q.mp (nextAt 19 (by decide +kernel))

def num : Rule conditions AtomicClause.num :=
  (Alpha.convert nat20 (q := AtomicClause.num) (by decide +kernel)).intro.proof

private def toSucc : Rule (add 60 60 65) (succAt 60 65) := by
  let p := add 60 60 65
  have h : Seq [p] p := Seq.top
  have u : Seq [p] (conj (imp (mem 7 60) (mem 7 65))
      (imp (mem 7 65) (imp (neg (mem 7 60)) (eq 7 60)))) :=
    h.second.inst 7 (by decide +kernel)
  have y : Seq [p] (imp (imp (neg (mem 7 60)) (eq 7 60)) (mem 7 65)) := by
    apply Seq.intro
    let Δ := [neg (mem 7 65),imp (neg (mem 7 60)) (eq 7 60),p]
    have n : Seq Δ (neg (mem 7 65)) := Seq.top
    have v : Seq Δ (imp (neg (mem 7 60)) (eq 7 60)) := Seq.top.weak
    have m : Seq Δ (neg (mem 7 60)) := Seq.deny (u.first.weak.weak.weak.mp Seq.top) n.weak
    exact Seq.raa h.first.weak.weak (eqMove (v.mp m) n rfl)
  exact (Seq.gen 7 (Seq.pair u.second y) (clearSlots (by decide +kernel))).intro.proof

private def oneMore : Seq [] (all 60 (ex 65 (succAt 60 65))) := by
  have h : Seq [] (ex 65 (add 60 60 65)) :=
    (Seq.mp.liftTree adjoin).spec.inst 60 (by decide +kernel)
  exact ⟨Tree.generalize 60 ((Stage.liftEx 65 toSucc).mp h.proof)⟩

private def empty : Seq [] (ex 307 (vacuous 307)) :=
  Alpha.convert (Seq.ax .empty) (by decide +kernel)

private def succ1 : Seq [] (ex 308 (succAt 307 308)) :=
  Alpha.convert (oneMore.inst 307 (by decide +kernel)) (by decide +kernel)

private def succ2 : Seq [] (ex 309 (succAt 308 309)) :=
  Alpha.convert (oneMore.inst 308 (by decide +kernel)) (by decide +kernel)

private def succ3 : Seq [] (ex 310 (succAt 309 310)) :=
  Alpha.convert (oneMore.inst 309 (by decide +kernel)) (by decide +kernel)

private def succ4 : Seq [] (ex 311 (succAt 310 311)) :=
  Alpha.convert (oneMore.inst 310 (by decide +kernel)) (by decide +kernel)

private def succ5 : Seq [] (ex 312 (succAt 311 312)) :=
  Alpha.convert (oneMore.inst 311 (by decide +kernel)) (by decide +kernel)

private def succ6 : Seq [] (ex 315 (succAt 312 315)) :=
  Alpha.convert (oneMore.inst 312 (by decide +kernel)) (by decide +kernel)

private def succ7 : Seq [] (ex 316 (succAt 315 316)) :=
  Alpha.convert (oneMore.inst 315 (by decide +kernel)) (by decide +kernel)

private def succ8 : Seq [] (ex 376 (succAt 316 376)) :=
  Alpha.convert (oneMore.inst 316 (by decide +kernel)) (by decide +kernel)

private def succ9 : Seq [] (ex 377 (succAt 376 377)) :=
  Alpha.convert (oneMore.inst 376 (by decide +kernel)) (by decide +kernel)

private def succ10 : Seq [] (ex 379 (succAt 377 379)) :=
  Alpha.convert (oneMore.inst 377 (by decide +kernel)) (by decide +kernel)

private def succ11 : Seq [] (ex 381 (succAt 379 381)) :=
  Alpha.convert (oneMore.inst 379 (by decide +kernel)) (by decide +kernel)

private def succ12 : Seq [] (ex 382 (succAt 381 382)) :=
  Alpha.convert (oneMore.inst 381 (by decide +kernel)) (by decide +kernel)

private def succ13 : Seq [] (ex 383 (succAt 382 383)) :=
  Alpha.convert (oneMore.inst 382 (by decide +kernel)) (by decide +kernel)

private def succ14 : Seq [] (ex 384 (succAt 383 384)) :=
  Alpha.convert (oneMore.inst 383 (by decide +kernel)) (by decide +kernel)

private def succ15 : Seq [] (ex 387 (succAt 384 387)) :=
  Alpha.convert (oneMore.inst 384 (by decide +kernel)) (by decide +kernel)

private def succ16 : Seq [] (ex 410 (succAt 387 410)) :=
  Alpha.convert (oneMore.inst 387 (by decide +kernel)) (by decide +kernel)

private def succ17 : Seq [] (ex 411 (succAt 410 411)) :=
  Alpha.convert (oneMore.inst 410 (by decide +kernel)) (by decide +kernel)

private def succ18 : Seq [] (ex 412 (succAt 411 412)) :=
  Alpha.convert (oneMore.inst 411 (by decide +kernel)) (by decide +kernel)

private def succ19 : Seq [] (ex 413 (succAt 412 413)) :=
  Alpha.convert (oneMore.inst 412 (by decide +kernel)) (by decide +kernel)

private def succ20 : Seq [] (ex 6 (succAt 413 6)) :=
  Alpha.convert (oneMore.inst 413 (by decide +kernel)) (by decide +kernel)

private def context : List Formula := [
  succAt 413 6, succAt 412 413, succAt 411 412,
  succAt 410 411, succAt 387 410, succAt 384 387,
  succAt 383 384, succAt 382 383, succAt 381 382,
  succAt 379 381, succAt 377 379, succAt 376 377,
  succAt 316 376, succAt 315 316, succAt 312 315,
  succAt 311 312, succAt 310 311, succAt 309 310,
  succAt 308 309, succAt 307 308, vacuous 307]

private def allFacts : Seq context conditions := by
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak.weak)
  apply Seq.pair (Seq.top.weak.weak)
  apply Seq.pair (Seq.top.weak)
  apply Seq.pair (Seq.top)
  exact Seq.ax (.refl 6)

def construct : Tree (Height.block (6 :: names.map key) conditions) := by
  have d : Seq [] (Height.block (6 :: names.map key) conditions) := by
    apply Seq.obtainEx empty _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ1.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ2.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ3.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ4.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ5.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ6.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ7.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ8.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ9.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ10.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ11.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ12.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ13.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ14.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ15.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ16.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ17.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ18.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ19.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree succ20.proof) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.witness 6
    apply Seq.witness 307
    apply Seq.witness 308
    apply Seq.witness 309
    apply Seq.witness 310
    apply Seq.witness 311
    apply Seq.witness 312
    apply Seq.witness 315
    apply Seq.witness 316
    apply Seq.witness 376
    apply Seq.witness 377
    apply Seq.witness 379
    apply Seq.witness 381
    apply Seq.witness 382
    apply Seq.witness 383
    apply Seq.witness 384
    apply Seq.witness 387
    apply Seq.witness 410
    apply Seq.witness 411
    apply Seq.witness 412
    apply Seq.witness 413
    exact allFacts
  exact d.proof

end LTF.UG2.Alphabet
