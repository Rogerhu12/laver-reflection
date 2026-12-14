import LTF.UG2.Alphabet
import LTF.UG2.Assignment
import LTF.C.Quantified

/-! Four named parameters in an internal assignment. Each update preserves
the coordinates already fixed, even when some values coincide. Agreement
then transports all four coordinates in one comparison of truth sets. -/
namespace LTF.UG2.TupleTransport
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Junk (clearSlots)
open EntryCanon (query)
open AtomicClause (maps)
open Alphabet (key)
set_option maxRecDepth 16384

def entries (s a b c d : Nat) :=
  conj (query s (key 110) a) (conj (query s (key 111) b)
    (conj (query s (key 112) c) (query s (key 113) d)))

def domain := conj (mem 510 3) (conj (mem 511 3) (conj (mem 512 3) (mem 513 3)))
def edges := conj (query 5 510 610) (conj (query 5 511 611)
  (conj (query 5 512 612) (query 5 513 613)))

def answer := conj (maps 210 6 3) (conj (entries 210 510 511 512 513)
  (conj (maps 211 6 4) (conj (entries 211 610 611 612 613)
    (all 22 (imp (mem 22 7) (iff (query 8 22 210) (query 9 22 211)))))))

private def freshMap : Rule (mem 510 3) (ex 240 (maps 240 6 3)) := by
  have t := Tree.generalize 50 (Tree.generalize 212 Assignment.seed)
  have a : Seq [] (imp (mem 510 3) (ex 210 (maps 210 6 3))) :=
    ((Seq.mp.liftTree t).inst 3 (by decide +kernel)).inst 510 (by decide +kernel)
  have b : Seq [] (imp (mem 510 3) (ex 240 (maps 240 6 3))) :=
    Alpha.convert a (by decide +kernel)
  exact b.proof

private def stepBody (s i a t : Nat) :=
  conj (maps t 6 3) (conj (Assignment.off i s t) (query t i a))
private def step (s i a t : Nat) :=
  imp (conj (maps s 6 3) (conj (mem i 6) (mem a 3))) (ex t (stepBody s i a t))

private def changes : Tree (all 210 (all 211 (all 212 (step 210 211 212 213)))) := by
  have t := Tree.generalize 50 (Tree.generalize 210 (Tree.generalize 211
    (Tree.generalize 212 Assignment.update)))
  have r : Seq [] (all 210 (all 211 (all 212 (step 210 211 212 213)))) :=
    (Seq.mp.liftTree t).inst 3 (by decide +kernel)
  exact r.proof

private def step0 : Tree (step 240 410 510 241) := by
  have d : Seq [] (step 240 410 510 213) :=
    (((Seq.mp.liftTree changes).inst 240 (by decide +kernel)).inst 410 (by decide +kernel)).inst 510 (by decide +kernel)
  have e : Seq [] (step 240 410 510 241) := Alpha.convert d (by decide +kernel)
  exact e.proof

private def step1 : Tree (step 241 411 511 242) := by
  have d : Seq [] (step 241 411 511 213) :=
    (((Seq.mp.liftTree changes).inst 241 (by decide +kernel)).inst 411 (by decide +kernel)).inst 511 (by decide +kernel)
  have e : Seq [] (step 241 411 511 242) := Alpha.convert d (by decide +kernel)
  exact e.proof

private def step2 : Tree (step 242 412 512 243) := by
  have d : Seq [] (step 242 412 512 213) :=
    (((Seq.mp.liftTree changes).inst 242 (by decide +kernel)).inst 412 (by decide +kernel)).inst 512 (by decide +kernel)
  have e : Seq [] (step 242 412 512 243) := Alpha.convert d (by decide +kernel)
  exact e.proof

private def step3 : Tree (step 243 413 513 10) := by
  have d : Seq [] (step 243 413 513 213) :=
    (((Seq.mp.liftTree changes).inst 243 (by decide +kernel)).inst 413 (by decide +kernel)).inst 513 (by decide +kernel)
  have e : Seq [] (step 243 413 513 10) := Alpha.convert d (by decide +kernel)
  exact e.proof

private def source := conj (maps 10 6 3) (entries 10 510 511 512 513)

private def assign : Rule (conj Alphabet.conditions domain) (ex 10 source) := by
  let Γ := [conj Alphabet.conditions domain]
  have b : Seq Γ (conj Alphabet.conditions domain) := Seq.top
  have e := (Seq.mp.liftTree freshMap).mp b.second.first
  have r : Seq Γ (ex 10 source) := by
    apply Seq.obtainEx e _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Γ0 := maps 240 6 3 :: Γ
    have m0 : Seq Γ0 (maps 240 6 3) := Seq.top
    have b0 : Seq Γ0 (conj Alphabet.conditions domain) := b.weak
    have i0 := (Seq.mp.liftTree (Alphabet.memKey 110 (by decide +kernel))).mp b0.first
    have e0 := (Seq.mp.liftTree step0).mp
      (Seq.pair m0 (Seq.pair i0 b0.second.first))
    apply Seq.obtainEx e0 _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Γ1 := stepBody 240 410 510 241 :: Γ0
    have m1 : Seq Γ1 (stepBody 240 410 510 241) := Seq.top
    have q10 := m1.second.second
    have b1 : Seq Γ1 (conj Alphabet.conditions domain) := b.weak.weak
    have i1 := (Seq.mp.liftTree (Alphabet.memKey 111 (by decide +kernel))).mp b1.first
    have e1 := (Seq.mp.liftTree step1).mp
      (Seq.pair m1.first (Seq.pair i1 b1.second.second.first))
    apply Seq.obtainEx e1 _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Γ2 := stepBody 241 411 511 242 :: Γ1
    have m2 : Seq Γ2 (stepBody 241 411 511 242) := Seq.top
    have q21 := m2.second.second
    have n20 := (Seq.mp.liftTree (Alphabet.neKey 110 111
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).mp b1.first
    have v20 : Seq Γ2 (imp (conj (neg (eq 410 411)) (query 241 410 510))
        (query 242 410 510)) :=
      (m2.second.first.inst 410 (by decide +kernel)).inst 510 (by decide +kernel)
    have q20 := v20.mp (Seq.pair n20.weak q10.weak)
    have b2 : Seq Γ2 (conj Alphabet.conditions domain) := b.weak.weak.weak
    have i2 := (Seq.mp.liftTree (Alphabet.memKey 112 (by decide +kernel))).mp b2.first
    have e2 := (Seq.mp.liftTree step2).mp
      (Seq.pair m2.first (Seq.pair i2 b2.second.second.second.first))
    apply Seq.obtainEx e2 _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Γ3 := stepBody 242 412 512 243 :: Γ2
    have m3 : Seq Γ3 (stepBody 242 412 512 243) := Seq.top
    have q32 := m3.second.second
    have n30 := (Seq.mp.liftTree (Alphabet.neKey 110 112
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).mp b2.first
    have v30 : Seq Γ3 (imp (conj (neg (eq 410 412)) (query 242 410 510))
        (query 243 410 510)) :=
      (m3.second.first.inst 410 (by decide +kernel)).inst 510 (by decide +kernel)
    have q30 := v30.mp (Seq.pair n30.weak q20.weak)
    have n31 := (Seq.mp.liftTree (Alphabet.neKey 111 112
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).mp b2.first
    have v31 : Seq Γ3 (imp (conj (neg (eq 411 412)) (query 242 411 511))
        (query 243 411 511)) :=
      (m3.second.first.inst 411 (by decide +kernel)).inst 511 (by decide +kernel)
    have q31 := v31.mp (Seq.pair n31.weak q21.weak)
    have b3 : Seq Γ3 (conj Alphabet.conditions domain) := b.weak.weak.weak.weak
    have i3 := (Seq.mp.liftTree (Alphabet.memKey 113 (by decide +kernel))).mp b3.first
    have e3 := (Seq.mp.liftTree step3).mp
      (Seq.pair m3.first (Seq.pair i3 b3.second.second.second.second))
    apply Seq.obtainEx e3 _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Γ4 := stepBody 243 413 513 10 :: Γ3
    have m4 : Seq Γ4 (stepBody 243 413 513 10) := Seq.top
    have q43 := m4.second.second
    have n40 := (Seq.mp.liftTree (Alphabet.neKey 110 113
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).mp b3.first
    have v40 : Seq Γ4 (imp (conj (neg (eq 410 413)) (query 243 410 510))
        (query 10 410 510)) :=
      (m4.second.first.inst 410 (by decide +kernel)).inst 510 (by decide +kernel)
    have q40 := v40.mp (Seq.pair n40.weak q30.weak)
    have n41 := (Seq.mp.liftTree (Alphabet.neKey 111 113
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).mp b3.first
    have v41 : Seq Γ4 (imp (conj (neg (eq 411 413)) (query 243 411 511))
        (query 10 411 511)) :=
      (m4.second.first.inst 411 (by decide +kernel)).inst 511 (by decide +kernel)
    have q41 := v41.mp (Seq.pair n41.weak q31.weak)
    have n42 := (Seq.mp.liftTree (Alphabet.neKey 112 113
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).mp b3.first
    have v42 : Seq Γ4 (imp (conj (neg (eq 412 413)) (query 243 412 512))
        (query 10 412 512)) :=
      (m4.second.first.inst 412 (by decide +kernel)).inst 512 (by decide +kernel)
    have q42 := v42.mp (Seq.pair n42.weak q32.weak)
    exact Seq.witness 10 (Seq.pair m4.first
      (Seq.pair q40 (Seq.pair q41 (Seq.pair q42 q43))))
  exact r.intro.proof

private def assumptions := conj Alphabet.conditions (conj (maps 5 3 4)
  (conj AtomicClause.bundle (conj domain edges)))

private def selected := conj (maps 10 6 3) (conj (entries 10 510 511 512 513)
  (conj (maps 11 6 4) (conj (entries 11 610 611 612 613) AtomicClause.agreement)))

private def choosePair : Rule assumptions (ex 10 (ex 11 selected)) := by
  have a : Seq [assumptions] assumptions := Seq.top
  have s := (Seq.mp.liftTree assign).mp (Seq.pair a.first a.second.second.second.first)
  have r : Seq [assumptions] (ex 10 (ex 11 selected)) := by
    apply Seq.obtainEx s _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have x : Seq [source,assumptions] source := Seq.top
    have h := (Seq.mp.liftTree Quantified.agree).mp a.second.second.first
    apply Seq.obtainEx (h.spec.weak.mp x.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Γ := [AtomicClause.comparison,source,assumptions]
    have t : Seq Γ AtomicClause.comparison := Seq.top
    have b : Seq Γ assumptions := a.weak.weak
    have y : Seq Γ source := x.weak
    have c := (((Seq.mp.liftTree Coordinate.coordinate).mp y.first.first.second).mp
      b.second.first.first.second).mp t.second.first
    have d := b.second.second.second.first
    have e := b.second.second.second.second
    have i0 := (Seq.mp.liftTree (Alphabet.memKey 110 (by decide +kernel))).mp b.first
    have u0 : Seq Γ (imp (conj (mem 410 6) (conj (mem 510 3)
        (conj (query 10 410 510) (query 5 510 610)))) (query 11 410 610)) :=
      ((c.inst 410 (by decide +kernel)).inst 510 (by decide +kernel)).inst 610 (by decide +kernel)
    have q0 := u0.mp (Seq.pair i0 (Seq.pair d.first
      (Seq.pair y.second.first e.first)))
    have i1 := (Seq.mp.liftTree (Alphabet.memKey 111 (by decide +kernel))).mp b.first
    have u1 : Seq Γ (imp (conj (mem 411 6) (conj (mem 511 3)
        (conj (query 10 411 511) (query 5 511 611)))) (query 11 411 611)) :=
      ((c.inst 411 (by decide +kernel)).inst 511 (by decide +kernel)).inst 611 (by decide +kernel)
    have q1 := u1.mp (Seq.pair i1 (Seq.pair d.second.first
      (Seq.pair y.second.second.first e.second.first)))
    have i2 := (Seq.mp.liftTree (Alphabet.memKey 112 (by decide +kernel))).mp b.first
    have u2 : Seq Γ (imp (conj (mem 412 6) (conj (mem 512 3)
        (conj (query 10 412 512) (query 5 512 612)))) (query 11 412 612)) :=
      ((c.inst 412 (by decide +kernel)).inst 512 (by decide +kernel)).inst 612 (by decide +kernel)
    have q2 := u2.mp (Seq.pair i2 (Seq.pair d.second.second.first
      (Seq.pair y.second.second.second.first e.second.second.first)))
    have i3 := (Seq.mp.liftTree (Alphabet.memKey 113 (by decide +kernel))).mp b.first
    have u3 : Seq Γ (imp (conj (mem 413 6) (conj (mem 513 3)
        (conj (query 10 413 513) (query 5 513 613)))) (query 11 413 613)) :=
      ((c.inst 413 (by decide +kernel)).inst 513 (by decide +kernel)).inst 613 (by decide +kernel)
    have q3 := u3.mp (Seq.pair i3 (Seq.pair d.second.second.second
      (Seq.pair y.second.second.second.second e.second.second.second)))
    have z : Seq Γ (entries 11 610 611 612 613) :=
      Seq.pair q0 (Seq.pair q1 (Seq.pair q2 q3))
    exact Seq.witness 10 (Seq.witness 11 (Seq.pair y.first (Seq.pair y.second
      (Seq.pair t.first (Seq.pair z t.second.second)))))
  exact r.intro.proof

def transfer : Rule (conj Alphabet.conditions (conj (maps 5 3 4)
    (conj AtomicClause.bundle (conj domain edges)))) (ex 210 (ex 211 answer)) := by
  have t : Seq [assumptions] (ex 10 (ex 11 selected)) :=
    (Seq.mp.liftTree choosePair).mp Seq.top
  have a : Seq [assumptions] (ex 210 (ex 211 answer)) :=
    (Seq.mp.liftTree (Alpha.sound 60 (ex 10 (ex 11 selected))
      (ex 210 (ex 211 answer)) (by decide +kernel))).mp t
  exact a.intro.proof

end LTF.UG2.TupleTransport
