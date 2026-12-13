import LTF.UG2.NumberCodes

/-! Adapted for G14 from UG3/CodeClosure.lean.
    Every code in the least generated language belongs to any set
    containing the naturals and closed under ordered pairing. This
    statement applies to internal syntax of arbitrary finite arity. -/
namespace LTF.UG2.CodeClosure
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Ordered (op)
open SyntaxTags (label)
set_option maxRecDepth 8192

def naturals := all 60 (imp (natAt 60) (mem 60 8))
def paired := all 60 (all 61 (all 62 (imp (conj (mem 60 8) (mem 61 8))
  (imp (op 62 60 61) (mem 62 8)))))
def contains := all 60 (imp (mem 60 7) (mem 60 8))
def input := conj naturals (conj paired (conj (natAt 6) AtomicClause.lang))

private def mark (k p a : Nat) := ex 15 (conj (label k) (op p 15 a))
private def binary (k : Nat) := ex 14 (conj (op 14 50 51) (mark k 52 14))
private def accepts (k : Nat) := all 15 (imp (label k) (mem 15 8))
private def between := all 60 (imp (mem 60 6) (mem 60 8))
private def guard (a b : Nat) (r : Formula) := conj (mem 50 a) (conj (mem 51 b) r)
private def ternary (a b : Nat) (r : Formula) :=
  all 50 (all 51 (all 52 (imp (guard a b r) (mem 52 8))))
private def atoms := ternary 6 6 (imp (neg (binary 0)) (binary 1))
private def unary := all 50 (all 52 (imp (conj (mem 50 8) (mark 2 52 50)) (mem 52 8)))
private def arrows := ternary 8 8 (binary 3)
private def quantified := ternary 6 8 (binary 4)
private def generated := conj atoms (conj unary (conj arrows quantified))

private def accept (k : Nat) (d : Rule (label k) (natAt 15)) : Rule naturals (accepts k) := by
  have h : Seq [naturals] naturals := Seq.top
  have t : Seq [naturals] (imp (natAt 15) (mem 15 8)) := h.inst 15 (by decide)
  have u : Seq [label k,naturals] (label k) := Seq.top
  have z := t.weak.mp ((Seq.mp.liftTree d).mp u)
  exact (Seq.gen 15 z.intro (fresh (by decide))).intro.proof

private def binaryInput (k : Nat) := conj (conj paired (accepts k))
  (conj (mem 50 8) (mem 51 8))

private def double (k : Nat) (f : Fresh 14 [binary k,binaryInput k])
    (g : Fresh 15 [conj (op 14 50 51) (mark k 52 14),binary k,binaryInput k]) :
    Rule (binaryInput k) (imp (binary k) (mem 52 8)) := by
  let Γ := [binary k,binaryInput k]
  have h : Seq Γ (binaryInput k) := Seq.top.weak
  have a : Seq Γ (imp (conj (mem 50 8) (mem 51 8))
      (imp (op 14 50 51) (mem 14 8))) :=
    ((h.first.first.inst 50 (by decide)).inst 51 (by decide)).inst 14 (by decide)
  have b : Seq Γ (imp (conj (mem 15 8) (mem 14 8))
      (imp (op 52 15 14) (mem 52 8))) :=
    ((h.first.first.inst 15 (by decide)).inst 14 (by decide)).inst 52 (by decide)
  have d : Seq Γ (mem 52 8) := by
    apply Seq.obtainEx (Seq.top (p := binary k)) _ f (by decide)
    let inner := conj (op 14 50 51) (mark k 52 14)
    have x : Seq (inner::Γ) inner := Seq.top
    have y := (a.weak.mp h.second.weak).mp x.first
    apply Seq.obtainEx x.second _ g (by decide)
    have t : Seq (conj (label k) (op 52 15 14)::inner::Γ)
        (conj (label k) (op 52 15 14)) := Seq.top
    have m := h.first.second.spec.weak.weak.mp t.first
    exact (b.weak.weak.mp (Seq.pair m y.weak)).mp t.second
  exact d.intro.intro.proof

private def common := conj naturals (conj paired between)

private def basic : Rule common atoms := by
  let p := guard 6 6 (imp (neg (binary 0)) (binary 1))
  let Γ := [p,common]
  have h : Seq Γ common := Seq.top.weak
  have u : Seq Γ p := Seq.top
  have m : Seq Γ (imp (mem 50 6) (mem 50 8)) := h.second.second.inst 50 (by decide)
  have n : Seq Γ (imp (mem 51 6) (mem 51 8)) := h.second.second.inst 51 (by decide)
  have args := Seq.pair (m.mp u.first) (n.mp u.second.first)
  have a := (Seq.mp.liftTree (accept 0 n0)).mp h.first
  have b := (Seq.mp.liftTree (accept 1 n1)).mp h.first
  have l := (Seq.mp.liftTree (double 0 (fresh (by decide)) (fresh (by decide)))).mp (Seq.pair (Seq.pair h.second.first a) args)
  have r := (Seq.mp.liftTree (double 1 (fresh (by decide)) (fresh (by decide)))).mp (Seq.pair (Seq.pair h.second.first b) args)
  have x : Seq (neg (mem 52 8)::Γ) (neg (binary 0)) :=
    Seq.deny (l.weak.weak.mp Seq.top) Seq.top.weak
  have t := Seq.raa (r.weak.mp (u.second.second.weak.mp x)) Seq.top
  exact (Seq.gen 50 (Seq.gen 51 (Seq.gen 52 t.intro (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))).intro.proof

private def negated : Rule common unary := by
  let p := conj (mem 50 8) (mark 2 52 50)
  let Γ := [p,common]
  have h : Seq Γ common := Seq.top.weak
  have u : Seq Γ p := Seq.top
  have a := (Seq.mp.liftTree (accept 2 n2)).mp h.first
  have b : Seq Γ (imp (conj (mem 15 8) (mem 50 8))
      (imp (op 52 15 50) (mem 52 8))) :=
    ((h.second.first.inst 15 (by decide)).inst 50 (by decide)).inst 52 (by decide)
  have d : Seq Γ (mem 52 8) := by
    apply Seq.obtainEx u.second _ (fresh (by decide)) (by decide)
    have w : Seq (conj (label 2) (op 52 15 50)::Γ) (conj (label 2) (op 52 15 50)) := Seq.top
    exact (b.weak.mp (Seq.pair (a.spec.weak.mp w.first) u.first.weak)).mp w.second
  exact (Seq.gen 50 (Seq.gen 52 d.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def implies : Rule common arrows := by
  let p := guard 8 8 (binary 3)
  have h : Seq [p,common] common := Seq.top.weak
  have u : Seq [p,common] p := Seq.top
  have a := (Seq.mp.liftTree (accept 3 n3)).mp h.first
  have z := Seq.pair (Seq.pair h.second.first a) (Seq.pair u.first u.second.first)
  have t := ((Seq.mp.liftTree (double 3 (fresh (by decide)) (fresh (by decide)))).mp z).mp u.second.second
  exact (Seq.gen 50 (Seq.gen 51 (Seq.gen 52 t.intro (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))).intro.proof

private def quantifiedAt : Rule common quantified := by
  let p := guard 6 8 (binary 4)
  have h : Seq [p,common] common := Seq.top.weak
  have u : Seq [p,common] p := Seq.top
  have m : Seq [p,common] (imp (mem 50 6) (mem 50 8)) := h.second.second.inst 50 (by decide)
  have a := (Seq.mp.liftTree (accept 4 n4)).mp h.first
  have z := Seq.pair (Seq.pair h.second.first a) (Seq.pair (m.mp u.first) u.second.first)
  have t := ((Seq.mp.liftTree (double 4 (fresh (by decide)) (fresh (by decide)))).mp z).mp u.second.second
  exact (Seq.gen 50 (Seq.gen 51 (Seq.gen 52 t.intro (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))).intro.proof

private def complete : Rule common generated :=
  both basic (both negated (both implies quantifiedAt))

def bounded : Rule input contains := by
  have h : Seq [input] input := Seq.top
  have l := h.second.second.second
  have s : Seq [input] (all 8 (imp generated contains)) :=
    (Seq.mp.liftTree (Alpha.sound 96 _ _ (by decide))).mp l.second
  have e := (Seq.mp.liftTree initial).mp h.second.second.first
  have d : Seq [input] between :=
    Seq.gen 60 (Seq.intro (h.first.spec.weak.mp (e.spec.weak.mp Seq.top))) (fresh (by decide))
  have k := (Seq.mp.liftTree complete).mp (Seq.pair h.first (Seq.pair h.second.first d))
  exact (s.spec.mp k).intro.proof

end LTF.UG2.CodeClosure
