import LTF.U1.Boundary

/-! G01. The k and k+1 binders are initially 30 and 31. Source variables
0 and 1 stay available until the original sequence and all rank data
have been copied. The only extra witnesses below are aliases. -/
namespace LTF.UG1.Copying
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open OpenB (read)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def atName {Γ : List Formula} {p : Formula} {i : Nat} (j : Nat)
    (h : Seq Γ (p.change i j)) (e : p.allowed i j = true) : Seq Γ (ex i p) := by
  have n : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (n.inst j e)

def aliases := conj (eq 31 80) (
    conj (eq 0 81) (
    conj (eq 1 82) (
    conj (eq 2 83) (
    conj (eq 3 84) (
    conj (eq 4 85) (
    conj (eq 5 86) (
    conj (eq 7 87) (
    conj (eq 8 88) (
    conj (eq 9 89) (
    conj (eq 36 90) (
    conj (eq 6 93) (
    conj (eq 33 95) (
    (eq 34 27))))))))))))))

def provide : Seq [] (Height.block names aliases) := by
  refine atName 31 ?_ (by decide +kernel)
  refine atName 0 ?_ (by decide +kernel)
  refine atName 1 ?_ (by decide +kernel)
  refine atName 2 ?_ (by decide +kernel)
  refine atName 3 ?_ (by decide +kernel)
  refine atName 4 ?_ (by decide +kernel)
  refine atName 5 ?_ (by decide +kernel)
  refine atName 7 ?_ (by decide +kernel)
  refine atName 8 ?_ (by decide +kernel)
  refine atName 9 ?_ (by decide +kernel)
  refine atName 36 ?_ (by decide +kernel)
  refine atName 6 ?_ (by decide +kernel)
  refine atName 33 ?_ (by decide +kernel)
  refine atName 34 ?_ (by decide +kernel)
  exact Seq.pair (Seq.ax (.refl 31)) (
    Seq.pair (Seq.ax (.refl 0)) (
    Seq.pair (Seq.ax (.refl 1)) (
    Seq.pair (Seq.ax (.refl 2)) (
    Seq.pair (Seq.ax (.refl 3)) (
    Seq.pair (Seq.ax (.refl 4)) (
    Seq.pair (Seq.ax (.refl 5)) (
    Seq.pair (Seq.ax (.refl 7)) (
    Seq.pair (Seq.ax (.refl 8)) (
    Seq.pair (Seq.ax (.refl 9)) (
    Seq.pair (Seq.ax (.refl 36)) (
    Seq.pair (Seq.ax (.refl 6)) (
    Seq.pair (Seq.ax (.refl 33)) (
    (Seq.ax (.refl 34)))))))))))))))

def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (ok : Alpha.check 96 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 96 p q ok)).mp d

def relevant := [StrictTail.chain, succAt 30 31, StrictTail.natural 30,
  succAt 31 0] ++ OpenB.context
def ctx := aliases :: relevant
private def a80 : Seq ctx (eq 31 80) :=
  (Seq.top (p := aliases) (Γ := relevant)).first
private def a81 : Seq ctx (eq 0 81) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.first
private def a82 : Seq ctx (eq 1 82) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.first
private def a83 : Seq ctx (eq 2 83) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.first
private def a84 : Seq ctx (eq 3 84) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.second.first
private def a85 : Seq ctx (eq 4 85) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.second.second.first
private def a86 : Seq ctx (eq 5 86) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.second.second.second.first
private def a87 : Seq ctx (eq 7 87) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.second.second.second.second.first
private def a88 : Seq ctx (eq 8 88) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.second.second.second.second.second.first
private def a89 : Seq ctx (eq 9 89) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.second.second.second.second.second.second.first
private def a90 : Seq ctx (eq 36 90) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.second.second.second.second.second.second.second.first
private def a93 : Seq ctx (eq 6 93) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.second.second.second.second.second.second.second.second.first
private def a95 : Seq ctx (eq 33 95) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.second.second.second.second.second.second.second.second.second.first
private def a27 : Seq ctx (eq 34 27) :=
  (Seq.top (p := aliases) (Γ := relevant)).second.second.second.second.second.second.second.second.second.second.second.second.second

private def s0 : Seq ctx OpenB.critical := Seq.top.weak.weak.weak.weak.weak
private def s1 : Seq ctx OpenB.start := Seq.top.weak.weak.weak.weak.weak.weak
private def s2 : Seq ctx OpenB.zeroIndex := Seq.top.weak.weak.weak.weak.weak.weak.weak
private def s3 : Seq ctx OpenB.iteration := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
private def s4 : Seq ctx OpenB.sequenceMap := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak
private def s5 : Seq ctx OpenB.sequenceDomain := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
private def s6 : Seq ctx OpenB.elementary := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
private def s7 : Seq ctx OpenB.targetStage := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
private def s8 : Seq ctx OpenB.domainStage := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
private def s9 : Seq ctx OpenB.increasing := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
private def s10 : Seq ctx OpenB.aboveω := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
private def s11 : Seq ctx OpenB.high := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
private def s12 : Seq ctx OpenB.low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
private def s13 : Seq ctx OpenB.natArg := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak

def sizes : Seq ctx (sizeFacts.change 0 30) := by
  have p : Seq ctx (succAt 30 31) := Seq.top.weak.weak
  have q : Seq ctx (succAt 31 0) := Seq.top.weak.weak.weak.weak
  have u : Seq ctx (succAt 30 80) := eqMove a80 p (by decide)
  have v : Seq ctx (succAt 80 81) := eqMove a81 (eqMove a80 q (by decide)) (by decide)
  have w : Seq ctx (succAt 81 93) := eqMove a93 (eqMove a81 s5 (by decide)) (by decide)
  have n : Seq ctx (read (B.ArithGraph.natural (81 : Fin 100))) :=
    convert (eqMove a81 s13 (by decide)) (by decide +kernel)
  have t : Seq ctx (StrictTail.natural 30) := Seq.top.weak.weak.weak
  exact Seq.pair t (Seq.pair u (Seq.pair v (Seq.pair w n)))

def stages : Seq ctx ranks := by
  have a : Seq ctx (read (B.EmbeddingFormula.limit (82 : Fin 100))) :=
    convert (eqMove a82 s12 (by decide)) (by decide +kernel)
  have b : Seq ctx (read (B.EmbeddingFormula.limit (83 : Fin 100))) :=
    convert (eqMove a83 s11 (by decide)) (by decide +kernel)
  have w : Seq ctx (read (B.EmbeddingFormula.aboveOmega (82 : Fin 100))) :=
    convert (eqMove a82 s10 (by decide)) (by decide +kernel)
  have m : Seq ctx (mem 82 83) := eqMove a83 (eqMove a82 s9 rfl) rfl
  have x : Seq ctx (read (B.EmbeddingFormula.rankStage (82 : Fin 100) 84)) :=
    convert (eqMove a84 (eqMove a82 s8 (by decide)) (by decide)) (by decide +kernel)
  have y : Seq ctx (read (B.EmbeddingFormula.rankStage (83 : Fin 100) 85)) :=
    convert (eqMove a85 (eqMove a83 s7 (by decide)) (by decide)) (by decide +kernel)
  exact Seq.pair a (Seq.pair b (Seq.pair w (Seq.pair m (Seq.pair x y))))

def embedding : Seq ctx (read (B.EmbeddingFormula.elementary (86 : Fin 100) 84 85)) := by
  have d := eqMove a86 (eqMove a85 (eqMove a84 s6 (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)
  exact convert d (by decide +kernel)

private def canon := Tree.generalize 20 (Tree.generalize 21
  (Tree.generalize 22 EntryCanon.canonical))

def sequence : Seq ctx chain := by
  have f : Seq ctx (read (B.EmbeddingFormula.mapsTo (87 : Fin 100) 93 82)) :=
    convert (eqMove a87 (eqMove a93 (eqMove a82 s4 (by decide))
      (by decide)) (by decide)) (by decide +kernel)
  have z : Seq ctx (vacuous 88) := convert (eqMove a88 s2 (by decide)) (by decide)
  have u : Seq ctx (query 87 88 89) :=
    convert (eqMove a89 (eqMove a88 (eqMove a87 s1 (by decide))
      (by decide)) (by decide)) (by decide)
  have e : Seq ctx (iff (query 87 88 89) (Descent.edge 87 88 89)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 88 (by decide)).inst 89 (by decide)
  have h : Seq ctx (read (B.EmbeddingFormula.firstMoved (86 : Fin 100) 82 89)) :=
    convert (eqMove a89 (eqMove a86 (eqMove a82 s0 (by decide))
      (by decide)) (by decide)) (by decide +kernel)
  have t : Seq ctx (all 94 (imp (mem 94 81)
      (read (B.EmbeddingFormula.iterateAt (87 : Fin 100) 86 94)))) :=
    convert (eqMove a87 (eqMove a86 (eqMove a81 s3 (by decide))
      (by decide)) (by decide)) (by decide +kernel)
  exact Seq.pair f (Seq.pair z (Seq.pair (e.first.mp u) (Seq.pair h t)))

def terminal : Seq ctx (last.change 0 30) := by
  have d : Seq ctx StrictTail.chain := Seq.top.weak
  have r0 : Seq ctx (query 87 30 95) :=
    eqMove a95 (eqMove a87 d.first.first.first.first (by decide)) (by decide)
  have t0 : Seq ctx (iff (query 87 30 95) (Descent.edge 87 30 95)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 30 (by decide)).inst 95 (by decide)
  have r1 : Seq ctx (query 87 80 27) :=
    eqMove a27 (eqMove a80 (eqMove a87 d.first.first.second.first.first (by decide)) (by decide)) (by decide)
  have t1 : Seq ctx (iff (query 87 80 27) (Descent.edge 87 80 27)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 80 (by decide)).inst 27 (by decide)
  have r2 : Seq ctx (query 87 81 90) :=
    eqMove a90 (eqMove a81 (eqMove a87 d.first.second.second.first.first (by decide)) (by decide)) (by decide)
  have t2 : Seq ctx (iff (query 87 81 90) (Descent.edge 87 81 90)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 81 (by decide)).inst 90 (by decide)
  have r3 : Seq ctx (query 86 95 27) :=
    eqMove a27 (eqMove a95 (eqMove a86 d.first.first.second.second (by decide)) (by decide)) (by decide)
  have t3 : Seq ctx (iff (query 86 95 27) (Descent.edge 86 95 27)) :=
    (((Seq.mp.liftTree canon).inst 86 (by decide)).inst 95 (by decide)).inst 27 (by decide)
  have r4 : Seq ctx (query 86 27 90) :=
    eqMove a90 (eqMove a27 (eqMove a86 d.first.second.second.second (by decide)) (by decide)) (by decide)
  have t4 : Seq ctx (iff (query 86 27 90) (Descent.edge 86 27 90)) :=
    (((Seq.mp.liftTree canon).inst 86 (by decide)).inst 27 (by decide)).inst 90 (by decide)
  have m : Seq ctx (mem 95 27) := eqMove a27 (eqMove a95 d.second.first rfl) rfl
  have n : Seq ctx (mem 27 90) := eqMove a90 (eqMove a27 d.second.second rfl) rfl
  exact Seq.pair (t0.first.mp r0) (Seq.pair (t1.first.mp r1) (Seq.pair (t2.first.mp r2)
    (Seq.pair m (Seq.pair n (Seq.pair (t3.first.mp r3) (t4.first.mp r4))))))

def body := Height.block names (seed.change 0 30)

def assemble : Seq relevant body := by
  have h : Seq ctx (seed.change 0 30) :=
    Seq.pair sizes (Seq.pair stages (Seq.pair embedding (Seq.pair sequence terminal)))
  have b : Seq ctx body :=
    Seq.witness 80 (Seq.witness 81 (Seq.witness 82 (Seq.witness 83 (Seq.witness 84 (Seq.witness 85 (Seq.witness 86 (Seq.witness 87 (Seq.witness 88 (Seq.witness 89 (Seq.witness 90 (Seq.witness 93 (Seq.witness 95 (Seq.witness 27 (h))))))))))))))
  have d := (Height.unpack names b (by decide +kernel)).intro
  exact d.mp (Seq.mp.liftTree provide.proof)

end LTF.UG1.Copying
