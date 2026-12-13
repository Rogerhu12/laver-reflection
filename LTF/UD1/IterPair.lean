import LTF.UD1.Seed

/-! A history may be extended by one Kuratowski pair. To read the
result backwards one needs injectivity of its two coordinates, even
for a diagonal pair. All three set descriptions use B's doubletons. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Iteration
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open LTF.U1.Arithmetic (le addLaw mulLaw powLaw laws)

open Restriction (unordered)

def either (p q : Formula) := imp (neg p) q

variable {Γ : List Formula} {p q r : Formula}

def splitOr (u : Seq Γ (either p q)) (v : Seq (p::Γ) r) (w : Seq (q::Γ) r) :
    Seq Γ r :=
  Seq.raa (w.intro.weak.mp (u.weak.mp (Seq.deny (v.intro.weak.weak.mp Seq.top) Seq.top.weak)))
    Seq.top

def contractOr (d : Seq Γ (either p p)) : Seq Γ p := Seq.raa (d.weak.mp Seq.top) Seq.top

def reverseEq : Tree (all 80 (all 81 (imp (eq 80 81) (eq 81 80)))) := by
  have e : Seq [eq 80 81] (eq 80 81) := Seq.top
  have h : Seq [eq 80 82,eq 80 81] (eq 81 82) := eqMove e.weak Seq.top rfl
  have g : Seq [eq 80 81] (imp (eq 80 80) (eq 81 80)) :=
    (Seq.gen 82 h.intro (fresh (by decide))).inst 80 (by decide)
  exact Tree.generalize 80 (Tree.generalize 81 (g.mp (Seq.ax (.refl 80))).intro.proof)

def two (v x y : Nat) := unordered v x y 166
def parts (w i a : Nat) := conj (two 164 i i) (conj (two 165 i a) (two w 164 165))
def K (w i a : Nat) := ex 164 (ex 165 (parts w i a))
def cell (f i a : Nat) := ex 163 (conj (mem 163 f) (K 163 i a))

def makePair : Tree (all 20 (all 21 (ex 22 (K 22 20 21)))) := by
  have s : Seq [] (ex 164 (two 164 20 20)) :=
    Alpha.convert (((Seq.ax .pair).inst 20 (by decide)).inst 20 (by decide)) (by decide)
  have t : Seq [] (ex 165 (two 165 20 21)) :=
    Alpha.convert (((Seq.ax .pair).inst 20 (by decide)).inst 21 (by decide)) (by decide)
  have u : Seq [] (ex 22 (two 22 164 165)) :=
    Alpha.convert (((Seq.ax .pair).inst 164 (by decide)).inst 165 (by decide)) (by decide)
  have d : Seq [] (ex 22 (K 22 20 21)) := by
    apply Seq.obtainEx s _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx t.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx u.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 22 (Seq.witness 164 (Seq.witness 165
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  exact Tree.generalize 20 (Tree.generalize 21 d.proof)

private def test (i a v : Nat) := conj (mem i v)
  (all 25 (imp (mem 25 v) (either (eq 25 i) (eq 25 a))))
private def data := parts 22 20 21
private def ctx := [mem 26 22,data]

private def classify : Rule data (all 26 (imp (mem 26 22) (test 20 21 26))) := by
  have d : Seq ctx data := Seq.top.weak
  have e : Seq ctx (iff (mem 26 22) (either (eq 26 164) (eq 26 165))) :=
    d.second.second.inst 26 (by decide)
  have q := e.first.mp (Seq.top : Seq ctx (mem 26 22))
  have h : Seq ctx (test 20 21 26) := by
    apply splitOr q
    · let Δ := eq 26 164::ctx
      have s : Seq Δ (two 26 20 20) := by
        have u : Seq Δ (imp (eq 26 164) (eq 164 26)) :=
          ((Seq.mp.liftTree reverseEq).inst 26 (by decide)).inst 164 (by decide)
        exact eqMove (u.mp Seq.top) d.first.weak (by decide)
      have m : Seq Δ (iff (mem 20 26) (either (eq 20 20) (eq 20 20))) :=
        s.inst 20 (by decide)
      have v : Seq Δ (iff (mem 25 26) (either (eq 25 20) (eq 25 20))) :=
        s.inst 25 (by decide)
      have k : Seq (mem 25 26::Δ) (eq 25 20) := contractOr (v.first.weak.mp Seq.top)
      exact Seq.pair (m.second.mp (Seq.intro (Seq.ax (.refl 20))))
        (Seq.gen 25 (Seq.intro (Seq.intro (Seq.boom k.weak Seq.top))) (fresh (by decide)))
    · let Δ := eq 26 165::ctx
      have u : Seq Δ (imp (eq 26 165) (eq 165 26)) :=
        ((Seq.mp.liftTree reverseEq).inst 26 (by decide)).inst 165 (by decide)
      have s : Seq Δ (two 26 20 21) := eqMove (u.mp Seq.top) d.second.first.weak (by decide)
      have m : Seq Δ (iff (mem 20 26) (either (eq 20 20) (eq 20 21))) :=
        s.inst 20 (by decide)
      have v : Seq Δ (iff (mem 25 26) (either (eq 25 20) (eq 25 21))) :=
        s.inst 25 (by decide)
      exact Seq.pair (m.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 20)) Seq.top)))
        (Seq.gen 25 v.first (fresh (by decide)))
  exact (Seq.gen 26 h.intro (fresh (by decide))).intro.proof

private def view := all 20 (all 21 (imp (K 22 20 21)
  (all 26 (imp (mem 26 22) (test 20 21 26)))))

private def readPair : Tree view :=
  Tree.generalize 20 (Tree.generalize 21
    (forgetOne 164 (by decide) (forgetOne 165 (by decide) classify)))

private def outer := [data,ex 165 data,K 22 20 21]
private def common := mem 165 22
private def second : Tree (all 20 (all 21 (imp (K 22 20 21)
    (ex 26 (conj (mem 26 22) (mem 21 26)))))) := by
  have p : Seq outer data := Seq.top
  have e : Seq outer (iff common (either (eq 165 164) (eq 165 165))) :=
    p.second.second.inst 165 (by decide)
  have k : Seq outer (iff (mem 21 165) (either (eq 21 20) (eq 21 21))) :=
    p.second.first.inst 21 (by decide)
  have u : Seq [K 22 20 21] (ex 26 (conj (mem 26 22) (mem 21 26))) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact give 165 (Seq.pair (e.second.mp (Seq.intro (Seq.ax (.refl 165))))
      (k.second.mp (Seq.intro (Seq.ax (.refl 21))))) (by decide) rfl
  exact Tree.generalize 20 (Tree.generalize 21 u.intro.proof)

private def first : Rule (K 22 20 21) (imp (K 22 23 24) (eq 20 23)) := by
  let Δ := [K 22 23 24,K 22 20 21]
  have p : Seq Δ (K 22 20 21) := Seq.top.weak
  have v : Seq Δ (imp (K 22 23 24) (all 26 (imp (mem 26 22) (test 23 24 26)))) :=
    ((Seq.mp.liftTree readPair).inst 23 (by decide)).inst 24 (by decide)
  have g : Seq Δ (imp (mem 164 22) (test 23 24 164)) :=
    (v.mp Seq.top).inst 164 (by decide)
  have t : Seq Δ (eq 20 23) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Θ := data::ex 165 data::Δ
    have h : Seq Θ data := Seq.top
    have a : Seq Θ (iff (mem 164 22) (either (eq 164 164) (eq 164 165))) :=
      h.second.second.inst 164 (by decide)
    have b : Seq Θ (iff (mem 23 164) (either (eq 23 20) (eq 23 20))) :=
      h.first.inst 23 (by decide)
    have m := a.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 164)) Seq.top))
    have s : Seq Θ (imp (eq 23 20) (eq 20 23)) :=
      ((Seq.mp.liftTree reverseEq).inst 23 (by decide)).inst 20 (by decide)
    exact s.mp (contractOr (b.first.mp (g.weak.weak.mp m).first))
  exact t.intro.intro.proof

private def inclusion : Rule (K 22 20 21) (imp (K 22 23 24)
    (either (eq 21 23) (eq 21 24))) := by
  let Δ := [K 22 23 24,K 22 20 21]
  have v : Seq Δ (imp (K 22 23 24) (all 26 (imp (mem 26 22) (test 23 24 26)))) :=
    ((Seq.mp.liftTree readPair).inst 23 (by decide)).inst 24 (by decide)
  have p : Seq Δ (ex 26 (conj (mem 26 22) (mem 21 26))) :=
    (Seq.mp.liftTree second).spec.spec.mp Seq.top.weak
  have d : Seq Δ (either (eq 21 23) (eq 21 24)) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    let Θ := conj (mem 26 22) (mem 21 26)::Δ
    have w : Seq Θ (conj (mem 26 22) (mem 21 26)) := Seq.top
    have g : Seq Θ (imp (mem 21 26) (either (eq 21 23) (eq 21 24))) :=
      ((v.mp Seq.top).spec.weak.mp w.first).second.inst 21 (by decide)
    exact g.mp w.second
  exact d.intro.intro.proof

def coordinates : Tree (all 22 (all 20 (all 21 (all 23 (all 24
    (imp (K 22 20 21) (imp (K 22 23 24) (conj (eq 20 23) (eq 21 24))))))))) := by
  let Δ := [K 22 23 24,K 22 20 21]
  have e : Seq Δ (eq 20 23) := ((Seq.mp.liftTree first).mp Seq.top.weak).mp Seq.top
  have a : Seq Δ (either (eq 21 23) (eq 21 24)) :=
    ((Seq.mp.liftTree inclusion).mp Seq.top.weak).mp Seq.top
  have p := Tree.generalize 20 (Tree.generalize 21
    (Tree.generalize 23 (Tree.generalize 24 inclusion)))
  have b : Seq Δ (imp (K 22 23 24) (imp (K 22 20 21)
      (either (eq 24 20) (eq 24 21)))) := by
    have w : Seq Δ (imp (K 22 90 91) (imp (K 22 20 21)
        (either (eq 91 20) (eq 91 21)))) :=
      ((((Seq.mp.liftTree p).inst 90 (by decide)).inst 91 (by decide)).inst 20
        (by decide)).inst 21 (by decide)
    have t := Seq.gen 90 (Seq.gen 91 w (fresh (by decide))) (fresh (by decide))
    exact (t.inst 23 (by decide)).inst 24 (by decide)
  have v := (b.mp (Seq.top : Seq Δ (K 22 23 24))).mp Seq.top.weak
  have s : Seq Δ (imp (eq 24 21) (eq 21 24)) :=
    ((Seq.mp.liftTree reverseEq).inst 24 (by decide)).inst 21 (by decide)
  have z : Seq Δ (imp (eq 24 23) (eq 23 24)) :=
    ((Seq.mp.liftTree reverseEq).inst 24 (by decide)).inst 23 (by decide)
  have q : Seq Δ (eq 21 24) := by
    apply splitOr a
    · apply splitOr v.weak
      · let Θ := eq 24 20::eq 21 23::Δ
        have w : Seq Θ (eq 24 23) := eqMove e.weak.weak Seq.top rfl
        have t : Seq Θ (eq 21 23) := Seq.top.weak
        exact eqMove (z.weak.weak.mp w) t rfl
      · exact s.weak.weak.mp Seq.top
    · exact Seq.top
  exact Tree.generalize 22 (Tree.generalize 20 (Tree.generalize 21
    (Tree.generalize 23 (Tree.generalize 24 (Seq.pair e q).intro.intro.proof))))

#print axioms coordinates
end LTF.UD1.Iteration
