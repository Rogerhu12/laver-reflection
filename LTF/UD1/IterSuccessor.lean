import LTF.UD1.IterProgress

/-! Determinacy is proved at the same time as existence. In particular
no external recursion theorem is used for histories of nonstandard
length. At the comparison step only, the other graph may be longer. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Iteration
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open LTF.U1.Arithmetic (le addLaw mulLaw powLaw laws)

private def through : Rule (succAt 4 5)
    (imp (conj (N 127) (le 5 127)) (mem 4 127)) := by
  let Γ := [conj (N 127) (le 5 127),succAt 4 5]
  have h : Seq Γ (conj (N 127) (le 5 127)) := Seq.top
  have a : Seq Γ (succAt 4 5) := Seq.top.weak
  have i : Seq Γ (iff (mem 4 5) (le 4 4)) := a.inst 4 (by decide)
  have m := i.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have b : Seq Γ (imp (N 127) (transitive 127)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 127 (by decide)
  have c : Seq Γ (imp (mem 5 127) (all 2 (imp (mem 2 5) (mem 2 127)))) :=
    (b.mp h.first).inst 5 (by decide)
  have r : Seq Γ (mem 4 127) := by
    apply splitOr h.second
    · have t : Seq (mem 5 127::Γ) (imp (mem 4 5) (mem 4 127)) :=
        (c.weak.mp Seq.top).inst 4 (by decide)
      exact t.mp m.weak
    · exact eqMove Seq.top m.weak rfl
  exact r.intro.intro.proof

private def newValue (k : Kind) := conj (N 142) (conj (advance k 139 142)
  (all 143 (imp (advance k 139 143) (eq 142 143))))
private def inputs (k : Kind) := conj (succAt 4 5) (conj (N 4)
  (conj (answer k 4 139) (newValue k)))

private def forceNext (k : Kind) : Rule (inputs k) (forced k 5 142) := by
  let Γ := [cell 128 5 143,competitor k 5,inputs k]
  have h : Seq Γ (inputs k) := Seq.top.weak.weak
  have v : Seq Γ (competitor k 5) := Seq.top.weak
  have m := ((Seq.mp.liftTree through).mp h.first).mp v.first
  have l : Seq Γ (le 4 127) := Seq.intro (Seq.boom m.weak Seq.top)
  have c : Seq Γ (competitor k 4) := Seq.pair (Seq.pair v.first.first l) v.second
  have z : Seq Γ (imp (le 4 127) (ex 111 (fiber 128 4 111))) := v.second.first.inst 4 (by decide)
  have a : Seq Γ (imp (cell 128 4 111) (eq 139 111)) :=
    (h.second.second.first.second.second.spec.spec.mp c).inst 111 (by decide)
  have u : Seq Γ (imp (mem 4 127) (all 111 (imp (succAt 4 111)
      (all 114 (imp (cell 128 4 114) (all 115 (imp (cell 128 111 115)
        (advance k 114 115)))))))) := by
    cases k <;> exact v.second.second.second.inst 4 (by decide)
  have w : Seq Γ (all 114 (imp (cell 128 4 114) (all 115
      (imp (cell 128 5 115) (advance k 114 115))))) := by
    cases k <;> exact ((u.mp m).inst 5 (by decide)).mp h.first
  have x : Seq Γ (imp (cell 128 4 111) (all 115
      (imp (cell 128 5 115) (advance k 111 115)))) := by
    cases k <;> exact w.inst 111 (by decide)
  have s : Seq Γ (imp (eq 139 111) (eq 111 139)) :=
    ((Seq.mp.liftTree reverseEq).inst 139 (by decide)).inst 111 (by decide)
  have y : Seq Γ (eq 142 143) := by
    apply Seq.obtainEx (z.mp l) _ (fresh (by cases k <;> decide)) (by decide)
    let Δ := fiber 128 4 111::Γ
    have d : Seq Δ (fiber 128 4 111) := Seq.top
    have p : Seq Δ (imp (cell 128 5 143) (advance k 111 143)) := by
      cases k <;> exact (x.weak.mp d.first).inst 143 (by decide)
    have e := s.weak.mp (a.weak.mp d.first)
    have b : Seq Δ (advance k 139 143) := by
      have w := eqMove e (p.mp Seq.top.weak) (by cases k <;> decide)
      cases k <;> exact w
    exact h.second.second.second.second.second.spec.weak.mp b
  have g := Seq.gen 143 y.intro (fresh (by cases k <;> decide))
  exact (Seq.gen 127 (Seq.gen 128 g.intro (fresh (by cases k <;> decide)))
    (fresh (by cases k <;> decide))).intro.proof

private def moveEx {i j : Nat} {Γ : List Formula} {p q : Formula}
    (h : Seq Γ (ex i p)) (f : Fresh i Γ) (side : q.occurs i = false)
    (ok : q.allowed j i = true) (e : q.change j i = p) : Seq Γ (ex j q) := by
  have a : Seq (all j (neg q)::Γ) (all j (neg q)) := Seq.top
  have t : Seq (all j (neg q)::Γ) (neg (q.change j i)) := a.inst i ok
  rw [e] at t
  exact Seq.deny (Seq.gen i t (f.cons (by simp [occurs,side]))) h.weak

private def buildNext (k : Kind) : Rule (inputs k) (ex 160 (record k 160 5 142)) := by
  have h : Seq [inputs k] (inputs k) := Seq.top
  have u : Seq [inputs k] (ex 130 (record k 130 4 139)) := by
    cases k <;> exact moveEx h.second.second.first.second.first (fresh (by decide))
      (by decide) (by decide) rfl
  have a : Seq [inputs k] (ex 160 (extension 5)) :=
    (Seq.mp.liftTree appendOne).inst 5 (by decide)
  have d : Seq [inputs k] (ex 160 (record k 160 5 142)) := by
    apply Seq.obtainEx u _ (fresh (by cases k <;> decide)) (by cases k <;> decide)
    apply Seq.obtainEx a.weak _ (fresh (by cases k <;> decide)) (by cases k <;> decide)
    let Δ := [extension 5,record k 130 4 139,inputs k]
    have p : Seq Δ (record k 130 4 139) := Seq.top.weak
    have r : Seq Δ (inputs k) := Seq.top.weak.weak
    have v : Seq Δ pre := Seq.pair Seq.top (Seq.pair r.first (Seq.pair
      (Seq.pair p.first p.second.first) r.second.second.second.first))
    have t : Seq Δ (ready k) := Seq.pair v (Seq.pair p
      (Seq.pair r.second.first r.second.second.second.second.first))
    exact Seq.witness 160 ((Seq.mp.liftTree (continueRecord k)).mp t)
  exact d.intro.proof

private def makeAnswer (k : Kind) : Rule (inputs k) (test k 5) := by
  have h : Seq [inputs k] (inputs k) := Seq.top
  have p := (Seq.mp.liftTree (buildNext k)).mp h
  have f := (Seq.mp.liftTree (forceNext k)).mp h
  exact (Seq.witness 142 (Seq.pair h.second.second.second.first (Seq.pair p f))).intro.proof

def successor (k : Kind) : Rule (nextData k) (test k 5) := by
  have h : Seq [nextData k] (nextData k) := Seq.top
  have u : Seq [nextData k] (ex 139 (answer k 4 139)) := by
    cases k <;> exact moveEx h.second.second.first (fresh (by decide))
      (by decide) (by decide) rfl
  have d : Seq [nextData k] (test k 5) := by
    apply Seq.obtainEx u _ (fresh (by cases k <;> decide)) (by cases k <;> decide)
    have w : Seq [answer k 4 139,nextData k] (answer k 4 139) := Seq.top
    apply Seq.obtainEx (h.second.second.second.spec.weak.mp w.first) _
      (fresh (by cases k <;> decide)) (by cases k <;> decide)
    let Δ := [newValue k,answer k 4 139,nextData k]
    have p : Seq Δ (inputs k) := Seq.pair h.first.weak.weak (Seq.pair h.second.first.weak.weak
      (Seq.pair w.weak Seq.top))
    exact (Seq.mp.liftTree (makeAnswer k)).mp p
  exact d.intro.proof

def normalizedLaw (k : Kind) : Rule (all 140 (imp (N 140) (premise k))) (normalized k) :=
  recursion k (base k) (successor k)

#print axioms normalizedLaw
end LTF.UD1.Iteration
