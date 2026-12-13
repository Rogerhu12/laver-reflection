import LTF.UD1.IterRecursion

/-! The initial history has exactly the cell at zero, not just a
distinguished first pair. Its value agrees with the initial cell of
every competing history, regardless of the latter's endpoint. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Iteration
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open LTF.U1.Arithmetic (le addLaw mulLaw powLaw laws)

private def ctx := conj (extension 4) (conj (vacuous 130) (conj (vacuous 4) (N 142)))

private def initialClean : Rule ctx (clean 160 4) := by
  have d : Seq [ctx] ctx := Seq.top
  have n : Seq [ctx] (neg (mem 161 130)) := d.second.first.inst 161 (by decide)
  let Δ := [mem 161 160,ctx]
  have z : Seq Δ (K 161 4 142) :=
    (d.first.second.second.second.spec.weak.mp Seq.top).mp n.weak
  have a : Seq Δ (item 161 4 4 142) := Seq.pair (Seq.intro (Seq.ax (.refl 4)))
    (Seq.pair d.second.second.second.weak z)
  have b : Seq Δ (ex 163 (item 161 4 4 163)) := give 142 a (by decide) rfl
  have c : Seq Δ (acceptable 4) := give 4 b (by decide) rfl
  exact (Seq.gen 161 c.intro (fresh (by decide))).intro.proof

private def initialFiber : Rule ctx (fiber 160 4 142) := by
  have d : Seq [ctx] ctx := Seq.top
  have n : Seq [ctx] (neg (mem 163 130)) := d.second.first.inst 163 (by decide)
  have u : Seq [ctx] (neg (cell 130 4 112)) := by
    have w : Seq [ctx] (all 163 (neg (conj (mem 163 130) (K 163 4 112)))) :=
      Seq.gen 163 (Seq.deny Seq.top.first n.weak) (fresh (by decide))
    exact Seq.deny w.weak Seq.top
  have k : Seq [ctx] (imp (cell 160 4 112)
      (either (cell 130 4 112) (conj (eq 4 4) (eq 112 142)))) :=
    (d.first.second.second.first.inst 4 (by decide)).inst 112 (by decide)
  have y : Seq [cell 160 4 112,ctx] (eq 112 142) := ((k.weak.mp Seq.top).mp u.weak).second
  exact (Seq.pair d.first.first (Seq.gen 112 y.intro (fresh (by decide)))).intro.proof

private def initialSingle : Rule ctx (single 160 4) := by
  have d : Seq [ctx] ctx := Seq.top
  have n : Seq [ctx] (neg (mem 110 4)) := d.second.second.first.inst 110 (by decide)
  have s : Seq [ctx] (imp (eq 110 4) (eq 4 110)) :=
    ((Seq.mp.liftTree reverseEq).inst 110 (by decide)).inst 4 (by decide)
  have j : Seq [le 110 4,ctx] (eq 4 110) := s.weak.mp (Seq.top.mp n.weak)
  have p : Seq [le 110 4,ctx] (fiber 160 110 142) :=
    eqMove j ((Seq.mp.liftTree initialFiber).mp d).weak (by decide)
  have u : Seq [le 110 4,ctx] (ex 111 (fiber 160 110 111)) :=
    give 142 p (by decide) rfl
  exact (Seq.gen 110 u.intro (fresh (by decide))).intro.proof

private def initialRecord (k : Kind) : Rule ctx
    (imp (initial k 142) (record k 160 4 142)) := by
  let Γ := [initial k 142,ctx]
  have h : Seq Γ ctx := Seq.top.weak
  have z := h.second.second.first
  have t : Seq Γ (start k 160) := by
    have w : Seq Γ (ex 111 (conj (vacuous 4) (conj (cell 160 4 111) (initial k 111)))) := by
      cases k <;> exact give 142 (Seq.pair z (Seq.pair h.first.first Seq.top)) (by decide) rfl
    cases k <;> exact give 4 w (by decide) rfl
  have p : Seq Γ (path k 160 4) := by
    have n : Seq Γ (neg (mem 110 4)) := z.inst 110 (by decide)
    apply Seq.gen 110 _ (fresh (by cases k <;> decide))
    exact Seq.intro (Seq.boom Seq.top n.weak)
  exact (Seq.pair ((Seq.mp.liftTree initialClean).mp h)
    (Seq.pair ((Seq.mp.liftTree initialSingle).mp h)
      (Seq.pair t (Seq.pair p h.first.first)))).intro.intro.proof

private def beginAt (k : Kind) := conj (vacuous 4) (conj (N 142) (initial k 142))

private def startHistory (k : Kind) : Rule (beginAt k) (ex 160 (record k 160 4 142)) := by
  have h : Seq [beginAt k] (beginAt k) := Seq.top
  have e : Seq [beginAt k] (ex 130 (vacuous 130)) :=
    Alpha.convert (Seq.ax .empty) (by decide)
  have a : Seq [beginAt k] (ex 160 (extension 4)) :=
    (Seq.mp.liftTree appendOne).inst 4 (by decide)
  have d : Seq [beginAt k] (ex 160 (record k 160 4 142)) := by
    apply Seq.obtainEx e _ (fresh (by cases k <;> decide)) (by cases k <;> decide)
    apply Seq.obtainEx a.weak _ (fresh (by cases k <;> decide)) (by cases k <;> decide)
    let Δ := [extension 4,vacuous 130,beginAt k]
    have c : Seq Δ ctx :=
      Seq.pair Seq.top (Seq.pair Seq.top.weak (Seq.pair h.first.weak.weak h.second.first.weak.weak))
    exact Seq.witness 160 (((Seq.mp.liftTree (initialRecord k)).mp c).mp h.second.second.weak.weak)
  exact d.intro.proof

def agree : Rule (single 128 127) (imp (le 4 127)
    (imp (cell 128 4 143) (imp (cell 128 4 113) (eq 113 143)))) := by
  let Γ := [cell 128 4 113,cell 128 4 143,le 4 127,single 128 127]
  have d : Seq Γ (single 128 127) := Seq.top.weak.weak.weak
  have p : Seq Γ (imp (le 4 127) (ex 111 (fiber 128 4 111))) := d.inst 4 (by decide)
  have r : Seq Γ (eq 113 143) := by
    apply Seq.obtainEx (p.mp Seq.top.weak.weak) _ (fresh (by decide)) (by decide)
    let Δ := fiber 128 4 111::Γ
    have f : Seq Δ (fiber 128 4 111) := Seq.top
    have a : Seq Δ (imp (cell 128 4 143) (eq 143 111)) := f.second.inst 143 (by decide)
    have b : Seq Δ (imp (cell 128 4 113) (eq 113 111)) := f.second.inst 113 (by decide)
    have s : Seq Δ (imp (eq 143 111) (eq 111 143)) :=
      ((Seq.mp.liftTree reverseEq).inst 143 (by decide)).inst 111 (by decide)
    exact eqMove (s.mp (a.mp Seq.top.weak.weak)) (b.mp Seq.top.weak) rfl
  exact r.intro.intro.intro.intro.proof

private def competing (k : Kind) : Rule (vacuous 4)
    (imp (competitor k 4) (imp (cell 128 4 143) (initial k 143))) := by
  let Γ := [cell 128 4 143,competitor k 4,vacuous 4]
  have h : Seq Γ (competitor k 4) := Seq.top.weak
  have a := (((Seq.mp.liftTree agree).mp h.second.first).mp h.first.second).mp
    (Seq.top : Seq Γ (cell 128 4 143))
  have t : Seq Γ (imp (cell 128 4 111) (eq 111 143)) := by
    exact (Seq.gen 113 a (fresh (by cases k <;> decide))).inst 111 (by decide)
  have z : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have g : Seq Γ (initial k 143) := by
    apply Seq.obtainEx h.second.second.first _ (fresh (by cases k <;> decide)) (by cases k <;> decide)
    apply Seq.obtainEx Seq.top _ (fresh (by cases k <;> decide)) (by cases k <;> decide)
    let w := conj (vacuous 110) (conj (cell 128 110 111) (initial k 111))
    let Δ := w::ex 111 w::Γ
    have x : Seq Δ w := Seq.top
    have e : Seq Δ (imp (vacuous 110) (imp (vacuous 4) (eq 110 4))) :=
      ((Seq.mp.liftTree empties).inst 110 (by decide)).spec
    have p : Seq Δ (cell 128 4 111) :=
      eqMove ((e.mp x.first).mp z.weak.weak) x.second.first (by decide)
    have i := t.weak.weak.mp p
    cases k <;> exact eqMove i x.second.second (by decide)
  exact g.intro.intro.intro.proof

private def baseValue (k : Kind) := conj (N 142) (conj (initial k 142)
  (all 143 (imp (initial k 143) (eq 142 143))))

private def baseForced (k : Kind) : Rule (conj (vacuous 4) (baseValue k)) (forced k 4 142) := by
  let r := conj (vacuous 4) (baseValue k)
  let Γ := [cell 128 4 143,competitor k 4,r]
  have h : Seq Γ r := Seq.top.weak.weak
  have t : Seq Γ (initial k 143) :=
    (((Seq.mp.liftTree (competing k)).mp h.first).mp Seq.top.weak).mp Seq.top
  have y := h.second.second.second.spec.mp t
  have p := Seq.gen 143 y.intro (fresh (by cases k <;> decide))
  exact (Seq.gen 127 (Seq.gen 128 p.intro (fresh (by cases k <;> decide)))
    (fresh (by cases k <;> decide))).intro.proof

def base (k : Kind) : Rule (initialData k) (test k 4) := by
  have h : Seq [initialData k] (initialData k) := Seq.top
  have t : Seq [initialData k] (test k 4) := by
    apply Seq.obtainEx h.second _ (fresh (by cases k <;> decide)) (by cases k <;> decide)
    let Δ := [baseValue k,initialData k]
    have a : Seq Δ (baseValue k) := Seq.top
    have i := (Seq.mp.liftTree (startHistory k)).mp
      (Seq.pair h.first.weak (Seq.pair a.first a.second.first))
    have f := (Seq.mp.liftTree (baseForced k)).mp (Seq.pair h.first.weak a)
    exact Seq.witness 142 (Seq.pair a.first (Seq.pair i f))
  exact t.intro.proof

#print axioms base
end LTF.UD1.Iteration
