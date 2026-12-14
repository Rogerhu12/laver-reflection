import LTF.UG1.LimitParts

namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)
set_option maxRecDepth 8192

private def trans := Endpoint.trans
private def down (a : Nat) := all 42 (imp (mem 42 a) (trans 42))
private def le (x y : Nat) := imp (neg (mem x y)) (eq x y)
private def linear (a : Nat) := all 43 (all 44 (imp (conj (mem 43 a) (mem 44 a))
  (imp (neg (le 43 44)) (mem 44 43))))
private def ordinal (a : Nat) := conj (trans a) (conj (down a) (linear a))
private def limitAt (a : Nat) := conj (ordinal a) (conj (neg (vacuous a))
  (all 71 (imp (mem 71 a) (ex 72 (conj (mem 72 a) (mem 71 72))))))
private def natural (x : Nat) := Statement.inductiveAtZero.change 0 x
private def contains (a : Nat) := conj (mem 74 a) (all 75 (iff (mem 75 74) (natural 75)))
private def above (a : Nat) := ex 74 (contains a)

private def ordAt : Rule (ordinal 82) (imp (mem 83 82) (ordinal 83)) := by
  let Γ := [mem 83 82,ordinal 82]
  have h : Seq Γ (ordinal 82) := Seq.top.weak
  have a : Seq Γ (imp (mem 83 82) (trans 83)) := h.second.first.inst 83 (by decide +kernel)
  have t : Seq Γ (imp (mem 83 82) (all 41 (imp (mem 41 83) (mem 41 82)))) :=
    h.first.inst 83 (by decide +kernel)
  have u := t.mp Seq.top
  have v : Seq Γ (imp (mem 42 83) (mem 42 82)) := u.inst 42 (by decide +kernel)
  have w : Seq Γ (imp (mem 43 83) (mem 43 82)) := u.inst 43 (by decide +kernel)
  have z : Seq Γ (imp (mem 44 83) (mem 44 82)) := u.inst 44 (by decide +kernel)
  have d : Seq Γ (down 83) :=
    Seq.gen 42 (Seq.intro (h.second.first.spec.weak.mp (v.weak.mp Seq.top))) (fresh (by decide +kernel))
  have l : Seq Γ (linear 83) := by
    apply Seq.gen 43 _ (fresh (by decide +kernel))
    apply Seq.gen 44 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact h.second.second.spec.spec.weak.mp
      (Seq.pair (w.weak.mp Seq.top.first) (z.weak.mp Seq.top.second))
  exact (Seq.pair (a.mp Seq.top) (Seq.pair d l)).intro.intro.proof

private def isLimit : Rule (ordinal 82) (imp (mem 83 82) (imp (full 83) (limitAt 83))) := by
  let Γ := [full 83,mem 83 82,ordinal 82]
  have h : Seq Γ (full 83) := Seq.top
  have o : Seq Γ (ordinal 83) := ((Seq.mp.liftTree ordAt).mp Seq.top.weak.weak).mp Seq.top.weak
  have n : Seq Γ (neg (vacuous 83)) := by
    have e : Seq Γ (extend 83 83) := h.inst 83 (by decide +kernel)
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide +kernel)
    let r := conj (mem 72 83) (imp (mem 83 83) (mem 83 72))
    have v : Seq (r::Γ) r := Seq.top
    exact Seq.deny v.first.weak ((Seq.top (p := vacuous 83)).inst 72 (by decide +kernel))
  have s : Seq Γ (all 71 (imp (mem 71 83) (ex 72 (conj (mem 72 83) (mem 71 72))))) := by
    apply Seq.gen 71 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.obtainEx h.spec.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 72 (Seq.pair Seq.top.first (Seq.top.second.mp Seq.top.weak))
  exact (Seq.pair o (Seq.pair n s)).intro.intro.intro.proof

/-- A natural ordinal is either empty or has a last member. -/
private def finite : Tree (Induction.result (neg (full 0))) := by
  have a : Seq [vacuous 4] (neg (full 4)) := by
    have h : Seq [full 4,vacuous 4] (full 4) := Seq.top
    have v : Seq [full 4,vacuous 4] (vacuous 4) := Seq.top.weak
    have k : Seq [full 4,vacuous 4] (extend 4 4) := h.inst 4 (by decide +kernel)
    have m : Seq [full 4,vacuous 4] (mem 4 4) := by
      apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
      exact Seq.boom Seq.top.first (v.weak.inst 72 (by decide +kernel))
    exact Seq.deny m (v.inst 4 (by decide +kernel))
  let Γ := [succAt 4 5,neg (full 4),natural 4]
  have h : Seq Γ (succAt 4 5) := Seq.top
  have u : Seq Γ (iff (mem 4 5) (le 4 4)) := h.inst 4 (by decide +kernel)
  have v : Seq Γ (iff (mem 72 5) (imp (neg (mem 72 4)) (eq 72 4))) := h.inst 72 (by decide +kernel)
  have n : Seq Γ (neg (mem 4 4)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 4 (by decide +kernel)
  have t : Seq Γ (imp (natural 4) (transitive 4)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 4 (by decide +kernel)
  have w : Seq Γ (imp (mem 72 4) (all 2 (imp (mem 2 72) (mem 2 4)))) :=
    (t.mp Seq.top.weak.weak).inst 72 (by decide +kernel)
  have l : Seq Γ (imp (mem 72 4) (imp (mem 4 72) (mem 4 4))) :=
    Seq.intro ((w.weak.mp Seq.top).inst 4 (by decide +kernel))
  have b : Seq Γ (neg (full 5)) := by
    have e : Seq (full 5::Γ) (extend 4 5) := (Seq.top (p := full 5)).inst 4 (by decide +kernel)
    apply Seq.deny _ n.weak
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide +kernel)
    let r := conj (mem 72 5) (imp (mem 4 5) (mem 4 72))
    have g : Seq (r::full 5::Γ) r := Seq.top
    have x := g.second.mp (u.second.weak.weak.mp (Seq.intro (Seq.ax (.refl 4))))
    have y := Seq.deny ((l.weak.weak.weak.mp Seq.top).mp x.weak) n.weak.weak.weak
    exact eqMove ((v.first.weak.weak.mp g.first).mp y) x rfl
  have s := Seq.gen 5 b.intro (fresh (by decide +kernel))
  have z := Induction.guardedProof (neg (full 0)) ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact (z.mp (Tree.generalize 4 a.intro.proof)).mp (Tree.generalize 4 s.intro.intro.proof)

private def lowFacts := conj (ordinal 82) (conj (mem 95 82)
  (conj (mem 27 82) (conj (mem 95 27) (full 95))))

private def aboveOmega : Rule lowFacts (imp (above 82) (above 27)) := by
  let Γ := [contains 82,above 82,lowFacts]
  have a : Seq Γ (contains 82) := Seq.top
  have b : Seq Γ lowFacts := Seq.top.weak.weak
  have t : Seq Γ (imp (conj (mem 74 82) (mem 95 82))
      (imp (neg (le 74 95)) (mem 95 74))) :=
    (b.first.second.second.inst 74 (by decide +kernel)).inst 95 (by decide +kernel)
  have n : Seq Γ (imp (natural 95) (neg (full 95))) :=
    (Seq.mp.liftTree finite).inst 95 (by decide +kernel)
  have z : Seq Γ (iff (mem 95 74) (natural 95)) := a.second.inst 95 (by decide +kernel)
  have r := t.mp (Seq.pair a.first b.second.first)
  have c : Seq Γ (le 74 95) :=
    Seq.raa b.second.second.second.second.weak (n.weak.mp (z.first.weak.mp (r.weak.mp Seq.top)))
  have p : Seq Γ (imp (mem 27 82) (trans 27)) := b.first.second.first.inst 27 (by decide +kernel)
  have q : Seq Γ (imp (mem 95 27) (all 41 (imp (mem 41 95) (mem 41 27)))) :=
    (p.mp b.second.second.first).inst 95 (by decide +kernel)
  have y := b.second.second.second.first
  have x : Seq Γ (imp (mem 74 95) (mem 74 27)) := (q.mp y).inst 74 (by decide +kernel)
  have e : Seq (neg (mem 74 27)::Γ) (eq 74 95) :=
    c.weak.mp (Seq.deny (x.weak.weak.mp Seq.top) Seq.top.weak)
  have m : Seq Γ (mem 74 27) := Seq.raa y.weak (eqMove e Seq.top rfl)
  have w : Seq [above 82,lowFacts] (above 27) :=
    Seq.obtainEx Seq.top (Seq.witness 74 (Seq.pair m a.second)) (fresh (by decide +kernel)) (by decide +kernel)
  exact w.intro.intro.proof

def finish : Rule (conj seed endData) limits := by
  let Γ := [conj seed endData]
  have h : Seq Γ (conj seed endData) := Seq.top
  have r := h.first.second.first
  have d := h.second
  have o : Seq Γ (ordinal 82) := fastRename r.first.first (by decide +kernel)
  have w : Seq Γ (above 82) := fastRename r.second.second.first (by decide +kernel)
  have k : Seq Γ lowFacts := Seq.pair o (Seq.pair d.first (Seq.pair d.second.first
    (Seq.pair h.first.second.second.second.second.second.second.second.first
      d.second.second.second.first)))
  have v := ((Seq.mp.liftTree aboveOmega).mp k).mp w
  have z := Seq.mp.liftTree (Δ := Γ) (Tree.generalize 83 isLimit)
  have a : Seq Γ (imp (ordinal 82) (imp (mem 27 82) (imp (full 27) (limitAt 27)))) :=
    z.inst 27 (by decide +kernel)
  have b : Seq Γ (imp (ordinal 82) (imp (mem 90 82) (imp (full 90) (limitAt 90)))) :=
    z.inst 90 (by decide +kernel)
  have f := d.second.second.second.second
  have l := ((a.mp o).mp d.second.first).mp f.first
  have u := ((b.mp o).mp d.second.second.first).mp f.second
  have g : Seq Γ limits := fastRename (Seq.pair l (Seq.pair v u)) (by decide +kernel)
  exact g.intro.proof

end LTF.UG1.Limit
