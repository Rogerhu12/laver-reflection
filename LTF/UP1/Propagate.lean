import LTF.UP1.Threshold

/-! Backwards propagation along a surviving sequence. For i+t=k the
bound at index i is 2^(t+1). The arithmetic equality is witnessed by
an addition graph and carries a strict bound when t is a successor. -/
namespace LTF.UP1.Threshold
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural)
open LTF.UP1.Add (iteration)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def nonunit := all 116 (all 110 (all 111 (imp (liveImage 116 110 111) (nontrivial 111))))

def nonunitRule : Rule Reduction.data nonunit := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have d : Seq [Reduction.data] nonunit := by
    apply Seq.gen 116 _ (fresh (by decide +kernel))
    apply Seq.gen 110 _ (fresh (by decide +kernel))
    apply Seq.gen 111 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (Seq.mp.liftTree Live.nontrivialImage).mp (Seq.pair h.weak Seq.top)
  exact d.intro.proof

def premise (k : Nat) := conj nonunit (shorter.change 0 k)
def gap (i t k : Nat) := conj (natural i) (iteration i t k)
def allLive (u : Fin 160) (i : Nat) :=
  all 110 (all 111 (imp (liveImage i 110 111) (reaches u 111)))
def invariant (t k : Nat) := all 155 (imp (succAt t 155)
  (all 115 (imp (gap 115 t k) (allLive 155 115))))

private theorem atFour : (invariant 0 124).change 0 4 = invariant 4 124 := by decide +kernel
private theorem atFive : (invariant 0 124).change 0 5 = invariant 5 124 := by decide +kernel

private def beginAt : Rule (premise 124) (Induction.base (invariant 0 124)) := by
  let Γ := [liveImage 115 110 111,gap 115 4 124,succAt 4 155,vacuous 4,premise 124]
  have h : Seq Γ (premise 124) := Seq.top.weak.weak.weak.weak
  have v : Seq Γ (liveImage 115 110 111) := Seq.top
  have a : Seq Γ (imp (liveImage 115 110 111) (nontrivial 111)) :=
    ((h.first.inst 115 (by decide)).spec).spec
  have b : Seq Γ (imp (conj (natural 111) (conj (nontrivial 111)
      (conj (vacuous 4) (succAt 4 155)))) (reaches 155 111)) :=
    recast ((Seq.mp.liftTree (Tree.generalize 156 base)).inst 4 (by decide +kernel)) (by decide +kernel)
  have t := b.mp (Seq.pair v.first.second.first (Seq.pair (a.mp v)
    (Seq.pair Seq.top.weak.weak.weak Seq.top.weak.weak)))
  have d : Seq [premise 124] (Induction.base (invariant 0 124)) := by
    rw [Induction.base, atFour]
    apply Seq.gen 4 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 155 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 115 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 110 _ (fresh (by decide +kernel))
    exact Seq.gen 111 t.intro (fresh (by decide +kernel))
  exact d.intro.proof

private def ctx := [liveImage 115 110 111,gap 115 5 124,succAt 5 155,
  succAt 4 5,invariant 4 124,natural 4,premise 124]
private def stepCtx := succAt 115 116::ctx
private def successor : Seq ctx (ex 116 (succAt 115 116)) := by
  have h : Seq ctx (gap 115 5 124) := Seq.top.weak
  have s : Seq ctx (imp (natural 115) (ex 5 (succAt 115 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 115 (by decide)
  exact Alpha.convert (s.mp h.first) (by decide)

private def move : Seq stepCtx (conj (gap 116 4 124) (mem 115 124)) := by
  have s : Seq stepCtx (succAt 115 116) := Seq.top
  have g : Seq stepCtx (gap 115 5 124) := Seq.top.weak.weak
  have b : Seq stepCtx (succAt 4 5) := Seq.top.weak.weak.weak.weak
  have n : Seq stepCtx (natural 4) := Seq.top.weak.weak.weak.weak.weak.weak
  have t := ((Seq.mp.liftTree Induction.natStep).spec.mp n).spec.mp b
  have u : Seq stepCtx (imp (succAt 115 116) (natural 116)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 115 (by decide)).mp g.first).inst 116 (by decide)
  have j := Tree.generalize 121 (Tree.generalize 122 (Tree.generalize 123
    (Tree.generalize 125 Shift.derive)))
  have m : Seq stepCtx (imp (conj (natural 115) (conj (natural 5) (conj (succAt 115 116)
      (conj (natural 4) (conj (succAt 4 5) (iteration 115 5 124))))))
      (conj (iteration 116 4 124) (mem 115 124))) :=
    recast (((((Seq.mp.liftTree j).inst 115 (by decide +kernel)).inst 116 (by decide +kernel)).inst 5
      (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have w := m.mp (Seq.pair g.first (Seq.pair t (Seq.pair s (Seq.pair n (Seq.pair b g.second)))))
  exact Seq.pair (Seq.pair (u.mp s) w.first) w.second

private def doubleBound := conj (twice 113 117) (le 117 111)
private def nextImage := conj (liveImage 116 112 113) (ex 117 doubleBound)
private def applies : Seq stepCtx (ex 112 (ex 113 nextImage)) := by
  have h : Seq stepCtx (premise 124) := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have s : Seq stepCtx (succAt 115 116) := Seq.top
  have w := (h.second.spec.mp move.second).spec.mp s
  exact w.spec.spec.mp Seq.top.weak

private def nextBound : Seq stepCtx (imp (liveImage 116 112 113) (reaches 5 113)) := by
  have k : Seq stepCtx (invariant 4 124) := Seq.top.weak.weak.weak.weak.weak
  have b : Seq stepCtx (succAt 4 5) := Seq.top.weak.weak.weak.weak
  have a : Seq stepCtx (imp (succAt 4 5) (all 115 (imp (gap 115 4 124) (allLive 5 115)))) :=
    recast (k.inst 5 (by decide +kernel)) (by decide +kernel)
  have t : Seq stepCtx (imp (gap 116 4 124) (allLive 5 116)) :=
    recast ((a.mp b).inst 116 (by decide +kernel)) (by decide +kernel)
  exact recast (((t.mp move.first).inst 112 (by decide +kernel)).inst 113
      (by decide +kernel)) (by decide +kernel)

private def stepConclusion : Seq stepCtx (reaches 155 111) := by
  have a : Seq stepCtx (liveImage 115 110 111) := Seq.top.weak
  have b : Seq stepCtx (succAt 5 155) := Seq.top.weak.weak.weak
  have k : Seq stepCtx (succAt 4 5) := Seq.top.weak.weak.weak.weak
  have n : Seq stepCtx (natural 4) := Seq.top.weak.weak.weak.weak.weak.weak
  have t := ((Seq.mp.liftTree Induction.natStep).spec.mp n).spec.mp k
  have j := Tree.generalize 156 (Tree.generalize 121 (Tree.generalize 122 advance))
  have m : Seq stepCtx (imp (conj (natural 5) (conj (succAt 5 155)
      (conj (natural 111) (conj (natural 113) (conj (twice 113 117)
        (conj (le 117 111) (reaches 5 113))))))) (reaches 155 111)) :=
    recast ((((Seq.mp.liftTree j).inst 5 (by decide +kernel)).inst 113 (by decide +kernel)).inst 117
      (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx applies _ (fresh (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
  let Γ := nextImage::ex 113 nextImage::stepCtx
  have v : Seq Γ nextImage := Seq.top
  have w := nextBound.weak.weak.mp v.first
  apply Seq.obtainEx v.second _ (fresh (by decide +kernel)) (by decide +kernel)
  have y : Seq (doubleBound::Γ) doubleBound := Seq.top
  exact m.weak.weak.weak.mp (Seq.pair t.weak.weak.weak (Seq.pair b.weak.weak.weak
    (Seq.pair a.first.second.first.weak.weak.weak (Seq.pair v.first.first.second.first.weak
      (Seq.pair y.first (Seq.pair y.second w.weak))))))

private def step : Rule (premise 124) (Induction.onNaturals (invariant 0 124)) := by
  have d : Seq [premise 124] (Induction.onNaturals (invariant 0 124)) := by
    rw [Induction.onNaturals, atFour, atFive]
    apply Seq.gen 4 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 155 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 115 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 110 _ (fresh (by decide +kernel))
    apply Seq.gen 111 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact Seq.obtainEx successor stepConclusion (fresh (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

def propagate : Rule (premise 124) (Induction.result (invariant 0 124)) := by
  have h : Seq [premise 124] (premise 124) := Seq.top
  have b := (Seq.mp.liftTree beginAt).mp h
  have k := (Seq.mp.liftTree step).mp h
  have i := Induction.guardedProof (invariant 0 124)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact (((Seq.mp.liftTree i).mp b).mp k).intro.proof

end LTF.UP1.Threshold
