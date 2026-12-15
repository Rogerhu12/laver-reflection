import LTF.UG3.RankInputs
import LTF.UG3.Closed

/-! A common bound containing both named objects and all their
members. This also works for a limit stage of height omega. -/
namespace LTF.UG3.Inward.Ranks
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open RankRule (sub H)
set_option maxRecDepth 8192

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def outer := ((conj OpenB.low OpenB.domainStage).change 1 201).change 3 200
def basis := conj (Relative.model 200) (Envelope.allCuts 200)
def surround (v : Nat) := conj (mem v 200) (conj (mem 64 v)
  (conj (mem 68 v) (conj (sub 64 v) (sub 68 v))))

private def data := (RankCover.input.change 30 201).change 31 200
private def both := conj (mem 64 200) (mem 68 200)
private def pair := conj (Restriction.unordered 38 64 68 16) (mem 38 200)
private def unionAt (x y z : Nat) := conj (mem z 200) (conj (sub x z) (sub y z))
private def witness := unionAt 64 68 57
private def together := unionAt 38 57 60

private def enclose : Rule pair (imp witness (imp together (surround 60))) := by
  let Γ := [together,witness,pair]
  have a : Seq Γ pair := Seq.top.weak.weak
  have b : Seq Γ witness := Seq.top.weak
  have z : Seq Γ together := Seq.top
  have l : Seq Γ (iff (mem 64 38) (imp (neg (eq 64 64)) (eq 64 68))) :=
    a.first.inst 64 (by decide)
  have r : Seq Γ (iff (mem 68 38) (imp (neg (eq 68 64)) (eq 68 68))) :=
    a.first.inst 68 (by decide)
  have x := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 64)) Seq.top))
  have y := r.second.mp (Seq.intro (Seq.ax (.refl 68)))
  have u : Seq Γ (imp (mem 64 38) (mem 64 60)) := z.second.first.inst 64 (by decide)
  have v : Seq Γ (imp (mem 68 38) (mem 68 60)) := z.second.first.inst 68 (by decide)
  have i : Seq Γ (sub 64 60) := Seq.gen 16
    (Seq.intro (z.second.second.spec.weak.mp (b.second.first.spec.weak.mp Seq.top))) (fresh (by decide))
  have j : Seq Γ (sub 68 60) := Seq.gen 16
    (Seq.intro (z.second.second.spec.weak.mp (b.second.second.spec.weak.mp Seq.top))) (fresh (by decide))
  exact (Seq.pair z.first (Seq.pair (u.mp x) (Seq.pair (v.mp y) (Seq.pair i j)))).intro.intro.intro.proof

private def covering : Rule data (imp both (ex 54 (surround 54))) := by
  let Γ := [both,data]
  have h : Seq Γ data := Seq.top.weak
  have a : Seq Γ (imp ((RankPair.input.change 30 201).change 31 200)
      (RankPair.result.change 31 200)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 RankPair.derive))).inst 201
      (by decide)).inst 200 (by decide)
  have b : Seq Γ (imp data (RankCover.result.change 31 200)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 RankCover.derive))).inst 201
      (by decide)).inst 200 (by decide)
  have m : Seq Γ (imp both (ex 38 pair)) :=
    ((a.mp h.first).inst 64 (by decide)).inst 68 (by decide)
  have v : Seq Γ (imp both (ex 60 (unionAt 64 68 60))) :=
    ((b.mp h).inst 64 (by decide)).inst 68 (by decide)
  have u : Seq Γ (imp (conj (mem 38 200) (mem 57 200)) (ex 60 together)) :=
    ((b.mp h).inst 38 (by decide)).inst 57 (by decide)
  have w : Seq Γ (ex 57 witness) := Alpha.convert (v.mp Seq.top) (by decide)
  have s : Seq Γ (ex 60 (surround 60)) := by
    apply Seq.obtainEx (m.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx w.weak _ (fresh (by decide)) (by decide)
    let Δ := witness::pair::Γ
    have x : Seq Δ pair := Seq.top.weak
    have y : Seq Δ witness := Seq.top
    apply Seq.obtainEx (u.weak.weak.mp (Seq.pair x.second y.first)) _ (fresh (by decide)) (by decide)
    exact Seq.witness 60 ((((Seq.mp.liftTree enclose).mp x.weak).mp y.weak).mp Seq.top)
  have k : Seq Γ (ex 54 (surround 54)) := Alpha.convert s (by decide)
  exact k.intro.intro.proof

def setup : Rule outer (imp (mem 64 200) (imp (mem 68 200)
    (conj basis (ex 54 (surround 54))))) := by
  let Γ := [mem 68 200,mem 64 200,outer]
  have h : Seq Γ outer := Seq.top.weak.weak
  have m : Seq Γ (imp outer (Relative.model 200)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 Relative.rankModel))).inst 201
      (by decide)).inst 200 (by decide)
  have g : Seq Γ (imp outer (ex H data)) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize 30 Square.rankWitness))).inst 201
      (by decide)).inst 200 (by decide)
  have e : Seq Γ (imp data (Envelope.allCuts 200)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 Envelope.universal))).inst 201
      (by decide)).inst 200 (by decide)
  have a : Seq Γ both := Seq.pair Seq.top.weak Seq.top
  have y : Seq Γ (conj basis (ex 54 (surround 54))) := by
    apply Seq.obtainEx (g.mp h) _ (fresh (by decide)) (by decide)
    exact Seq.pair (Seq.pair (m.mp h).weak (e.weak.mp Seq.top))
      (((Seq.mp.liftTree covering).mp Seq.top).mp a.weak)
  exact y.intro.intro.intro.proof

end LTF.UG3.Inward.Ranks
