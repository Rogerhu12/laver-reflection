import LTF.C.GeometryMotion
import LTF.C.IterationPrefix

/-! The first moved ordinal is nonempty and has no last member.
This uses two reflection tests at the fixed points. Propagate these
properties over the actual prefix, then take the last two steps. -/
namespace LTF.C.Hilbert.C2.Geometry.LimitMotion
open Formula
open Descent (edge)
open Right (U)
set_option maxRecDepth 8192

def between (x a : Nat) := ex 21 (conj (mem x 21) (mem 21 a))
def good (a : Nat) := conj (neg (vacuous a)) (all 20 (imp (mem 20 a) (between 20 a)))
def emptyTransfer := all 16 (all 18 (imp (edge 86 16 18) (imp (vacuous 16) (vacuous 18))))
def betweenTransfer := all 16 (all 18 (all 20 (imp (edge 86 16 18)
  (imp (edge 86 20 20) (imp (between 20 18) (between 20 16))))))
def preserve := all 14 (all 16 (imp (edge 86 14 16) (imp (good 14) (good 16))))
def initialTests := conj emptyTransfer betweenTransfer
def tests := conj initialTests preserve
def result := conj (good 95) (conj (good 27) (good 90))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def hit := conj (edge 86 16 18) (mem 16 18)

def firstGood : Rule initialTests (imp (motionAt 16) (good 16)) := by
  let Γ := [motionAt 16,initialTests]
  have f : Seq Γ (motionAt 16) := Seq.top
  have a : Seq Γ initialTests := Seq.top.weak
  have d : Seq Γ (good 16) := by
    apply Seq.obtainEx f.first _ (fresh (by decide)) (by decide)
    let Δ := hit :: Γ
    have h : Seq Δ hit := Seq.top
    have z := a.first.spec.spec.weak.mp h.first
    have n : Seq Δ (neg (vacuous 16)) :=
      Seq.deny h.second.weak ((z.weak.mp Seq.top).inst 16 (by decide))
    have r := a.second.spec.spec.spec.weak.mp h.first
    have k : Seq Δ (imp (mem 20 16) (edge 86 20 20)) := f.second.weak.inst 20 (by decide)
    have w : Seq (mem 20 16::Δ) (between 20 18) := by
      let p := all 21 (neg (conj (mem 20 21) (mem 21 18)))
      have u : Seq (p::mem 20 16::Δ) p := Seq.top
      have v : Seq (mem 20 16::Δ) (conj (mem 20 16) (mem 16 18)) := Seq.pair Seq.top h.second.weak
      exact Seq.deny v.weak (u.inst 16 (by decide))
    have e := (r.weak.mp (k.weak.mp Seq.top)).mp w
    exact Seq.pair n (Seq.gen 20 e.intro (fresh (by decide)))
  exact d.intro.intro.proof

private def keep (i : Nat) := all 16 (imp (edge U i 16) (good 16))

private def initial : Rule (conj initialTests firstMotion) (Induction.base (keep 0)) := by
  let t := conj initialTests firstMotion
  let Γ := [edge U 4 16,vacuous 4,t]
  have h : Seq Γ t := Seq.top.weak.weak
  have a := (h.second.spec.mp Seq.top.weak).spec.mp Seq.top
  have d := ((Seq.mp.liftTree firstGood).mp h.first).mp a
  have u := Seq.gen 16 d.intro (fresh (by decide +kernel))
  exact (Seq.gen 4 u.intro (fresh (by decide +kernel))).intro.proof

private def steps : Rule (conj preserve RestrictedPoints.fullPoints) (Induction.step (keep 0)) := by
  let t := conj preserve RestrictedPoints.fullPoints
  let Γ := [edge U 5 16,succAt 4 5,keep 4,t]
  have h : Seq Γ t := Seq.top.weak.weak.weak
  have k : Seq Γ (keep 4) := Seq.top.weak.weak
  have a := (h.second.spec.spec.mp Seq.top.weak).spec.mp Seq.top
  have r : Seq Γ (good 16) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide)
    let p := conj (edge U 4 14) (edge 86 14 16)
    have m : Seq (p::Γ) p := Seq.top
    exact (h.first.spec.spec.weak.mp m.second).mp ((k.inst 14 (by decide)).weak.mp m.first)
  have u := Seq.gen 16 r.intro (fresh (by decide +kernel))
  have v := Seq.gen 5 u.intro (fresh (by decide +kernel))
  exact (Seq.gen 4 v.intro (fresh (by decide +kernel))).intro.proof

private def onPrefix : Rule tests (imp seed (imp prefixU result)) := by
  let Γ := [prefixU,seed,tests]
  have h : Seq Γ tests := Seq.top.weak.weak
  have s : Seq Γ seed := Seq.top.weak
  have u : Seq Γ prefixU := Seq.top
  have f := ((Seq.mp.liftTree strictFirst).mp s).mp u
  have d := ((Seq.mp.liftTree prefixPoints).mp s).mp u
  have a := (Seq.mp.liftTree initial).mp (Seq.pair h.first f)
  have b := (Seq.mp.liftTree steps).mp (Seq.pair h.second d.second)
  have p := Induction.proof (keep 0) ⟨by decide,by decide,by decide,by decide,by decide⟩
  have k := (((Seq.mp.liftTree p).mp a).mp b).spec.mp s.first.first
  have z := s.second.second.second.second
  have e := (Seq.mp.liftTree uAtZero).mp (Seq.pair u (Seq.pair s.first.second.first z.first))
  have x : Seq Γ (good 95) := (k.inst 95 (by decide)).mp e
  have j := z.second.second.second.second.second
  have l : Seq Γ (imp (edge 86 95 27) (imp (good 95) (good 27))) :=
    (h.second.inst 95 (by decide)).inst 27 (by decide)
  have r : Seq Γ (imp (edge 86 27 90) (imp (good 27) (good 90))) :=
    (h.second.inst 27 (by decide)).inst 90 (by decide)
  have y := (l.mp j.first).mp x
  exact (Seq.pair x (Seq.pair y ((r.mp j.second).mp y))).intro.intro.intro.proof

def derive : Rule tests (imp seed result) := by
  let Γ := [seed,tests]
  have s : Seq Γ seed := Seq.top
  have k := ((Seq.mp.liftTree onPrefix).mp (Seq.top.weak : Seq Γ tests)).mp s
  have d : Seq Γ result := by
    apply Seq.obtainEx (Seq.mp.liftTree Iteration.Prefix.build) _ (fresh (by decide +kernel)) (by decide)
    exact k.weak.mp Seq.top
  exact d.intro.intro.proof

def build (t : Rule seed tests) : Rule seed result := by
  have h : Seq [seed] seed := Seq.top
  have a : Seq [seed] tests := ⟨t⟩
  exact (((Seq.mp.liftTree derive).mp a).mp h).intro.proof

#check firstGood
#print axioms firstGood
#check derive
#print axioms derive
#check build
#print axioms build
end LTF.C.Hilbert.C2.Geometry.LimitMotion
