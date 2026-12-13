import LTF.UP1.ImagePowers
import LTF.UP1.First

/-! The endomorphism fixes the unit, so the old return remains a return.
Apply foundation on its successor and recover the precise domain guard. -/
namespace LTF.UP1.ImageReturn
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Descent (I edge)
open Orbit (Q)
open Statement (inductiveAtZero)
open LTF.U1 (Rule)
open LTF.U1.Arithmetic (endo)
open Composition (equation link)
open ImagePowers (indices)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def returns (i : Nat) := edge 112 i I
def positive := conj (inductiveAtZero.change 0 1)
  (conj (returns 1) (all 2 (imp (mem 2 1) (neg (returns 2)))))
private def actual := conj (inductiveAtZero.change 0 14) (returns 14)
private def minimal := conj (conj (mem 1 5) (returns 1))
  (all 2 (imp (mem 2 1) (neg (returns 2))))

private def earliest : Rule actual (imp (succAt 14 5) (ex 1 minimal)) := by
  let p := returns 0
  let z := all p.domain (imp (transitive p.domain) (imp p.inhabited p.firstIn))
  have d : Seq [] z := ⟨Tree.omitBind z z.bound
    (transitiveMinimumProof p ⟨by decide,by decide,by decide,by decide,by decide⟩)⟩
  let Γ := [succAt 14 5,actual]
  have a : Seq Γ actual := Seq.top.weak
  have t : Seq Γ (imp (inductiveAtZero.change 0 14) (transitive 14)) :=
    (Seq.mp.liftTree transitiveNatural).inst 14 (by decide)
  let k := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)
  have u : Seq Γ (imp (transitive 14) (imp (succAt 14 5)
      (conj (transitive 5) (mem 14 5)))) :=
    ((Seq.mp.liftTree k).inst 14 (by decide)).inst 5 (by decide)
  have e := (u.mp (t.mp a.first)).mp (Seq.top : Seq Γ (succAt 14 5))
  have x : Seq Γ (ex 0 (conj (mem 0 5) (returns 0))) := by
    apply Seq.deny (Seq.pair e.second a.second).weak
    let n := all 0 (neg (conj (mem 0 5) (returns 0)))
    have q : Seq (n::Γ) n := Seq.top
    exact q.inst 14 (by decide)
  have r : Seq Γ (imp (transitive 5)
      (imp (ex 0 (conj (mem 0 5) (returns 0))) (ex 1 minimal))) :=
    d.weak.weak.inst 5 (by decide)
  exact ((r.mp e.first).mp x).intro.intro.proof

private def choose : Rule indices (imp actual (ex 1 positive)) := by
  let Γ := [actual,indices]
  have a : Seq Γ actual := Seq.top
  have i : Seq Γ indices := Seq.top.weak
  have k : Seq Γ (imp (inductiveAtZero.change 0 14) (ex 5 (succAt 14 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 14 (by decide)
  have r : Seq Γ (iff (inductiveAtZero.change 0 1) (ex 3 (edge 112 1 3))) :=
    i.inst 1 (by decide)
  have d : Seq Γ (ex 1 positive) := by
    apply Seq.obtainEx (k.mp a.first) _ (fresh (by decide)) (by decide)
    have u : Seq (succAt 14 5::Γ) (ex 1 minimal) :=
      ((Seq.mp.liftTree earliest).mp a.weak).mp Seq.top
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    let Δ := minimal::succAt 14 5::Γ
    have w : Seq Δ minimal := Seq.top
    have t : Seq Δ (ex 3 (edge 112 1 3)) := by
      apply Seq.deny w.first.second.weak
      let n := all 3 (neg (edge 112 1 3))
      have b : Seq (n::Δ) n := Seq.top
      exact b.inst I (by decide)
    exact Seq.witness 1 (Seq.pair (r.second.weak.weak.mp t) (Seq.pair w.first.second w.second))
  exact d.intro.intro.proof

private def old := conj (inductiveAtZero.change 0 14) (edge Q 14 I)
def info := conj (ex 1 Reduction.positive)
  (conj (edge 110 I I) (conj (equation 112) indices))

def derive : Rule info (ex 1 positive) := by
  have h : Seq [info] info := Seq.top
  have i := h.second.first
  have t : Seq [info] (iff (edge 112 14 I) (link 14 I)) :=
    (h.second.second.first.inst 14 (by decide)).inst I (by decide)
  have r : Seq [info] (ex 14 old) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    let Γ := [Reduction.positive,info]
    have a : Seq Γ Reduction.positive := Seq.top
    apply Seq.deny (Seq.pair a.first a.second.first).weak
    let n := all 14 (neg old)
    have x : Seq (n::Γ) n := Seq.top
    exact x.inst 1 (by decide)
  have d : Seq [info] (ex 1 positive) := by
    apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
    let Γ := [old,info]
    have w : Seq Γ old := Seq.top
    have m : Seq Γ (link 14 I) := by
      apply Seq.deny (Seq.pair w.second i.weak).weak
      let n := all 118 (neg (conj (edge Q 14 118) (edge 110 118 I)))
      have u : Seq (n::Γ) n := Seq.top
      exact u.inst I (by decide)
    exact ((Seq.mp.liftTree choose).mp h.second.second.second.weak).mp
      (Seq.pair w.first (t.second.weak.mp m))
  exact d.intro.proof

end LTF.UP1.ImageReturn
