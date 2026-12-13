/- Adapted for the G14 column construction from LTF/UG3/Closed.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Relative

/-! A queried rank level is closed downward under arbitrary subsets.
Only the rank equation at that level is needed. -/
namespace LTF.UG2.Column.Relative
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open RankRule (H sub)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def model (r : Nat) := conj (Endpoint.trans r) (closedUnder r)

def subsetClosed : Rule OpenB.domainStage (closedUnder 3) := by
  let Γ := [sub 65 64,mem 64 3,OpenB.domainStage]
  have h : Seq Γ OpenB.domainStage := Seq.top.weak.weak
  have s : Seq Γ (sub 65 64) := Seq.top
  have b : Seq Γ (mem 64 3) := Seq.top.weak
  have g := (Seq.mp.liftTree Nested.hierarchy).mp h
  have t : Seq Γ (mem 65 3) := by
    apply Seq.obtainEx g _ (fresh (by decide)) (by decide)
    let Δ := Nested.graph H::Γ
    have a : Seq Δ (Nested.graph H) := Seq.top
    have r : Seq Δ (RankPair.rule 1 3) := a.first.spec.spec.mp a.second.first
    have x : Seq Δ (iff (mem 64 3) (RankPair.test 1 64)) := r.inst 64 (by decide)
    have y : Seq Δ (iff (mem 65 3) (RankPair.test 1 65)) := r.inst 65 (by decide)
    apply y.second.mp
    apply Seq.obtainEx (x.first.mp b.weak) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let e := RankPair.earlier 1 64 2 13
    let C := e::ex 13 e::Δ
    have p : Seq C e := Seq.top
    have d : Seq (mem 16 65::C) (mem 16 64) := s.spec.weak.weak.weak.weak.mp Seq.top
    have c : Seq C (sub 65 13) :=
      Seq.gen 16 (p.second.second.spec.weak.mp d).intro (fresh (by decide))
    exact Seq.witness 2 (Seq.witness 13 (Seq.pair p.first (Seq.pair p.second.first c)))
  exact (Seq.gen 64 (Seq.gen 65 t.intro.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def rankModel : Rule (conj OpenB.low OpenB.domainStage) (model 3) := by
  have h : Seq [conj OpenB.low OpenB.domainStage] (conj OpenB.low OpenB.domainStage) := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree OpenB.transitiveDomain).mp h)
    ((Seq.mp.liftTree subsetClosed).mp h.second)).intro.proof

end LTF.UG2.Column.Relative
