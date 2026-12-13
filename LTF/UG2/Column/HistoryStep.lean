/- Adapted for the G14 column construction from LTF/UG3/HistoryStep.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Separation

/-! A transitive square cut of the hierarchy preserves the downward
    half of the rank recursion, even for an entry not at the top.
    For j ∈ i with level C, C ⊆ C witnesses C ∈ V_i. Thus both new
    coordinates stay in the very same square. -/
namespace LTF.UG2.Column.History
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D)
open RankRule (H sub)
open Descent (edge)
set_option maxRecDepth 8192

theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

def before := conj (mem 68 64) (conj (edge 66 68 69) (sub 67 69))
def descent := all 64 (all 65 (imp (edge 66 64 65)
  (all 67 (imp (mem 67 65) (ex 68 (ex 69 before))))))
def graph := conj (mem 66 D) (conj (Height.clean 66) (conj (edge 66 61 62) descent))
def sliced := conj (piece H 121 66) (Square.direct H 66)
def model := conj (Endpoint.trans D) (conj (mem 121 D) (Endpoint.trans 121))
def point (x y : Nat) := conj (mem x 121) (mem y 121)
private def prior := RankPair.earlier 64 67 68 69

private def previousMem : Rule (RankPair.rule 64 65) (imp prior (mem 69 65)) := by
  let Γ := [prior,RankPair.rule 64 65]
  have a : Seq Γ prior := Seq.top
  have h : Seq Γ (RankPair.rule 64 65) := Seq.top.weak
  have e : Seq Γ (iff (mem 69 65) (RankPair.test 64 69)) := h.inst 69 (by decide)
  have s : Seq Γ (sub 69 69) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have u : Seq Γ (ex 13 (RankPair.earlier 64 69 68 13)) := by
    let n := all 13 (neg (RankPair.earlier 64 69 68 13))
    have h : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair a.first (Seq.pair a.second.first s)).weak (h.inst 69 (by decide))
  have w : Seq Γ (RankPair.test 64 69) := by
    let n := all 2 (neg (ex 13 (RankPair.earlier 64 69 2 13)))
    have h : Seq (n::Γ) n := Seq.top
    exact Seq.deny u.weak (h.inst 68 (by decide))
  exact (e.second.mp w).intro.intro.proof

private def bounded : Rule (Endpoint.trans 121) (imp (point 64 65) (imp prior
    (imp (RankPair.rule 64 65) (point 68 69)))) := by
  let Γ := [RankPair.rule 64 65,prior,point 64 65,Endpoint.trans 121]
  have t : Seq Γ (Endpoint.trans 121) := Seq.top.weak.weak.weak
  have p : Seq Γ (point 64 65) := Seq.top.weak.weak
  have v : Seq Γ prior := Seq.top.weak
  have a : Seq Γ (imp (mem 64 121) (all 41 (imp (mem 41 64) (mem 41 121)))) :=
    t.inst 64 (by decide)
  have b : Seq Γ (imp (mem 65 121) (all 41 (imp (mem 41 65) (mem 41 121)))) :=
    t.inst 65 (by decide)
  have l : Seq Γ (imp (mem 68 64) (mem 68 121)) := (a.mp p.first).inst 68 (by decide)
  have r : Seq Γ (imp (mem 69 65) (mem 69 121)) := (b.mp p.second).inst 69 (by decide)
  have m := ((Seq.mp.liftTree previousMem).mp Seq.top).mp v
  exact (Seq.pair (l.mp v.first) (r.mp m)).intro.intro.intro.intro.proof

def storeEntry : Rule model (imp sliced (imp (point 68 69)
    (imp (EntryCanon.query H 68 69) (edge 66 68 69)))) := by
  let Γ := [EntryCanon.query H 68 69,point 68 69,sliced,model]
  have h : Seq Γ model := Seq.top.weak.weak.weak
  have s : Seq Γ sliced := Seq.top.weak.weak
  have d : Seq Γ (point 68 69) := Seq.top.weak
  have e : Seq Γ (iff (EntryCanon.query H 68 69) (edge H 68 69)) :=
    ((Seq.mp.liftTree (.generalize 21 (.generalize 22 EntryCanon.canonical))).inst 68
      (by decide)).inst 69 (by decide)
  have u : Seq Γ (imp (mem 121 D) (all 41 (imp (mem 41 121) (mem 41 D)))) :=
    h.first.inst 121 (by decide)
  have x : Seq Γ (imp (mem 68 121) (mem 68 D)) := (u.mp h.second.first).inst 68 (by decide)
  have y : Seq Γ (imp (mem 69 121) (mem 69 D)) := (u.mp h.second.first).inst 69 (by decide)
  have v : Seq Γ (imp (conj (mem 68 D) (mem 69 D))
      (iff (edge 66 68 69) (conj (point 68 69) (edge H 68 69)))) :=
    (s.first.second.inst 68 (by decide)).inst 69 (by decide)
  have z := v.mp (Seq.pair (x.mp d.first) (y.mp d.second))
  exact (z.second.mp (Seq.pair d (e.first.mp Seq.top))).intro.intro.intro.intro.proof

def downward : Rule RankBridge.raw (imp model (imp sliced descent)) := by
  let Γ := [mem 67 65,edge 66 64 65,sliced,model,RankBridge.raw]
  have h : Seq Γ RankBridge.raw := Seq.top.weak.weak.weak.weak
  have t : Seq Γ model := Seq.top.weak.weak.weak
  have s : Seq Γ sliced := Seq.top.weak.weak
  have a : Seq Γ (imp (edge 66 64 65) (conj (point 64 65) (edge H 64 65))) :=
    (s.second.inst 64 (by decide)).inst 65 (by decide)
  have u := a.mp Seq.top.weak
  have e : Seq Γ (iff (EntryCanon.query H 64 65) (edge H 64 65)) :=
    ((Seq.mp.liftTree (.generalize 21 (.generalize 22 EntryCanon.canonical))).inst 64
      (by decide)).inst 65 (by decide)
  have v : Seq Γ (imp (EntryCanon.query H 64 65) (RankPair.rule 64 65)) :=
    (h.inst 64 (by decide)).inst 65 (by decide)
  have r := v.mp (e.second.mp u.second)
  have z : Seq Γ (iff (mem 67 65) (RankPair.test 64 67)) := r.inst 67 (by decide)
  have p : Seq Γ (ex 68 (ex 69 prior)) := Alpha.convert (z.first.mp Seq.top) (by decide)
  have b := ((Seq.mp.liftTree bounded).mp t.second.second).mp u.first
  have m := ((Seq.mp.liftTree storeEntry).mp t).mp s
  have w : Seq Γ (ex 68 (ex 69 before)) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have j : Seq (prior::ex 69 prior::Γ) prior := Seq.top
    have k := (b.weak.weak.mp j).mp r.weak.weak
    have g := (m.weak.weak.mp k).mp j.second.first
    exact Seq.witness 68 (Seq.witness 69 (Seq.pair j.first (Seq.pair g j.second.second)))
  have q := Seq.gen 67 w.intro (fresh (by decide))
  have y := Seq.gen 65 q.intro (fresh (by decide))
  exact (Seq.gen 64 y (fresh (by decide))).intro.intro.intro.proof

end LTF.UG2.Column.History
