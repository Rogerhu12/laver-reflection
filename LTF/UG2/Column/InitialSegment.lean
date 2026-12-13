/- Adapted for the G14 column construction from LTF/UG3/InitialSegment.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Rules
import LTF.C.LimitPair
import LTF.C.Growth

/-! A transitive subset of an ordinal bounded by an element of that
    ordinal is itself a member. Foundation selects its complement's first
    element inside the larger ordinal. No external order type is used. -/
namespace LTF.UG2.Column.InitialSegment
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open RankRule (sub)
set_option maxRecDepth 4096

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def frame := conj (transitive 30) LimitPair.linear
private def matrix := neg (mem 0 60)
private def witness := ex 0 (conj (mem 0 30) matrix)
private def first := conj (conj (mem 1 30) (neg (mem 1 60)))
  (all 2 (imp (mem 2 1) (neg (neg (mem 2 60)))))
def premise := conj frame (conj (transitive 60) (conj (mem 61 30) (sub 60 61)))

private def least : Rule premise (ex 1 first) := by
  have h : Seq [premise] premise := Seq.top
  have k := h.second.second
  have r : Seq [premise] (imp (mem 61 60) (mem 61 61)) := k.second.inst 61 (by decide)
  have n : Seq [premise] (neg (mem 61 61)) :=
    (Seq.mp.liftTree (.generalize 20 CriticalMove.noSelf)).inst 61 (by decide)
  have z := Seq.deny (r.weak.mp Seq.top) n.weak
  have w : Seq [premise] witness := by
    apply Seq.deny (Seq.pair k.first z).weak
    exact (Seq.top (p := all 0 (neg (conj (mem 0 30) matrix)))).inst 61 (by decide)
  let u := all matrix.domain (imp (transitive matrix.domain) (imp matrix.inhabited matrix.firstIn))
  have names : matrix.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have d := Tree.omitBind u u.bound (transitiveMinimumProof matrix names)
  have v : Seq [premise] (imp (transitive 30) (imp witness (ex 1 first))) :=
    (Seq.mp.liftTree d).inst 30 (by decide)
  exact ((v.mp h.first.first).mp w).intro.proof

private def before : Seq [mem 2 60,first,premise] (mem 2 1) := by
  let Γ := [mem 2 60,first,premise]
  have h : Seq Γ premise := Seq.top.weak.weak
  have m : Seq Γ first := Seq.top.weak
  have x : Seq Γ (mem 2 60) := Seq.top
  have p : Seq Γ (imp (mem 2 60) (mem 2 61)) := h.second.second.second.inst 2 (by decide)
  have a : Seq Γ (imp (mem 61 30) (all 2 (imp (mem 2 61) (mem 2 30)))) :=
    h.first.first.inst 61 (by decide)
  have b := (a.mp h.second.second.first).spec.mp (p.mp x)
  have l : Seq Γ (imp (conj (mem 1 30) (mem 2 30))
      (imp (neg (imp (neg (mem 1 2)) (eq 1 2))) (mem 2 1))) :=
    (h.first.second.inst 1 (by decide)).inst 2 (by decide)
  have tr : Seq Γ (Endpoint.trans 60) := Alpha.convert h.second.first (by decide)
  have u : Seq Γ (imp (mem 2 60) (all 41 (imp (mem 41 2) (mem 41 60)))) :=
    tr.inst 2 (by decide)
  have v : Seq Γ (imp (mem 1 2) (mem 1 60)) := (u.mp x).inst 1 (by decide)
  have n := Seq.deny (v.weak.mp Seq.top) m.first.second.weak
  have bad : Seq Γ (neg (imp (neg (mem 1 2)) (eq 1 2))) := by
    apply Seq.deny x.weak
    exact eqMove ((Seq.top (p := imp (neg (mem 1 2)) (eq 1 2))).mp n.weak)
      m.first.second.weak rfl
  exact (l.mp (Seq.pair m.first.first b)).mp bad

private def equal : Rule premise (imp first (eq 1 60)) := by
  let Γ := [first,premise]
  have m : Seq Γ first := Seq.top
  have f : Seq Γ (imp (mem 2 1) (mem 2 60)) := Seq.intro (m.second.spec.weak.mp Seq.top).dne
  have e : Seq Γ (imp (all 2 (iff (mem 2 1) (mem 2 60))) (eq 1 60)) :=
    by
        have t : Seq [] (imp (all 2 (iff (mem 2 41) (mem 2 60))) (eq 41 60)) :=
          ((Seq.ax .ext).inst 41 (by decide)).inst 60 (by decide)
        exact (Seq.mp.liftTree (.generalize 41 t.proof)).inst 1 (by decide)
  exact (e.mp (Seq.gen 2 (Seq.pair f before.intro) (fresh (by decide)))).intro.intro.proof

def bounded : Rule premise (mem 60 30) := by
  have h : Seq [premise] premise := Seq.top
  have r : Seq [premise] (mem 60 30) := by
    apply Seq.obtainEx ((Seq.mp.liftTree least).mp h) _ (fresh (by decide)) (by decide)
    have m : Seq [first,premise] first := Seq.top
    exact eqMove (((Seq.mp.liftTree equal).mp h.weak).mp m) m.first.first rfl
  exact r.intro.proof

end LTF.UG2.Column.InitialSegment
