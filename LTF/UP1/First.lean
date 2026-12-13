import LTF.U1.Orbit

/-!
# P01. From the return index to the least positive length

The previous return theorem indexes the graph Q starting at g. Here the
new index starts at I. The witness in slot 70 is the successor of the
very same index in slot 14 of the first common column ticket.
-/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open Descent (I)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-- A version usable at every index, including the domain of a later
least-element argument. -/
def transitiveNatural : Tree (Induction.result (transitive 0)) := by
  have z : Seq [vacuous 4] (transitive 4) := by
    apply Seq.gen 1 _ (fresh (by decide))
    apply Seq.intro
    have h : Seq [vacuous 4] (neg (mem 1 4)) :=
      (Seq.top : Seq [vacuous 4] (vacuous 4)).inst 1 (by decide)
    exact Seq.boom Seq.top h.weak
  have a : Tree (Induction.base (transitive 0)) :=
    Tree.generalize 4 z.intro.proof
  have s : Seq [succAt 4 5,transitive 4] (transitive 5) := by
    let t := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)
    have u : Seq [succAt 4 5,transitive 4]
        (imp (transitive 4) (imp (succAt 4 5) (conj (transitive 5) (mem 4 5)))) :=
      ((Seq.mp.liftTree t).inst 4 (by decide)).inst 5 (by decide)
    exact ((u.mp Seq.top.weak).mp Seq.top).first
  have b : Tree (Induction.step (transitive 0)) :=
    Tree.generalize 4 (Seq.gen 5 s.intro (fresh (by decide))).intro.proof
  exact Tree.mp (Tree.mp (Induction.unrestricted (transitive 0)
    ⟨by decide,by decide,by decide,by decide⟩) a) b

namespace FirstLength

private def ctx := [succAt 14 70,First.limit 14]

private def natural : Seq ctx (nat 70) := by
  have l : Seq ctx (First.limit 14) := Seq.top.weak
  have s : Seq ctx (imp (inductiveAtZero.change 0 14)
      (all 5 (imp (succAt 14 5) (inductiveAtZero.change 0 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 14 (by decide)
  have u : Seq ctx (imp (succAt 14 70) (inductiveAtZero.change 0 70)) :=
    (s.mp l.first).inst 70 (by decide)
  exact Alpha.convert (u.mp Seq.top) (by decide)

/-- An empty set lies at or below r, hence belongs to its successor. -/
private def positive : Seq ctx (pos 70) := by
  have l : Seq ctx (First.limit 14) := Seq.top.weak
  have s : Seq ctx (succAt 14 70) := Seq.top
  have b : Seq ctx (imp (inductiveAtZero.change 0 14) (OrbitCover.interval 14)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 14 (by decide)
  have h : Seq ctx (imp (vacuous 0) (le 0 14)) :=
    (b.mp l.first).first.inst 0 (by decide)
  have m : Seq ctx (iff (mem 0 70) (le 0 14)) := s.inst 0 (by decide)
  have e : Seq ctx (ex 0 (vacuous 0)) := Seq.ax .empty
  apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
  have z : Seq (vacuous 0::ctx) (vacuous 0) := Seq.top
  have r := Seq.pair z (m.second.weak.mp (h.weak.mp z))
  apply Seq.deny r.weak
  let p := all 157 (neg (conj (vacuous 157) (mem 157 70)))
  exact (Seq.top : Seq (p::vacuous 0::ctx) p).inst 0 (by decide)

private def returned : Seq ctx (hit 70) := by
  have l : Seq ctx (First.limit 14) := Seq.top.weak
  have s : Seq ctx (succAt 14 70) := Seq.top
  have h : Seq ctx (ex 150 (conj (succAt 150 70) (Orbit.atUnit 150))) := by
    apply Seq.deny (Seq.pair s l.second.first).weak
    let p := all 150 (neg (conj (succAt 150 70) (Orbit.atUnit 150)))
    exact (Seq.top : Seq (p::ctx) p).inst 14 (by decide)
  exact h.weak.intro

private def trial := mem 151 70::ctx
private def entry := conj (succAt 150 151) (Orbit.atUnit 150)

/-- If the earlier positive length is t+1, its graph index t lies
strictly below r, even in the boundary case t+1 = r. -/
private def earlier : Seq (entry::trial) (mem 150 14) := by
  let Γ := entry::trial
  have x : Seq Γ entry := Seq.top
  have s : Seq Γ (succAt 14 70) := Seq.top.weak.weak
  have l : Seq Γ (First.limit 14) := Seq.top.weak.weak.weak
  have a : Seq Γ (iff (mem 150 151) (le 150 150)) := x.first.inst 150 (by decide)
  have b : Seq Γ (mem 150 151) := a.second.mp (Seq.intro (Seq.ax (.refl 150)))
  have c : Seq Γ (iff (mem 151 70) (le 151 14)) := s.inst 151 (by decide)
  have d : Seq Γ (le 151 14) := c.first.mp Seq.top.weak
  have t : Seq Γ (imp (inductiveAtZero.change 0 14) (transitive 14)) :=
    (Seq.mp.liftTree transitiveNatural).inst 14 (by decide)
  have u : Seq Γ (imp (mem 151 14) (all 2 (imp (mem 2 151) (mem 2 14)))) :=
    (t.mp l.first).inst 151 (by decide)
  have v : Seq (mem 151 14::Γ) (imp (mem 150 151) (mem 150 14)) :=
    (u.weak.mp Seq.top).inst 150 (by decide)
  have n : Seq (neg (mem 150 14)::Γ) (neg (mem 151 14)) :=
    Seq.deny ((v.mp b.weak).intro.weak.weak.mp Seq.top) Seq.top.weak
  have m : Seq (neg (mem 150 14)::Γ) (mem 150 14) :=
    eqMove (d.weak.mp n) b.weak rfl
  exact Seq.raa m Seq.top

private def exclude : Seq trial (all 150 (neg entry)) := by
  have l : Seq (entry::trial) (First.limit 14) := Seq.top.weak.weak.weak
  have q : Seq (entry::trial) (imp (mem 150 14) (neg (Orbit.atUnit 150))) :=
    l.second.second.inst 150 (by decide)
  exact Seq.gen 150 (Seq.deny (Seq.top : Seq (entry::trial) entry).second
    (q.mp earlier)) (fresh (by decide))

private def nonempty : Seq [pos 151] (neg (vacuous 151)) := by
  have p : Seq [pos 151] (pos 151) := Seq.top
  apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
  let a := conj (vacuous 157) (mem 157 151)
  have w : Seq [a,pos 151] a := Seq.top
  apply Seq.deny w.second.weak
  exact (Seq.top : Seq [vacuous 151,a,pos 151] (vacuous 151)).inst 157 (by decide)

private def minimal : Seq ctx (all 151 (imp (mem 151 70)
    (imp (pos 151) (neg (hit 151))))) := by
  let Γ := hit 151::pos 151::trial
  have h : Seq Γ (hit 151) := Seq.top
  have n : Seq Γ (neg (vacuous 151)) :=
    (Seq.mp.liftTree nonempty.intro.proof).mp Seq.top.weak
  have z : Seq Γ (neg (conj (vacuous 151) (eq I I))) :=
    Seq.deny Seq.top.first n.weak
  exact Seq.gen 151 (Seq.deny exclude.weak.weak (h.mp z)).intro.intro
    (fresh (by decide))

def fromLimit : Rule (First.limit 14) (ex 70 length) := by
  have l : Seq [First.limit 14] (First.limit 14) := Seq.top
  have d : Seq [First.limit 14]
      (imp (inductiveAtZero.change 0 14) (ex 5 (succAt 14 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 14 (by decide)
  have e : Seq [First.limit 14] (ex 70 (succAt 14 70)) :=
    Alpha.convert (d.mp l.first) (by decide)
  have w : Seq ctx length := Seq.pair natural (Seq.pair positive (Seq.pair returned minimal))
  exact (Seq.obtainEx e (Seq.witness 70 w) (fresh (by decide)) (by decide)).intro.proof

end FirstLength

/-- P01, preserving the original graph, common column and traversal. -/
def first : Rule orbit (ex 70 (conj orbit length)) := by
  have h : Seq [orbit] orbit := Seq.top
  have r : Seq [First.statement] (ex 70 length) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have t : Seq [First.ticket,ex 1 First.ticket,First.statement] First.ticket := Seq.top
    exact (Seq.mp.liftTree FirstLength.fromLimit).mp t.first
  have d := (Seq.mp.liftTree r.intro.proof).mp h.first.second.second.second.first
  have w : Seq [length,orbit] (conj orbit length) := Seq.pair h.weak Seq.top
  exact (Seq.obtainEx d (Seq.witness 70 w) (fresh (by decide)) (by decide)).intro.proof

end LTF.UP1
