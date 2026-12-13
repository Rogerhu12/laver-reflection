import LTF.U1.Orbit

/-! P02.  Minimize the *positive* zero columns inside the successor
of the first return length.  The right unit law supplies a candidate
even if no earlier column vanishes. -/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Stage (g mul elt)
open Descent (I)
open Statement (inductiveAtZero)

namespace Row

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def N (i : Nat) := inductiveAtZero.change 0 i
private def below (d : Nat) := all 6 (imp (mem 6 d) (N 6))

/-- Members of the successor are old members or the natural predecessor. -/
private def extendBelow : Tree (Induction.onNaturals (below 0)) := by
  let Γ := [mem 6 5,succAt 4 5,below 4,N 4]
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have b : Seq Γ (below 4) := Seq.top.weak.weak
  have a : Seq Γ (N 4) := Seq.top.weak.weak.weak
  have u : Seq Γ (iff (mem 6 5) (le 6 4)) := s.inst 6 (by decide)
  have h : Seq Γ (N 6) := by
    apply Seq.raa a.weak
    have n : Seq (neg (N 6)::Γ) (neg (mem 6 4)) :=
      Seq.deny (b.spec.weak.weak.mp Seq.top) Seq.top.weak
    have e := ((u.first.mp Seq.top).weak.mp n)
    exact eqMove e (Seq.top : Seq (neg (N 6)::Γ) (neg (N 6))) (by decide)
  have d : Seq [] (Induction.onNaturals (below 0)) := by
    change Seq [] (all 4 (imp (N 4) (imp (below 4) (all 5
      (imp (succAt 4 5) (below 5))))))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.gen 6 h.intro (fresh (by decide))
  exact d.proof

def hereditary : Tree (Induction.result (below 0)) := by
  have b : Seq [] (Induction.base (below 0)) := by
    change Seq [] (all 4 (imp (vacuous 4) (below 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 6 _ (fresh (by decide))
    have z : Seq [vacuous 4] (neg (mem 6 4)) :=
      (Seq.top (p:=vacuous 4)).inst 6 (by decide)
    exact Seq.intro (Seq.boom Seq.top z.weak)
  exact Tree.mp (Tree.mp (Induction.guardedProof (below 0)
    ⟨by decide,by decide,by decide,by decide⟩) b.proof) extendBelow

/-- Transitivity lets the separated minimum exclude *all* earlier
positive zero columns. -/
def ordinal : Tree (Induction.result (transitive 0)) := by
  have b : Seq [] (Induction.base (transitive 0)) := by
    change Seq [] (all 4 (imp (vacuous 4) (transitive 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 1 _ (fresh (by decide))
    have z : Seq [vacuous 4] (neg (mem 1 4)) :=
      (Seq.top (p:=vacuous 4)).inst 1 (by decide)
    exact Seq.intro (Seq.boom Seq.top z.weak)
  have s : Seq [] (Induction.step (transitive 0)) := by
    change Seq [] (all 4 (imp (transitive 4) (all 5 (imp (succAt 4 5) (transitive 5)))))
    have t := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)
    have d : Seq [] (imp (transitive 4) (imp (succAt 4 5)
        (conj (transitive 5) (mem 4 5)))) :=
      ((Seq.mp.liftTree t).inst 4 (by decide)).inst 5 (by decide)
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    exact ((d.weak.mp Seq.top).weak.mp Seq.top).first
  exact Tree.mp (Tree.mp (Induction.unrestricted (transitive 0)
    ⟨by decide,by decide,by decide,by decide⟩) b.proof) s.proof

private def candidateAt (i : Nat) := conj (pos i) (rowHit i)
private def least := conj (conj (mem 1 5) (candidateAt 1))
  (all 2 (imp (mem 2 1) (neg (candidateAt 2))))
private def assumptions := conj (N 70) (candidateAt 70)
private def input := [succAt 70 5,assumptions]

private def transfer : Seq input (conj (transitive 5) (mem 70 5)) := by
  have a : Seq input assumptions := Seq.top.weak
  have t : Seq input (imp (N 70) (transitive 70)) :=
    (Seq.mp.liftTree ordinal).inst 70 (by decide)
  have f := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)
  have k : Seq input (imp (transitive 70) (imp (succAt 70 5)
      (conj (transitive 5) (mem 70 5)))) :=
    ((Seq.mp.liftTree f).inst 70 (by decide)).inst 5 (by decide)
  exact (k.mp (t.mp a.first)).mp Seq.top

private def choose : Seq input (ex 1 least) := by
  let p := candidateAt 0
  let z := all p.domain (imp (transitive p.domain) (imp p.inhabited p.firstIn))
  have d : Seq input z := Seq.mp.liftTree (Tree.omitBind z z.bound
    (transitiveMinimumProof p ⟨by decide,by decide,by decide,by decide,by decide⟩))
  have a : Seq input assumptions := Seq.top.weak
  have b : Seq input (ex 0 (conj (mem 0 5) p)) := by
    apply Seq.deny (Seq.pair transfer.second a.second).weak
    let q := all 0 (neg (conj (mem 0 5) p))
    have n : Seq (q::input) q := Seq.top
    exact n.inst 70 (by decide)
  have s : Seq input (imp (transitive 5)
      (imp (ex 0 (conj (mem 0 5) p)) (ex 1 least))) := d.inst 5 (by decide)
  exact (s.mp transfer.first).mp b

private def natural : Seq (least::input) (N 1) := by
  have a : Seq input assumptions := Seq.top.weak
  have k : Seq input (imp (N 70) (all 5 (imp (succAt 70 5) (N 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 70 (by decide)
  have b : Seq input (imp (N 5) (below 5)) :=
    (Seq.mp.liftTree hereditary).inst 5 (by decide)
  have w : Seq input (imp (mem 1 5) (N 1)) :=
    (b.mp ((k.mp a.first).spec.mp Seq.top)).inst 1 (by decide)
  have l : Seq (least::input) least := Seq.top
  exact w.weak.mp l.first.first

private def endAt (i : Nat) := all 151 (imp (mem 151 i)
  (imp (pos 151) (neg (rowHit 151))))

private def excludeEarlier : Seq (least::input) (endAt 1) := by
  have l : Seq (least::input) least := Seq.top
  have b : Seq (least::input) (imp (mem 151 1) (neg (candidateAt 151))) :=
    l.second.inst 151 (by decide)
  apply Seq.gen 151 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  exact Seq.deny (Seq.pair Seq.top.weak Seq.top) (b.weak.mp Seq.top).weak.weak

private def output := conj period (le 71 70)
private def finish : Seq (least::input) (ex 71 output) := by
  let Γ := least::input
  have l : Seq Γ least := Seq.top
  have s : Seq Γ (succAt 70 5) := Seq.top.weak
  have atOne : Seq Γ (iff (mem 1 5) (le 1 70)) := s.inst 1 (by decide)
  have n : Seq Γ ((nat 71).change 71 1) := natural
  have h : Seq Γ (output.change 71 1) :=
    Seq.pair (Seq.pair n (Seq.pair l.first.second.first
      (Seq.pair l.first.second.second excludeEarlier))) (atOne.first.mp l.first.first)
  apply Seq.deny h.weak
  have t : Seq (all 71 (neg output)::Γ) (all 71 (neg output)) := Seq.top
  exact t.inst 1 (by decide)

private def minimize : Rule assumptions (ex 71 output) := by
  have a : Seq [assumptions] assumptions := Seq.top
  have s : Seq [assumptions] (imp (N 70) (ex 5 (succAt 70 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 70 (by decide)
  have d : Seq input (ex 71 output) :=
    Seq.obtainEx choose finish (fresh (by decide)) (by decide)
  exact (Seq.obtainEx (s.mp a.first) d (fresh (by decide)) (by decide)).intro.proof

private def unitColumn : Rule (conj orbit length) assumptions := by
  have h : Seq [conj orbit length] (conj orbit length) := Seq.top
  have c := h.first.first.first.second.first
  have u : Seq [conj orbit length] (imp (elt g) (conj (mul I g g) (mul g I I))) :=
    c.second.second.first.inst g (by decide)
  have v := (u.mp c.first.second).second
  have r : Seq [conj orbit length] (rowHit 70) := by
    apply Seq.deny (Seq.pair h.second.second.second.first v).weak
    let p := all 152 (neg (conj (left 70 152) (mul g 152 I)))
    have t : Seq [p,conj orbit length] p := Seq.top
    exact t.inst I (by decide)
  have d : Seq [conj orbit length] (N 70) := h.second.first
  exact (Seq.pair d (Seq.pair h.second.second.first r)).intro.proof

def construct : Rule (conj orbit length) (ex 71 counted) := by
  let p := conj orbit length
  have a : Seq [p] p := Seq.top
  have b := (Seq.mp.liftTree minimize).mp ((Seq.mp.liftTree unitColumn).mp a)
  have d : Seq [output,p] counted := Seq.pair a.first.weak (Seq.pair a.second.weak Seq.top)
  exact (Seq.obtainEx b (Seq.witness 71 d) (fresh (by decide)) (by decide)).intro.proof

end Row

/-- The exact second field of `Arithmetic.OrbitInputs`. -/
def row : Rule (conj orbit length) (ex 71 counted) := Row.construct

end LTF.UP1
