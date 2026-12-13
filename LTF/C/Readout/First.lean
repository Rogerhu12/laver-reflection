import LTF.C.Readout.Column
import LTF.C.Readout.Cover
import LTF.C.SuccTrans

/-!
# The first common column strictly precedes the first return

The domain of minimization is the ordinal r from Reduction.positive.
Q r = I and Q i ≠ I for i ∈ r. Thus minimization is over the positive
powers strictly before the first return, with the same zero-based offset
on both sides. The conclusion also excludes earlier common columns
without a restriction to a preselected range of indices.
-/
namespace LTF.C.Hilbert.Readout.First
open Formula
open Descent (edge I)
open Orbit (Q)
open Column (point common works pick test)
open OrbitClosure (hit)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def indexed (i : Nat) := ex 65 (conj (edge Q i 65) (common 65))
def existsBefore (r : Nat) := ex 16 (conj (mem 16 r) (indexed 16))
def limit (r : Nat) := conj (inductiveAtZero.change 0 r)
  (conj (Orbit.atUnit r) (all 2 (imp (mem 2 r) (neg (Orbit.atUnit 2)))))
def minimal := conj (conj (mem 1 14) (indexed 1))
  (all 2 (imp (mem 2 1) (neg (indexed 2))))
def ticket := conj (limit 14) (conj minimal
  (conj (inductiveAtZero.change 0 1) (neg (Orbit.atUnit 1))))
def statement := ex 14 (ex 1 ticket)

private def system := conj OrbitCover.cover (pick 1)
private def ctx := [works 1 65,system]

private def globalColumn : Seq ctx (common 65) := by
  have c : Seq ctx system := Seq.top.weak
  have p : Seq ctx (works 1 65) := Seq.top
  apply Seq.gen 60 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  have i := (c.first.spec.weak.mp (Seq.top : Seq (hit 60::ctx) (hit 60))).weak.mp
    (Seq.top : Seq (neg (eq 60 I)::hit 60::ctx) (neg (eq 60 I)))
  apply Seq.obtainEx i _ (fresh (by decide)) (by decide)
  let Δ := conj (mem 16 1) (edge Q 16 60)::neg (eq 60 I)::hit 60::ctx
  have q : Seq Δ (conj (mem 16 1) (edge Q 16 60)) := Seq.top
  have t : Seq Δ (imp (edge Q 16 60) (test 65 60)) :=
    (p.second.spec.weak.weak.weak.mp q.first).inst 60 (by decide)
  exact (t.mp q.second).mp Seq.top.weak

private def before : Tree (imp system (existsBefore 1)) := by
  have c : Seq [system] system := Seq.top
  have d : Seq [system] (existsBefore 1) := by
    apply Seq.obtainEx c.second _ (fresh (by decide)) (by decide)
    have p : Seq ctx (works 1 65) := Seq.top
    have i : Seq ctx (imp (hit 65) (imp (neg (eq 65 I)) (OrbitCover.inside 65))) :=
      c.first.weak.inst 65 (by decide)
    apply Seq.obtainEx ((i.mp p.first.first).mp p.first.second.second) _
      (fresh (by decide)) (by decide)
    exact Seq.witness 16 (Seq.pair Seq.top.first
      (Seq.witness 65 (Seq.pair Seq.top.second globalColumn.weak)))
  exact d.intro.proof

private def bounded : Tree (imp Reduction.data (ex 14
    (conj (limit 14) (existsBefore 14)))) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have k := (Seq.mp.liftTree OrbitCover.derive).mp h
  have p : Seq [Reduction.data] (imp (inductiveAtZero.change 0 1) (pick 1)) :=
    ((Seq.mp.liftTree Column.prefixProof).mp h).inst 1 (by decide)
  have d : Seq [Reduction.data] (ex 14 (conj (limit 14) (existsBefore 14))) := by
    apply Seq.obtainEx h.second.second.second.second.first _ (fresh (by decide)) (by decide)
    let Γ := [Reduction.positive,Reduction.data]
    have r : Seq Γ Reduction.positive := Seq.top
    have u : Seq Γ system := Seq.pair (k.weak.mp r) (p.weak.mp r.first)
    have x := (Seq.mp.liftTree before).mp u
    apply Seq.deny (Seq.pair r x).weak
    let a := all 14 (neg (conj (limit 14) (existsBefore 14)))
    have n : Seq (a::Γ) a := Seq.top
    exact n.inst 1 (by decide)
  exact d.intro.proof

private def trans : Tree (Induction.result (transitive 0)) := by
  have b : Seq [] (Induction.base (transitive 0)) := by
    change Seq [] (all 4 (imp (vacuous 4) (transitive 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 1 _ (fresh (by decide))
    have h : Seq [vacuous 4] (neg (mem 1 4)) :=
      (Seq.top (p:=vacuous 4)).inst 1 (by decide)
    exact Seq.intro (Seq.boom Seq.top h.weak)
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

private def choose : Tree (imp (limit 14) (imp (existsBefore 14) (ex 1 minimal))) := by
  let p := indexed 0
  let z := all p.domain (imp (transitive p.domain) (imp p.inhabited p.firstIn))
  have d : Seq [] z := ⟨Tree.omitBind z z.bound
    (transitiveMinimumProof p ⟨by decide,by decide,by decide,by decide,by decide⟩)⟩
  let Γ := [existsBefore 14,limit 14]
  have l : Seq Γ (limit 14) := Seq.top.weak
  have e : Seq Γ (existsBefore 14) := Seq.top
  have t : Seq Γ (imp (inductiveAtZero.change 0 14) (transitive 14)) :=
    (Seq.mp.liftTree trans).inst 14 (by decide)
  have b : Seq Γ (ex 0 (conj (mem 0 14) (indexed 0))) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    let a := conj (mem 16 14) (indexed 16)
    let u := all 0 (neg (conj (mem 0 14) (indexed 0)))
    have w : Seq (a::Γ) a := Seq.top
    apply Seq.deny w.weak
    have n : Seq (u::a::Γ) u := Seq.top
    exact n.inst 16 (by decide)
  have s : Seq Γ (imp (transitive 14)
      (imp (ex 0 (conj (mem 0 14) (indexed 0))) (ex 1 minimal))) :=
    d.weak.weak.inst 14 (by decide)
  exact ((s.mp (t.mp l.first)).mp b).intro.intro.proof

private def selected := [minimal,conj (limit 14) (existsBefore 14),Orbit.indices]

private def verify : Seq selected ticket := by
  have m : Seq selected minimal := Seq.top
  have h : Seq selected (conj (limit 14) (existsBefore 14)) := Seq.top.weak
  have i : Seq selected Orbit.indices := Seq.top.weak.weak
  have u : Seq selected (imp (mem 1 14) (neg (Orbit.atUnit 1))) :=
    h.first.second.second.inst 1 (by decide)
  have k : Seq selected (iff (inductiveAtZero.change 0 1) (ex 3 (edge Q 1 3))) :=
    i.inst 1 (by decide)
  have d : Seq selected (ex 3 (edge Q 1 3)) := by
    apply Seq.obtainEx m.first.second _ (fresh (by decide)) (by decide)
    let a := conj (edge Q 1 65) (common 65)
    have p : Seq (a::selected) a := Seq.top
    apply Seq.deny p.first.weak
    have n : Seq (all 3 (neg (edge Q 1 3))::a::selected) (all 3 (neg (edge Q 1 3))) := Seq.top
    exact n.inst 65 (by decide)
  exact Seq.pair h.first (Seq.pair m (Seq.pair (k.second.mp d) (u.mp m.first.first)))

def derive : Tree (imp Reduction.data statement) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have d : Seq [Reduction.data] statement := by
    apply Seq.obtainEx ((Seq.mp.liftTree bounded).mp h) _ (fresh (by decide)) (by decide)
    let a := conj (limit 14) (existsBefore 14)
    have p : Seq [a,Reduction.data] a := Seq.top
    apply Seq.obtainEx (((Seq.mp.liftTree choose).mp p.first).mp p.second) _
      (fresh (by decide)) (by decide)
    have t := (Seq.mp.liftTree verify.intro.intro.intro.proof).mp
      h.second.second.second.first.second.first
    exact Seq.witness 14 (Seq.witness 1 ((t.weak.weak.mp Seq.top.weak).mp Seq.top))
  exact d.intro.proof

end LTF.C.Hilbert.Readout.First
