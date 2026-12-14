import LTF.C.Readout.Half

/-! Transport the first b+1 entries of the common row to indices between
b+1 and r. The witness in slot 15 is internal to the ZF derivation. -/
namespace LTF.C.Hilbert.Readout.Iterate
open Formula
open Descent (edge)
open Orbit (Q)
open OrbitCover (le)
open Statement (inductiveAtZero)

def nat (i : Nat) := inductiveAtZero.change 0 i

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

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

/-- Specialize transitivity before moving the endpoint to slot 1. -/
private def lower : Tree (imp (nat 1) (imp (succAt 4 5) (imp (le 5 1) (mem 4 1)))) := by
  let Γ := [le 5 0,succAt 4 5,inductiveAtZero]
  have n : Seq Γ inductiveAtZero := Seq.top.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have b : Seq Γ (le 5 0) := Seq.top
  have a : Seq Γ (iff (mem 4 5) (le 4 4)) := s.inst 4 (by decide)
  have p : Seq Γ (mem 4 5) := a.second.mp (Seq.ax (.refl 4)).weak.intro
  have h := (Seq.mp.liftTree trans).spec.mp n
  have t : Seq Γ (imp (mem 5 0) (all 2 (imp (mem 2 5) (mem 2 0)))) :=
    h.inst 5 (by decide)
  have r : Seq Γ (mem 4 0) := by
    let Δ := neg (mem 4 0)::Γ
    have v : Seq (mem 5 0::Δ) (imp (mem 4 5) (mem 4 0)) :=
      (t.weak.weak.mp Seq.top).inst 4 (by decide)
    have j : Seq Δ (neg (mem 5 0)) := Seq.deny (v.mp p.weak.weak) Seq.top.weak
    exact Seq.raa (eqMove (b.weak.mp j) p.weak rfl) Seq.top
  have q := Tree.generalize 0 r.intro.intro.intro.proof
  exact (Seq.inst (Γ:=[]) (Seq.mp.liftTree q) 1 (by decide)).proof

private def successor : Tree (all 0 (imp inductiveAtZero (ex 16 (succAt 0 16)))) := by
  have a : Seq [inductiveAtZero] (ex 5 (succAt 0 5)) :=
    (Seq.mp.liftTree Orbit.successorExists).mp Seq.top
  have t : Seq [inductiveAtZero] (ex 16 (succAt 0 16)) := by
    apply Seq.deny _ a.weak
    let u := all 16 (neg (succAt 0 16))
    have h : Seq [u,inductiveAtZero] u := Seq.top
    exact Seq.gen 5 (h.inst 5 (by decide)) (fresh (by decide))
  exact Tree.generalize 0 t.intro.proof

def D (i j : Nat) := conj (nat j)
  (conj (le j 14) (all 68 (iff (edge Q j 68) (Half.value i 68))))
def atIndex (i : Nat) := imp (le i 1) (ex 15 (D i 15))
def base := all 4 (imp (vacuous 4) (all 15 (imp (succAt 1 15) (D 4 15))))
def step := all 4 (imp (mem 4 1)
  (all 5 (imp (succAt 4 5) (all 15 (imp (D 4 15)
    (all 16 (imp (succAt 15 16) (D 5 16))))))))

private def startIndex : Tree (imp (nat 1) (ex 15 (succAt 1 15))) := by
  have k : Seq [nat 1] (imp (nat 1) (ex 5 (succAt 1 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 1 (by decide)
  have d : Seq [nat 1] (ex 15 (succAt 1 15)) := by
    apply Seq.deny _ (k.mp Seq.top).weak
    let u := all 15 (neg (succAt 1 15))
    have r : Seq [u,nat 1] u := Seq.top
    exact Seq.gen 5 (r.inst 5 (by decide)) (fresh (by decide))
  exact d.intro.proof

private def initial : Tree (imp (nat 1) (imp base (Induction.base (atIndex 0)))) := by
  let Γ := [base,nat 1]
  have a : Seq Γ base := Seq.top
  have b : Seq Γ (Induction.base (atIndex 0)) := by
    change Seq Γ (all 4 (imp (vacuous 4) (atIndex 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    let Δ := le 4 1::vacuous 4::Γ
    have f := a.spec.weak.weak.mp (Seq.top.weak : Seq Δ (vacuous 4))
    have w : Seq Δ (ex 15 (succAt 1 15)) := (Seq.mp.liftTree startIndex).mp Seq.top.weak.weak.weak
    exact Seq.obtainEx w (Seq.witness 15 (f.spec.weak.mp Seq.top)) (fresh (by decide)) (by decide)
  exact b.intro.intro.proof

private def action := all 15 (imp (D 4 15) (all 16 (imp (succAt 15 16) (D 5 16))))
private def nextValue : Tree (imp action (imp (ex 15 (D 4 15)) (ex 15 (D 5 15)))) := by
  let Γ := [D 4 15,ex 15 (D 4 15),action]
  have d : Seq Γ (D 4 15) := Seq.top
  have h : Seq Γ action := Seq.top.weak.weak
  have n : Seq Γ (imp (nat 15) (ex 16 (succAt 15 16))) :=
    (Seq.mp.liftTree successor).inst 15 (by decide)
  have a : Seq Γ (ex 15 (D 5 15)) := by
    apply Seq.obtainEx (n.mp d.first) _ (fresh (by decide)) (by decide)
    apply Seq.deny ((h.spec.mp d).spec.weak.mp Seq.top).weak
    have q : Seq (all 15 (neg (D 5 15))::succAt 15 16::Γ) (all 15 (neg (D 5 15))) := Seq.top
    exact q.inst 16 (by decide)
  exact (Seq.obtainEx Seq.top a (fresh (by decide)) (by decide)).intro.intro.proof

private def increment : Tree (imp (nat 1) (imp step (Induction.step (atIndex 0)))) := by
  let Γ := [step,nat 1]
  have h : Seq Γ step := Seq.top
  have k : Seq Γ (imp (succAt 4 5) (imp (le 5 1) (mem 4 1))) :=
    (Seq.mp.liftTree lower).mp Seq.top.weak
  have d : Seq Γ (Induction.step (atIndex 0)) := by
    change Seq Γ (all 4 (imp (atIndex 4) (all 5 (imp (succAt 4 5) (atIndex 5)))))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    let Δ := le 5 1::succAt 4 5::atIndex 4::Γ
    have s : Seq Δ (succAt 4 5) := Seq.top.weak
    have v : Seq Δ (atIndex 4) := Seq.top.weak.weak
    have u : Seq Δ (mem 4 1) := (k.weak.weak.weak.mp s).mp Seq.top
    have m := (h.spec.weak.weak.weak.mp u).spec.mp s
    have a : Seq Δ (le 4 1) := Seq.intro (Seq.boom u.weak Seq.top)
    exact ((Seq.mp.liftTree nextValue).mp m).mp (v.mp a)
  exact d.intro.intro.proof

def result := Induction.result (atIndex 0)

def segment : Tree (imp (nat 1) (imp base (imp step result))) := by
  let Γ := [step,base,nat 1]
  have n : Seq Γ (nat 1) := Seq.top.weak.weak
  have b := ((Seq.mp.liftTree initial).mp n).mp (Seq.top.weak : Seq Γ base)
  have s := ((Seq.mp.liftTree increment).mp n).mp (Seq.top : Seq Γ step)
  have t := Induction.proof (atIndex 0) ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree t).mp b).mp s).intro.intro.intro.proof

def derive : Tree (imp (nat 1) (imp base (imp step (ex 15 (D 1 15))))) := by
  let Γ := [step,base,nat 1]
  have n : Seq Γ (nat 1) := Seq.top.weak.weak
  have q := (((Seq.mp.liftTree segment).mp n).mp (Seq.top.weak : Seq Γ base)).mp
    (Seq.top : Seq Γ step)
  have s : Seq Γ (imp (nat 1) (atIndex 1)) := q.inst 1 (by decide)
  have b : Seq Γ (le 1 1) := Seq.intro (Seq.ax (.refl 1))
  exact ((s.mp n).mp b).intro.intro.intro.proof

end LTF.C.Hilbert.Readout.Iterate
