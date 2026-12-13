import LTF.U1.Geometry
import LTF.C.Ordered

namespace LTF.UG3
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Descent (edge)
open Ordered (op)

namespace Prefix
private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def test (w : Nat) := ex 33 (ex 34 (conj (mem 33 80) (op w 33 34)))
private def law := all 0 (iff (mem 0 Right.U) (conj (mem 0 87) (test 0)))

private def separate : Tree (ex Right.U law) := by
  let p := test 0
  let s := all p.domain (ex p.subset p.defining)
  have d : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have e : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 87) (test 0))))) := d.inst 87 (by decide)
  have u : Seq [] (ex Right.U law) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have r : Seq [all 0 (iff (mem 0 p.subset) (conj (mem 0 87) (test 0)))]
        (all 0 (iff (mem 0 p.subset) (conj (mem 0 87) (test 0)))) := Seq.top
    apply Seq.deny r.weak
    exact (Seq.top (p := all Right.U (neg law))).inst p.subset (by decide)
  exact u.proof

private def over : Tree (imp (test 16) (imp (op 16 110 111) (mem 110 80))) := by
  let a := conj (mem 33 80) (op 16 33 34)
  let Γ := [op 16 110 111,test 16]
  have d : Seq Γ (test 16) := Seq.top.weak
  have j : Seq [] (all 30 (all 31 (all 32 (imp (op 30 31 32) (imp (op 30 33 34)
      (conj (eq 31 33) (eq 32 34))))))) :=
    ⟨.generalize 30 (.generalize 31 (.generalize 32 Ordered.inject))⟩
  have k : Seq [] (imp (op 16 110 111) (imp (op 16 33 34)
      (conj (eq 110 33) (eq 111 34)))) :=
    ((j.inst 16 (by decide)).inst 110 (by decide)).inst 111 (by decide)
  have u : Seq Γ (mem 110 80) := by
    apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (Seq.top (p := ex 34 a)) _ (fresh (by decide)) (by decide)
    have h : Seq (a::ex 34 a::Γ) a := Seq.top
    have v := (((Seq.mp.liftTree k.proof).mp (Seq.top (p := op 16 110 111)).weak.weak).mp h.second).first
    apply Seq.raa h.first.weak
    exact eqMove v.weak (Seq.top (p := neg (mem 110 80))) rfl
  exact u.intro.intro.proof

private def entry : Seq [] (all 20 (iff (EntryCanon.query 20 110 111) (edge 20 110 111))) := by
  let p := Formula.iff (EntryCanon.query 20 21 22) (edge 20 21 22)
  have c : Seq [] (all 21 (all 22 p)) := ⟨.generalize 21 (.generalize 22 EntryCanon.canonical)⟩
  exact Seq.gen 20 ((c.inst 110 (by decide)).inst 111 (by decide)) (fresh (by decide))

private def read : Rule law prefixU := by
  have u : Seq [law] law := Seq.top
  have d : Seq [law] (iff (mem 16 Right.U) (conj (mem 16 87) (test 16))) := u.inst 16 (by decide)
  have a : Seq [] (iff (EntryCanon.query Right.U 110 111) (edge Right.U 110 111)) :=
    entry.inst Right.U (by decide)
  have b : Seq [] (iff (EntryCanon.query 87 110 111) (edge 87 110 111)) := entry.inst 87 (by decide)
  have f : Seq [edge Right.U 110 111,law] (conj (mem 110 80) (edge 87 110 111)) := by
    apply Seq.obtainEx ((Seq.mp.liftTree a.second.proof).mp Seq.top) _ (fresh (by decide)) (by decide)
    have h : Seq [conj (mem 16 Right.U) (op 16 110 111),edge Right.U 110 111,law]
        (conj (mem 16 Right.U) (op 16 110 111)) := Seq.top
    have r := d.first.weak.weak.mp h.first
    exact Seq.pair (((Seq.mp.liftTree over).mp r.second).mp h.second)
      ((Seq.mp.liftTree b.first.proof).mp (Seq.witness 16 (Seq.pair r.first h.second)))
  have v : Seq [conj (mem 110 80) (edge 87 110 111),law] (edge Right.U 110 111) := by
    let t := conj (mem 110 80) (edge 87 110 111)
    have r : Seq [t,law] t := Seq.top
    apply Seq.obtainEx ((Seq.mp.liftTree b.second.proof).mp r.second) _ (fresh (by decide)) (by decide)
    let z := conj (mem 16 87) (op 16 110 111)
    have h : Seq [z,t,law] z := Seq.top
    have m : Seq [z,t,law] (test 16) := by
      apply Seq.deny (Seq.pair r.first.weak h.second).weak
      have c : Seq [all 33 (neg (ex 34 (conj (mem 33 80) (op 16 33 34)))),z,t,law]
          (all 33 (neg (ex 34 (conj (mem 33 80) (op 16 33 34))))) := Seq.top
      have i : Seq [all 33 (neg (ex 34 (conj (mem 33 80) (op 16 33 34)))),z,t,law]
          (neg (ex 34 (conj (mem 110 80) (op 16 110 34)))) := c.inst 110 (by decide)
      exact i.dne.inst 111 (by decide)
    exact (Seq.mp.liftTree a.first.proof).mp (Seq.witness 16
      (Seq.pair (d.second.weak.weak.mp (Seq.pair h.first m)) h.second))
  exact (Seq.gen 110 (Seq.gen 111 (Seq.pair f.intro v.intro)
    (fresh (by decide))) (fresh (by decide))).intro.proof

/-- G32. Restriction of the original sequence with an exact converse on every query. -/
def graph : Tree (ex Right.U prefixU) := (Stage.liftEx Right.U read).mp separate
end Prefix
end LTF.UG3
