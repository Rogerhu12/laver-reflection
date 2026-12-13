import LTF.C.TruncatedMap
import LTF.C.Growth

/-! Separation on the critical sequence gives a restriction with an
exact lookup law, including indices outside the cutoff. -/
namespace LTF.C.Hilbert.IndexCut
open Formula Ordered
open EntryCanon (query)
open ChainTail (atIndex)

def agrees := all 24 (all 26 (iff (query 51 24 26) (conj (mem 24 31) (atIndex 24 26))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def law (s g k : Nat) := all 24 (all 26
  (iff (query s 24 26) (conj (mem 24 k) (query g 24 26))))

private def compare : Tree (imp (op 16 37 38) (imp (op 16 24 26)
    (conj (eq 37 24) (eq 38 26)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 37 38) (imp (op 16 24 26)
      (conj (eq 37 24) (eq 38 26)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 37 (by decide)).inst 38 (by decide)).inst
      24 (by decide)).inst 26 (by decide)
  exact h.proof

private def inside : Tree (imp Truncated.definition (imp (query 53 24 26) (mem 24 51))) := by
  let Γ := [query 53 24 26,Truncated.definition]
  have h : Seq Γ Truncated.definition := Seq.top.weak
  have a : Seq Γ (iff (mem 16 53) (conj (mem 16 52) (Truncated.keep 16))) :=
    h.inst 16 (by decide)
  have d : Seq Γ (mem 24 51) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let t := conj (mem 16 53) (op 16 24 26)
    have w : Seq (t::Γ) t := Seq.top
    apply Seq.obtainEx (a.first.weak.mp w.first).second _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let p := Truncated.coordinate 16
    have v : Seq (p::ex 38 p::t::Γ) p := Seq.top
    have e := ((Seq.mp.liftTree compare).mp v.second).mp w.second.weak.weak
    exact eqMove e.first v.first rfl
  exact d.intro.intro.proof

private def exactLaw : Tree (imp Truncated.definition (law 53 52 51)) := by
  let Γ := [Truncated.definition]
  have h : Seq Γ Truncated.definition := Seq.top
  have u := (Seq.mp.liftTree Truncated.lookup).mp h
  have a : Seq Γ (imp (mem 24 51) (all 38 (iff (query 53 24 38) (query 52 24 38)))) :=
    u.inst 24 (by decide)
  have b : Seq Γ (imp (query 53 24 26) (conj (mem 24 51) (query 52 24 26))) := by
    apply Seq.intro
    have x := ((Seq.mp.liftTree inside).mp h.weak).mp Seq.top
    have k : Seq (query 53 24 26::Γ) (iff (query 53 24 26) (query 52 24 26)) :=
      (a.weak.mp x).inst 26 (by decide)
    exact Seq.pair x (k.first.mp Seq.top)
  have c : Seq Γ (imp (conj (mem 24 51) (query 52 24 26)) (query 53 24 26)) := by
    apply Seq.intro
    let p := conj (mem 24 51) (query 52 24 26)
    have v : Seq (p::Γ) p := Seq.top
    have k : Seq (p::Γ) (iff (query 53 24 26) (query 52 24 26)) :=
      (a.weak.mp v.first).inst 26 (by decide)
    exact k.second.mp v.second
  exact (Seq.gen 24 (Seq.gen 26 (Seq.pair b c) (fresh (by decide))) (fresh (by decide))).intro.proof

private def restricted : Tree (ex 53 (law 53 52 51)) := by
  have d : Seq [] (ex 53 (law 53 52 51)) := by
    apply Seq.obtainEx (Seq.mp.liftTree Truncated.separate) _ (fresh (by decide)) (by decide)
    exact Seq.witness 53 ((Seq.mp.liftTree exactLaw).mp Seq.top)
  exact d.proof

def derive : Tree (ex 51 agrees) := by
  let u := Tree.generalize 51 (Tree.generalize 52 restricted)
  have d : Seq [] (ex 53 (law 53 7 31)) :=
    ((Seq.mp.liftTree u).inst 31 (by decide)).inst 7 (by decide)
  have n : Seq [all 51 (neg agrees)] (all 51 (neg agrees)) := Seq.top
  have t : Seq [all 51 (neg agrees)] (neg (law 53 7 31)) := n.inst 53 (by decide)
  exact (Seq.deny (Seq.gen 53 t (fresh (by decide))) d.weak).proof

end LTF.C.Hilbert.IndexCut
