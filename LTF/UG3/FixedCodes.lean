import LTF.UG3.CodeClosure

/-! The fixed points in the source form a set by separation. If all
    naturals and ordered pairs of fixed points are fixed, minimality of
    the generated language places every one of its codes in this set. -/
namespace LTF.UG3.CodeFix
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open CodeClosure (fresh natAt)
open Ordered (op)
open EntryCanon (query)
set_option maxRecDepth 8192

def stable (x : Nat) := conj (mem x 3) (query 5 x x)
def fixedNaturals := all 60 (imp (natAt 60) (stable 60))
def paired := all 60 (all 61 (all 62 (imp (conj (stable 60) (stable 61))
  (imp (op 62 60 61) (stable 62)))))
def inputs := conj fixedNaturals (conj paired (conj (natAt 6) AtomicClause.lang))
def fixedAll := all 60 (imp (mem 60 7) (stable 60))

private def points := all 60 (iff (mem 60 8) (stable 60))

private def separate : Tree (ex 8 points) := by
  let p := query 5 0 0
  let a := all p.domain (ex p.subset p.defining)
  have t : Seq [] a := ⟨Tree.omitBind a a.bound (.leaf (.separation p))⟩
  have u : Seq [] (ex 8 points) := Alpha.convert (t.inst 3 (by decide)) (by decide)
  exact u.proof

private def containsNats : Rule (conj points fixedNaturals) CodeClosure.naturals := by
  let p := conj points fixedNaturals
  have h : Seq [p] p := Seq.top
  have r := Seq.intro (h.first.spec.second.weak.mp (h.second.spec.weak.mp Seq.top))
  exact (Seq.gen 60 r (fresh (by decide))).intro.proof

private def closedPairs : Rule (conj points paired) CodeClosure.paired := by
  let p := conj points paired
  let a := conj (mem 60 8) (mem 61 8)
  let Γ := [op 62 60 61,a,p]
  have h : Seq Γ p := Seq.top.weak.weak
  have d : Seq Γ a := Seq.top.weak
  have m : Seq Γ (iff (mem 61 8) (stable 61)) := h.first.inst 61 (by decide)
  have n : Seq Γ (iff (mem 62 8) (stable 62)) := h.first.inst 62 (by decide)
  have t := Seq.pair (h.first.spec.first.mp d.first) (m.first.mp d.second)
  have u := n.second.mp ((h.second.spec.spec.spec.mp t).mp Seq.top)
  have k := Seq.gen 62 u.intro.intro (fresh (by decide))
  exact (Seq.gen 60 (Seq.gen 61 k (fresh (by decide))) (fresh (by decide))).intro.proof

def fixed : Rule inputs fixedAll := by
  have h : Seq [inputs] inputs := Seq.top
  have z : Seq [inputs] fixedAll := by
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fresh (by decide)) (by decide)
    have a : Seq [points,inputs] points := Seq.top
    have m := (Seq.mp.liftTree containsNats).mp (Seq.pair a h.first.weak)
    have n := (Seq.mp.liftTree closedPairs).mp (Seq.pair a h.second.first.weak)
    have t := (Seq.mp.liftTree CodeClosure.bounded).mp
      (Seq.pair m (Seq.pair n h.second.second.weak))
    exact Seq.gen 60 (Seq.intro (a.spec.first.weak.mp (t.spec.weak.mp Seq.top))) (fresh (by decide))
  exact z.intro.proof

end LTF.UG3.CodeFix
