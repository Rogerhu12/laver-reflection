import LTF.UG2.Arity.RelEvaluation

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/RelCollect.lean. -/
/-! Collect the graph of the one-step operation by Separation. The
finite family of truth equations is read off via pair injectivity. -/
namespace LTF.UG2.Arity
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Truth

def keep (w : Nat) := ex 54 (ex 55 (conj (cell 30 w 54 55) (value 54 55)))
def lawAt (w : Nat) := iff (mem w 88) (conj (mem w 67) (keep w))
def law := all 0 (lawAt 0)

def collect : Tree (ex 88 law) := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have m : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset) (conj (mem 0 67) p)))) :=
    h.inst 67 (by decide +kernel)
  exact (align m (q := ex 88 law) (by decide +kernel)).proof

def cleanResult : Rule law (clean 88) := by
  let Γ := [mem 0 88,law]
  have h : Seq Γ law := Seq.top.weak
  have k := (h.spec.first.mp Seq.top).second
  let p := conj (cell 30 0 54 55) (value 54 55)
  have z : Seq Γ (carrier 30 0) := by
    apply Seq.obtainEx k _ (clearSlots (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide)
    have a : Seq (p::ex 55 p::Γ) p := Seq.top
    exact Seq.witness 54 (Seq.witness 55 a.first)
  exact (Seq.gen 0 z.intro (clearSlots (by decide +kernel))).intro.proof

private def checkValue : Rule law (imp (query 88 56 47) (value 56 47)) := by
  let Γ := [query 88 56 47,law]
  have h : Seq Γ law := Seq.top.weak
  have d : Seq Γ (lawAt 16) := h.inst 16 (by decide +kernel)
  have u : Seq Γ (imp (op 16 54 55) (imp (op 16 56 47)
      (conj (eq 54 56) (eq 55 47)))) :=
    (((((Seq.mp.liftTree inject).inst 16 (by decide)).inst 54 (by decide)).inst 55
      (by decide)).inst 56 (by decide)).inst 47 (by decide)
  have z : Seq Γ (value 56 47) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let a := conj (mem 16 88) (op 16 56 47)
    have x : Seq (a::Γ) a := Seq.top
    apply Seq.obtainEx (d.first.weak.mp x.first).second _
      (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := conj (cell 30 16 54 55) (value 54 55)
    have y : Seq (p::ex 55 p::a::Γ) p := Seq.top
    have e := (u.weak.weak.weak.mp y.first.second.second).mp x.second.weak.weak
    have t : Seq (p::ex 55 p::a::Γ) (value 56 55) := eqMove e.first y.second (by decide +kernel)
    exact eqMove e.second t (by decide +kernel)
  exact z.intro.intro.proof

def readAt : Rule (bounds 30 67) (imp law (imp (Tuple.maps 47 100 30) (imp (mem 56 101)
    (iff (query 88 56 47) (value 56 47))))) := by
  let Γ := [mem 56 101,Tuple.maps 47 100 30,law,bounds 30 67]
  have h : Seq Γ law := Seq.top.weak.weak
  have t : Seq Γ (Tuple.maps 47 100 30) := Seq.top.weak
  have m : Seq Γ (mem 56 101) := Seq.top
  have b : Seq Γ (bounds 30 67) := Seq.top.weak.weak.weak
  have f : Seq Γ (imp (carrier 30 16) (mem 16 67)) := b.inst 16 (by decide)
  have d : Seq Γ (lawAt 16) := h.inst 16 (by decide +kernel)
  have u : Seq Γ (ex 16 (op 16 56 47)) :=
    convert (((Seq.mp.liftTree RelSyntax.pairExists).inst 56 (by decide)).inst 47 (by decide))
      (by decide)
  have z : Seq (value 56 47::Γ) (query 88 56 47) := by
    apply Seq.obtainEx u.weak _ (clearSlots (by decide +kernel)) (by decide)
    let Δ := op 16 56 47::value 56 47::Γ
    have c : Seq Δ (cell 30 16 56 47) := Seq.pair m.weak.weak (Seq.pair t.weak.weak Seq.top)
    have a : Seq Δ (carrier 30 16) := convert (Seq.witness 56 (Seq.witness 47 c)) (by decide)
    have v : Seq Δ (value 56 47) := Seq.top.weak
    have k : Seq Δ (keep 16) := align (Seq.witness 56 (Seq.witness 47 (Seq.pair c v)))
      (by decide +kernel)
    have l := d.second.weak.weak.mp (Seq.pair (f.weak.weak.mp a) k)
    exact Seq.witness 16 (Seq.pair l Seq.top)
  exact (Seq.pair ((Seq.mp.liftTree checkValue).mp h) z.intro).intro.intro.intro.intro.proof

end Truth
end LTF.UG2.Arity
