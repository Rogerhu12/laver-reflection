import LTF.UG2.HeightGap
import LTF.C.FastAlpha
import LTF.C.SlotPair

/-! G10–G11, common graph construction. A pair in the separated graph
has the required value whenever its input lies in the domain, and has
value eta at gamma. We need no condition on pairs at other inputs. -/
namespace LTF.UG2.Extension
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Ordered (op)
open Descent (edge)
open EntryCanon (query)
open LTF.U1.Junk (clearSlots)
open LTF.U1 (Rule)
set_option maxRecDepth 8192

def specAt (i a : Nat) := conj (imp (mem i 30) (edge 66 i a))
  (imp (eq i 27) (eq a 90))
private def keep (w : Nat) := ex 37 (ex 38 (conj (op w 37 38) (specAt 37 38)))
def graph := all 0 (iff (mem 0 63) (conj (mem 0 62) (keep 0)))
def covers := conj (PairEnvelope.cover 60 61) (PairEnvelope.cover 61 62)

def align {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : FastAlpha.agrees (max p.bound q.bound) p q) : Seq Γ q :=
  (Seq.mp.liftTree (FastAlpha.convert (max p.bound q.bound) p q h)).mp d

def separate : Tree (ex 63 graph) := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have z : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 62) (keep 0))))) := h.inst 62 (by decide +kernel)
  exact (align z (q := ex 63 graph) (by decide +kernel)).proof

private def canon : Tree (iff (query 63 37 38) (edge 63 37 38)) := by
  have a : Seq [] (all 20 (all 21 (all 22
      (iff (query 20 21 22) (edge 20 21 22))))) :=
    ⟨.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))⟩
  exact (((a.inst 63 (by decide +kernel)).inst 37 (by decide +kernel)).inst 38 (by decide +kernel)).proof

private def identify : Rule (op 34 40 41)
    (imp (op 34 37 38) (conj (eq 40 37) (eq 41 38))) := by
  have z : Seq [] (all 31 (all 32 (all 33 (all 34 (all 30
      (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
    ⟨.generalize 31 (.generalize 32 (.generalize 33
      (.generalize 34 (.generalize 30 Ordered.inject))))⟩
  exact (((((z.inst 40 (by decide +kernel)).inst 41 (by decide +kernel)).inst 37 (by decide +kernel)).inst 38
    (by decide +kernel)).inst 34 (by decide +kernel)).proof

private def test := conj (op 34 40 41) (specAt 40 41)
private def cell := conj (mem 34 63) (op 34 37 38)

def read : Rule graph (all 37 (all 38 (imp (edge 63 37 38) (specAt 37 38)))) := by
  let Γ := [edge 63 37 38,graph]
  have g : Seq Γ graph := Seq.top.weak
  have u : Seq Γ (iff (mem 34 63) (conj (mem 34 62) (ex 40 (ex 41 test)))) := by
    have t : Seq Γ (iff (mem 34 63) (conj (mem 34 62) (keep 34))) := g.inst 34 (by decide +kernel)
    exact align t (by decide +kernel)
  have a : Seq Γ (ex 34 cell) :=
    Alpha.convert ((Seq.mp.liftTree canon).second.mp (Seq.top : Seq Γ (edge 63 37 38))) (by decide +kernel)
  have b : Seq Γ (specAt 37 38) := by
    apply Seq.obtainEx a _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have c : Seq (cell::Γ) cell := Seq.top
    apply Seq.obtainEx (u.first.weak.mp c.first).second _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Δ := test::ex 41 test::cell::Γ
    have t : Seq Δ test := Seq.top
    have e := ((Seq.mp.liftTree identify).mp t.first).mp c.second.weak.weak
    have v : Seq Δ (specAt 37 41) := eqMove e.first t.second (by decide +kernel)
    exact eqMove e.second v (by decide +kernel)
  exact (Seq.gen 37 (Seq.gen 38 b.intro (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))).intro.proof

private def both := conj (mem 37 60) (mem 38 60)

def write : Rule (conj graph covers) (all 37 (all 38
    (imp both (imp (specAt 37 38) (edge 63 37 38))))) := by
  let Γ := [specAt 37 38,both,conj graph covers]
  have h : Seq Γ (conj graph covers) := Seq.top.weak.weak
  have d : Seq Γ (iff (mem 34 63) (conj (mem 34 62) (keep 34))) :=
    h.first.inst 34 (by decide +kernel)
  have r : Seq Γ (ex 30 (op 30 37 38)) :=
    ((Seq.mp.liftTree (Tree.generalize 31 (Tree.generalize 32 SlotPair.pair))).inst 37
      (by decide +kernel)).inst 38 (by decide +kernel)
  have a : Seq Γ (ex 34 (op 34 37 38)) := Alpha.convert r (by decide +kernel)
  have b : Seq Γ (ex 34 cell) := by
    apply Seq.obtainEx a _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Δ := op 34 37 38::Γ
    have w : Seq Δ (op 34 37 38) := Seq.top
    have t : Seq Δ (keep 34) := Seq.witness 37 (Seq.witness 38 (Seq.pair w Seq.top.weak))
    have bound := (((Seq.mp.liftTree PairEnvelope.boundPair).mp h.second.weak).mp
      Seq.top.weak.weak).mp w
    exact Seq.witness 34 (Seq.pair (d.second.weak.mp (Seq.pair bound t)) w)
  have q : Seq Γ (query 63 37 38) := Alpha.convert b (by decide +kernel)
  have e := (Seq.mp.liftTree canon).first.mp q
  exact (Seq.gen 37 (Seq.gen 38 e.intro.intro (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))).intro.proof

end LTF.UG2.Extension
