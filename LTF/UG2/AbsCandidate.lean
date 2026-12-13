import LTF.UG2.AbsElement
import LTF.UG2.AbsOuter
import LTF.UG2.AbsoluteRank

/-! G14. An elementary restriction at a lower cut comes with a target
rank and a comparison graph. Its rank is bounded by the ambient
hierarchy and its graph is bounded by the corresponding rectangle. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Ordered (op)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel ident together negative arrow equiv bounded boundedEx)
open Small (witnessRel obtainRel)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
open OpenB (read)
open LTF.B.EmbeddingFormula (elementary)
open AtomicClause (maps)

def alphaCast {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (hp : p.bound ≤ 512) (hq : q.bound ≤ 512)
    (e : Canonical.check 512 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Canonical.verified p q hp hq e)).mp d

private def graph := read (elementary (74 : Fin 120) 68 73)
private def height := read (LTF.B.EmbeddingFormula.limit (106 : Fin 140))
private def payload := conj height (conj (Small.rank 106 73)
  (conj graph (Small.agreesAt 68 39 74)))
private def base := conj model (conj (bothHere 68 39) (here 106))

private def bounds : Rule base (imp payload (bothHere 73 74)) := by
  have h : Seq [payload,base] base := Seq.top.weak
  have p : Seq [payload,base] payload := Seq.top
  have a := ((h.first.first.second.first.inst 106 (by decide)).inst 73 (by decide))
  have w := (a.mp h.second.second).mp p.second.first
  have e : Seq [payload,base] (maps 74 68 73) :=
    alphaCast p.second.second.first.first (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have k := ((((Seq.mp.liftTree (((mapSmall.inst 74 (by decide)).inst 68 (by decide)).inst 73 (by decide)).proof).mp h.first.first.first).mp (Seq.pair h.second.first.first w)).mp e)
  exact (Seq.pair w k).intro.intro.proof

private def graphTest : Rule model (imp (bothHere 68 73) (imp (here 74) (reads graph))) := by
  let Γ := [here 74,bothHere 68 73,model]
  have h : Seq Γ model := Seq.top.weak.weak
  have a : Seq Γ (bothHere 68 73) := Seq.top.weak
  have t := (Seq.mp.liftTree (Δ := []) (.generalize 5 (.generalize 3 (.generalize 4 elementRead))))
  have q := (((t.inst 74 (by decide +kernel)).inst 68 (by decide +kernel)).inst 73
    (by decide +kernel))
  have w := (((Seq.mp.liftTree q.proof).mp h).mp a).mp Seq.top
  have y : Seq Γ (reads graph) :=
    alphaCast w (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact y.intro.intro.intro.proof

private def payloadTest : Rule base (imp (bothHere 73 74) (reads payload)) := by
  let Γ := [bothHere 73 74,base]
  have h : Seq Γ base := Seq.top.weak
  have d : Seq Γ (bothHere 73 74) := Seq.top
  have a := h.first.first.first
  have w : Seq Γ (imp region (imp (here 106) (reads height))) :=
    (Seq.mp.liftTree (.generalize 64 Absolute.limit)).inst 106 (by decide +kernel)
  have z : Seq Γ (imp region (imp (here 106) (imp (here 73) (reads (Small.rank 106 73))))) :=
    ((Seq.mp.liftTree (.generalize 64 (.generalize 68 rank))).inst 106 (by decide +kernel)).inst
      73 (by decide +kernel)
  have b := (w.mp a).mp h.second.second
  have c := ((z.mp a).mp h.second.second).mp d.first
  have e := (((Seq.mp.liftTree graphTest).mp h.first).mp
    (Seq.pair h.second.first.first d.first)).mp d.second
  have f := ((((Seq.mp.liftTree agreementRead).mp a).mp h.second.first.first).mp
    h.second.first.second).mp d.second
  exact (together b (together c (together e f))).intro.intro.proof

def candidateRead : Rule model (imp (bothHere 68 39)
    (imp (here 106) (reads (Small.candidate 68 39)))) := by
  let Γ := [here 106,bothHere 68 39,model]
  have h : Seq Γ base := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have a : Seq (payload::Γ) (bothHere 73 74) := ((Seq.mp.liftTree bounds).mp h).weak.mp Seq.top
  have b : Seq (bothHere 73 74::Γ) (reads payload) :=
    ((Seq.mp.liftTree payloadTest).mp h).weak.mp Seq.top
  have z := twoEx 73 74 (fresh (by decide +kernel)) (fresh (by decide +kernel)) (by decide) a b
  have y : Seq Γ (reads (Small.candidate 68 39)) :=
    alphaCast z (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact y.intro.intro.intro.proof

end LTF.UG2.Absolute
