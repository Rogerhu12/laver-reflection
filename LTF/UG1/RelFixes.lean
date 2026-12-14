import LTF.UG1.RelFixedTuple
import LTF.UG1.RelSupply

/-! The same small assignment occurs on both sides. Only the two
padded assignments vary with the ambient embedding. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace Fixed

def agrees := all 104 (imp inputTuple (same 106 101 102 104 103 104))
private def data := conj conditions (conj relative ambientAgreement)
private def ctx := [ambientResult,padded 104 74 30 84,inputTuple,data]
private def readCtx := codeReads::mem 106 101::ctx

private def compareAt : Seq readCtx (iff (query 102 106 104) (query 103 106 104)) := by
  have c : Seq readCtx codeReads := Seq.top
  have a : Seq readCtx ambientResult := Seq.top.weak.weak
  have p : Seq readCtx (padded 104 74 30 84) := Seq.top.weak.weak.weak
  have m : Seq readCtx inputTuple := Seq.top.weak.weak.weak.weak
  have h : Seq readCtx data := Seq.top.weak.weak.weak.weak.weak
  have t : Seq readCtx tuples :=
    Seq.pair h.first (Seq.pair m (Seq.pair p (Seq.pair a.first a.second.first)))
  have u := (Seq.mp.liftTree fixedTuple).mp t
  have l := c.second.first.spec.spec.mp (Seq.pair m p)
  have r : Seq readCtx (RelSyntax.reading 104 75 91 85 103 73 106 107) :=
    fastConvert c.second.second (by decide +kernel)
  have e := a.second.second.spec.mp c.first
  exact RelSyntax.chainRead l (RelSyntax.chainRead e (RelSyntax.flipRead (r.spec.spec.mp u)))

private def compareAll : Seq ctx (same 106 101 102 104 103 104) := by
  have h : Seq ctx data := Seq.top.weak.weak.weak
  have t := Seq.obtainEx (h.second.first.spec.weak.mp Seq.top) compareAt
    (clearSlots (by decide +kernel)) (by decide +kernel)
  exact Seq.gen 106 t.intro (clearSlots (by decide +kernel))

private def assignments : Rule data agrees := by
  let Γ := [inputTuple,data]
  have h : Seq Γ data := Seq.top.weak
  have d : Seq Γ extensionData := Seq.pair h.first.first (Seq.pair h.first.second.first Seq.top)
  have z : Seq Γ (same 106 101 102 104 103 104) := by
    apply Seq.obtainEx ((Seq.mp.liftTree extendTuple).mp d) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.obtainEx (h.second.second.spec.weak.mp Seq.top.first) compareAll
      (clearSlots (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 104 z.intro (clearSlots (by decide +kernel))).intro.proof

def target := all 37 (imp (mem 37 91) (mem 37 85))
def given := conj original (conj inside (conj target (conj image fixes)))
def result := conj language (conj left (conj right agrees))
def response := Height.block [101,102,103] result
def raw := all 100 (imp natural response)

private def lower : Rule given sub := by
  let Γ := [mem 37 30,given]
  have h : Seq Γ given := Seq.top.weak
  have e : Seq Γ (imp original (imp (conj (query 86 37 37) image)
      (iff (mem 37 30) (mem 37 91)))) :=
    (Seq.mp.liftTree (Tree.generalize 36 Rel.membership)).inst 37 (by decide +kernel)
  have q := h.second.second.second
  have m := ((e.mp h.first).mp (Seq.pair (q.second.spec.mp Seq.top) q.first)).first.mp Seq.top
  exact (Seq.gen 37 m.intro (clearSlots (by decide +kernel))).intro.proof

private def allCtx := [small,ambient,succAt 100 70,natural,given]
private def atLength : Seq allCtx response := by
  have s : Seq allCtx small := Seq.top
  have a : Seq allCtx ambient := Seq.top.weak
  have i : Seq allCtx (succAt 100 70) := Seq.top.weak.weak
  have n : Seq allCtx natural := Seq.top.weak.weak.weak
  have h : Seq allCtx given := Seq.top.weak.weak.weak.weak
  have b : Seq allCtx large := Seq.pair a.first (Seq.pair a.second.first a.second.second.first)
  have d : Seq allCtx comparisonData := Seq.pair (Seq.pair h.second.first h.second.second.first)
    (Seq.pair n (Seq.pair i (Seq.pair s b)))
  have t : Seq allCtx (Coordinate.total 86 84) := fastConvert h.first.first.first.second (by decide +kernel)
  have p := h.second.second.second
  have c : Seq allCtx conditions := Seq.pair i (Seq.pair h.second.first
    (Seq.pair p.first (Seq.pair t (Seq.pair p.second ((Seq.mp.liftTree lower).mp h)))))
  have r := (Seq.mp.liftTree relativize).mp d
  have q := (Seq.mp.liftTree assignments).mp (Seq.pair c (Seq.pair r a.second.second.second))
  exact Seq.witness 101 (Seq.witness 102 (Seq.witness 103
    (Seq.pair s.first (Seq.pair s.second.first (Seq.pair s.second.second q)))))

private def each : Rule given (imp natural (imp (succAt 100 70) response)) := by
  let Γ := [succAt 100 70,natural,given]
  have h : Seq Γ given := Seq.top.weak.weak
  have s := ((Seq.mp.liftTree (Rel.realize satisfaction)).mp h.first).mp Seq.top.weak
  have a := (((Seq.mp.liftTree Rel.supply).mp h.first).mp Seq.top.weak).mp Seq.top
  have x := Height.unpack [101,102,103] atLength (by decide +kernel)
  have y := Height.unpack [71,72,73] x.intro (by decide +kernel)
  exact ((y.intro.mp a).mp s).intro.intro.intro.proof

def byFixation : Rule given raw := by
  have h : Seq [given] given := Seq.top
  have k := ((Seq.mp.liftTree each).mp h).weak.mp Seq.top
  have e : Seq [natural,given] (ex 70 (succAt 100 70)) :=
    Alpha.convert ((Seq.mp.liftTree (Tree.generalize 60 Levels.successor)).inst 100
      (by decide +kernel)) (by decide +kernel)
  have z : Seq [natural,given] response :=
    Seq.obtainEx e (k.weak.mp Seq.top) (clearSlots (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 100 z.intro (clearSlots (by decide +kernel))).intro.proof

end Fixed
end LTF.UG1.Rel
