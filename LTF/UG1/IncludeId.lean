import LTF.UG1.IncludeDefs
import LTF.UG1.RelFixes

/-! Read an assertion of agreement for identical assignments as the
full elementary-map test. Each input assignment also witnesses its own
transport along the given identity graph. -/
namespace LTF.UG1.Include
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Junk (clearSlots)
open LTF.UG1.Rel (graph fastConvert inputTuple existsAt transports same)
set_option maxRecDepth 16384

namespace Id

def includes := all 37 (imp (mem 37 30) (mem 37 91))
def fixed := all 37 (imp (mem 37 30) (query 92 37 37))
def bundle := conj (graph 92 30) (conj includes fixed)

private def bounds : Rule restricted includes := by
  have h : Seq [restricted] restricted := Seq.top
  let rank := ((conj OpenB.low OpenB.domainStage).change 1 90).change 3 91
  have k : Seq [restricted] (imp rank (Endpoint.trans 91)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 OpenB.transitiveDomain))).inst
      90 (by decide +kernel)).inst 91 (by decide +kernel)
  have u : Seq [restricted] rank :=
    fastConvert (Seq.pair h.first.second.first.second.second h.first.second.second.second.first)
      (by decide +kernel)
  have b : Seq [restricted] (imp (mem 30 91) (all 41 (imp (mem 41 30) (mem 41 91)))) :=
    (k.mp u).inst 30 (by decide +kernel)
  have q := b.mp h.first.second.second.second.second.first
  exact (Alpha.convert q (q := includes) (by decide +kernel)).intro.proof

def prepare : Rule restricted bundle := by
  have h : Seq [restricted] restricted := Seq.top
  have d := h.second.first
  have g : Seq [restricted] (graph 92 30) := fastConvert d.first (by decide +kernel)
  let t := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have k : Seq [restricted] (iff (query 92 37 37) (Descent.edge 92 37 37)) :=
    (((Seq.mp.liftTree t).inst 92 (by decide +kernel)).inst 37 (by decide +kernel)).inst 37 (by decide +kernel)
  have f : Seq [restricted] (imp (mem 37 30) (Descent.edge 92 37 37)) :=
    d.second.inst 37 (by decide +kernel)
  have z := Seq.gen 37 (Seq.intro (k.second.weak.mp (f.weak.mp Seq.top)))
    (clearSlots (by decide +kernel))
  exact (Seq.pair g (Seq.pair ((Seq.mp.liftTree bounds).mp h) z)).intro.proof

def maps : Rule bundle (Tuple.maps 92 30 91) := by
  let Γ := [query 92 36 37,bundle]
  have h : Seq Γ bundle := Seq.top.weak
  have d : Seq Γ (Rel.domainAt 92 30 36 37) :=
    ((((Seq.mp.liftTree Rel.inputAt).inst 92 (by decide +kernel)).inst 30
      (by decide +kernel)).inst 36 (by decide +kernel)).inst 37 (by decide +kernel)
  have x := (d.mp h.first).mp Seq.top
  have t : Seq Γ (imp (Coordinate.total 92 30) (Coordinate.single 92 30)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 92 (by decide +kernel)).inst 30 (by decide +kernel)
  have u := (t.mp h.first.second).spec.mp x
  have k : Seq Γ (imp (query 92 36 36) (imp (query 92 36 37) (eq 36 37))) :=
    (u.inst 36 (by decide +kernel)).inst 37 (by decide +kernel)
  have f : Seq Γ (imp (mem 36 30) (query 92 36 36)) := h.second.second.inst 36 (by decide +kernel)
  have m := eqMove ((k.mp (f.mp x)).mp Seq.top) x rfl
  have r := h.second.first.spec.mp m
  have z := Seq.gen 36 (Seq.gen 37 r.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  exact (Seq.pair Seq.top.first z).intro.proof

private def move : Rule bundle (imp inputTuple (transports 92 100 104 104)) := by
  let Γ := [mem 36 100,inputTuple,bundle]
  have s : Seq Γ inputTuple := Seq.top.weak
  have h : Seq Γ bundle := Seq.top.weak.weak
  have z : Seq Γ (Rel.move 92 104 104 36) := by
    apply Seq.obtainEx (s.first.second.spec.mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := conj (query 104 36 37) (all 38 (imp (query 104 36 38) (eq 37 38)))
    have a : Seq (p::Γ) p := Seq.top
    have y := h.second.second.spec.weak.mp (s.second.spec.spec.weak.mp a.first)
    have k : Seq (p::Γ) (ex 46 (Rel.entry 92 104 104 36 37 46)) :=
      existsAt 37 (Seq.pair a.first (Seq.pair a.first y)) (by decide +kernel)
    exact existsAt 37 k (by decide +kernel)
  exact (Seq.gen 36 z.intro (clearSlots (by decide +kernel))).intro.intro.proof

def comparison := all 104 (imp inputTuple (ex 105 (conj (Tuple.maps 105 100 91)
  (conj (transports 92 100 104 105) (same 106 101 102 104 103 105)))))
def result := conj Rel.language (conj Rel.left (conj Rel.right comparison))
def response := Height.block [101,102,103] result
def normalized := conj (Tuple.maps 92 30 91) (all 100 (imp Rel.natural response))

private def compareAll : Rule bundle (imp Rel.Fixed.agrees comparison) := by
  let Γ := [inputTuple,Rel.Fixed.agrees,bundle]
  have s : Seq Γ inputTuple := Seq.top
  have a : Seq Γ Rel.Fixed.agrees := Seq.top.weak
  have h : Seq Γ bundle := Seq.top.weak.weak
  have v := Seq.intro (h.second.first.spec.weak.mp (s.second.spec.spec.weak.mp Seq.top))
  have k := Seq.gen 36 (Seq.gen 37 v (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  have m := ((Seq.mp.liftTree move).mp h).mp s
  have w : Seq Γ (ex 105 (conj (Tuple.maps 105 100 91)
      (conj (transports 92 100 104 105) (same 106 101 102 104 103 105)))) :=
    existsAt 104 (Seq.pair (Seq.pair s.first k) (Seq.pair m (a.spec.mp s))) (by decide +kernel)
  exact (Seq.gen 104 w.intro (clearSlots (by decide +kernel))).intro.intro.proof

def derive : Rule bundle (imp Rel.Fixed.raw normalized) := by
  let Γ := [Rel.Fixed.result,Rel.natural,Rel.Fixed.raw,bundle]
  have d : Seq Γ Rel.Fixed.result := Seq.top
  have h : Seq Γ bundle := Seq.top.weak.weak.weak
  have k := ((Seq.mp.liftTree compareAll).mp h).mp d.second.second.second
  have z : Seq Γ response := Seq.witness 101 (Seq.witness 102 (Seq.witness 103
    (Seq.pair d.first (Seq.pair d.second.first (Seq.pair d.second.second.first k)))))
  have u := (Height.unpack [101,102,103] z (by decide +kernel)).intro
  have r : Seq [Rel.Fixed.raw,bundle] Rel.Fixed.raw := Seq.top
  have q := Seq.gen 100 (u.mp (r.spec.weak.mp Seq.top)).intro (clearSlots (by decide +kernel))
  exact (Seq.pair ((Seq.mp.liftTree maps).mp Seq.top.weak) q).intro.intro.proof

end Id

def useId : Rule restricted (imp (raw 30 91) inclusion) := by
  let Γ := [raw 30 91,restricted]
  have p : Seq Γ (raw 30 91) := Seq.top
  have h : Seq Γ restricted := Seq.top.weak
  have r : Seq Γ Rel.Fixed.raw := Rel.Truth.fastAlign p (by decide +kernel)
  have q := ((Seq.mp.liftTree Id.derive).mp ((Seq.mp.liftTree Id.prepare).mp h)).mp r
  have z : Seq Γ inclusion := Rel.Truth.fastAlign q (by decide +kernel)
  exact z.intro.intro.proof

end LTF.UG1.Include
