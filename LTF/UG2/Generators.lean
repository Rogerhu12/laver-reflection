import LTF.UG2.Canonical
import LTF.UG2.ExtTrace

/-! G10 and G11. Both maps use height eta and the same stage V_eta.
Identity uses elementary inclusion and does not need a separate truth
construction on the smaller level. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry
open LTF.U1.Junk (clearSlots)
open Extension (align extended rangeOf)
open Descent (edge I)
open Stage (elt g)
open Height (clean describes D)
open EntryCanon (query)
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private def mapAt (j : Fin 100) :=
  OpenB.read (B.EmbeddingFormula.elementary j 30 91)

private def rangeRule : Rule (mapAt 66) (rangeOf 66) := by
  have h : Seq [mapAt 66] (mapAt 66) := Seq.top
  have r : Seq [mapAt 66] (all 37 (all 38 (imp (query 66 37 38) (mem 38 91)))) :=
    align h.first.second (by decide)
  have d : Seq [mapAt 66] (iff (query 66 37 38) (edge 66 37 38)) :=
    (((Seq.mp.liftTree (Tree.generalize 20 (Tree.generalize 21
      (Tree.generalize 22 EntryCanon.canonical)))).inst 66 (by decide)).inst 37
      (by decide)).inst 38 (by decide)
  have t := Seq.intro (r.spec.spec.weak.mp (d.second.weak.mp Seq.top))
  exact (Seq.gen 37 (Seq.gen 38 t (clearSlots (by decide))) (clearSlots (by decide))).intro.proof

private def baseAt (j : Fin 100) := conj layered (conj (mapAt j) (escapes j.val))

private def named :=
  conj (OpenB.read (B.ArithGraph.atMost (90 : Fin 120) 90))
    (conj (OpenB.read (B.EmbeddingFormula.limit (90 : Fin 120)))
      (conj (OpenB.read (B.EmbeddingFormula.rankStage (90 : Fin 120) 91))
        (conj (OpenB.read (B.EmbeddingFormula.elementary (66 : Fin 120) 30 91))
          (escapes 66))))

private def shift : Rule (mapAt 66)
    (OpenB.read (B.EmbeddingFormula.elementary (66 : Fin 120) 30 91)) :=
  Canonical.verified (mapAt 66)
    (OpenB.read (B.EmbeddingFormula.elementary (66 : Fin 120) 30 91))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def nameHeight : Rule (baseAt 66) named := by
  have h : Seq [baseAt 66] (baseAt 66) := Seq.top
  have s : Seq [baseAt 66] (OpenB.read (B.EmbeddingFormula.limit (90 : Fin 120))) :=
    align h.first.second.first.second.second (by decide)
  have t : Seq [baseAt 66] (OpenB.read (B.EmbeddingFormula.rankStage (90 : Fin 120) 91)) :=
    align h.first.second.second.second.first (by decide)
  have a : Seq [baseAt 66] (OpenB.read (B.ArithGraph.atMost (90 : Fin 120) 90)) :=
    Seq.intro (Seq.ax (.refl 90))
  have e := (Seq.mp.liftTree shift).mp h.second.first
  exact (Seq.pair a (Seq.pair s (Seq.pair t (Seq.pair e h.second.second)))).intro.proof

private def existsAt {Γ : List Formula} {i : Nat} {p : Formula} (v : Nat)
    (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) : Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

private def admitGraph : Rule (conj named (extended 63 66)) (eligible 63) := by
  let p := conj named (extended 63 66)
  have h : Seq [p] p := Seq.top
  have v : Seq [p] (eligible 63) := by
    apply existsAt 90 _ (by decide)
    apply existsAt 91 _ (by decide)
    apply existsAt 66 _ (by decide)
    exact Seq.pair h.first h.second.second
  exact v.intro.proof

private def trigger (j : Fin 100) (x : Nat) := conj (baseAt j)
  (conj (conj poolLaw traces) (conj (clean x) (describes D x j.val)))

private def produce : Rule (trigger 66 67) (elt 67) := by
  let p := trigger 66 67
  have h : Seq [p] p := Seq.top
  have b := (Seq.mp.liftTree Extension.recover).mp h.first.first
  have r := (Seq.mp.liftTree rangeRule).mp h.first.second.first
  have e := (Seq.mp.liftTree Extension.extendMap).mp (Seq.pair b r)
  have a := (Seq.mp.liftTree nameHeight).mp h.first
  have u : Seq [p] (iff (mem 63 Height.pool) (conj (mem 63 84) (eligible 63))) :=
    h.second.first.first.inst 63 (by decide)
  have t : Seq [p] (iff (elt 67) (conj (clean 67)
      (ex 111 (conj (mem 111 Height.pool) (describes D 67 111))))) :=
    h.second.first.second.inst 67 (by decide)
  have v : Seq [p] (elt 67) := by
    apply Seq.obtainEx e _ (clearSlots (by decide)) (by decide)
    have w : Seq [extended 63 66,p] (extended 63 66) := Seq.top
    have good := (Seq.mp.liftTree admitGraph).mp (Seq.pair a.weak w)
    have m := u.second.weak.mp (Seq.pair w.first good)
    have d := (Seq.mp.liftTree Extension.transfer).mp
      (Seq.pair w.second.first h.second.second.second.weak)
    apply t.second.weak.mp
    apply Seq.pair h.second.second.first.weak
    exact existsAt 63 (Seq.pair m d) (by decide)
  exact v.intro.proof

/-- G10. Use the identity's trace already bound by the carrier input. -/
def unit : Rule carrierData (elt I) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have f := h.first.first
  have a := f.first.first
  have u := (Seq.mp.liftTree Extension.idle).mp (Seq.pair a f.first.second.first)
  have t : Seq [carrierData] (trigger 92 I) :=
    Seq.pair (Seq.pair a (Seq.pair f.second.first u))
      (Seq.pair (Seq.pair h.first.second h.second.first) h.second.second.second.second.first)
  have d : Seq [carrierData] (imp (trigger 92 I) (elt I)) :=
    ((Seq.mp.liftTree (Tree.generalize 66 (Tree.generalize 67 produce))).inst 92
      (by decide)).inst I (by decide)
  exact (d.mp t).intro.proof

/-- G11. Use the elementary restriction and its supplied escape law. -/
def generator : Rule carrierData (elt g) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have f := h.first.first
  have t : Seq [carrierData] (trigger 53 g) :=
    Seq.pair (Seq.pair f.first.first f.second.second)
      (Seq.pair (Seq.pair h.first.second h.second.first) h.second.second.second.second.second)
  have d : Seq [carrierData] (imp (trigger 53 g) (elt g)) :=
    ((Seq.mp.liftTree (Tree.generalize 66 (Tree.generalize 67 produce))).inst 53
      (by decide)).inst g (by decide)
  exact (d.mp t).intro.proof

end LTF.UG2
