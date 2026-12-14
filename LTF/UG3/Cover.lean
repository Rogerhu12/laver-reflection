import LTF.C.BeforeClosure
import LTF.UG3.Layer

/-! To cover two arbitrary query coordinates, apply the positive test
for I · I = I at ({x,y},x). Transitivity of the resulting stage then
covers y as well. This does not require a positive cell of the chosen
column. -/
namespace LTF.UG3.Square
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (tests D inSquare cell)
open Descent (edge I)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def spans (x y z v : Nat) := conj (mem z v) (conj (mem x z) (mem y z))
private def two : Rule RankCover.input (all 32 (all 33
    (imp RankPair.both (ex 38 (spans 32 33 38 31))))) := by
  let Γ := [RankPair.both,RankCover.input]
  have h : Seq Γ RankCover.input := Seq.top.weak
  have t := (Seq.mp.liftTree RankPair.derive).mp h.first
  have x : Seq Γ (ex 38 (spans 32 33 38 31)) := by
    apply Seq.obtainEx (t.spec.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    let b := conj RankPair.doubleton (mem 38 31)
    have w : Seq (b::Γ) b := Seq.top
    have l : Seq (b::Γ) (iff (mem 32 38) (imp (neg (eq 32 32)) (eq 32 33))) :=
      w.first.inst 32 (by decide)
    have r : Seq (b::Γ) (iff (mem 33 38) (imp (neg (eq 33 32)) (eq 33 33))) :=
      w.first.inst 33 (by decide)
    have a := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 32)) Seq.top))
    have c := r.second.mp (Seq.intro (Seq.ax (.refl 33)))
    exact Seq.witness 38 (Seq.pair w.second (Seq.pair a c))
  exact (Seq.gen 32 (Seq.gen 33 x.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def container := spans 15 16 119 D
private def enclose : Rule layered (tests D (ex 119 container)) := by
  have u : Seq [layered] (ex RankRule.H readyRank) := ⟨ranksAt⟩
  have r : Seq [readyRank,layered] (imp readyRank
      (all 32 (all 33 (imp (conj (mem 32 D) (mem 33 D)) (ex 38 (spans 32 33 38 D)))))) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 two))).inst 27
      (by decide)).inst D (by decide)
  have v : Seq [readyRank,layered] (tests D (ex 119 container)) :=
    Alpha.convert (r.mp Seq.top) (by decide)
  exact (Seq.obtainEx u v (fresh (by decide)) (by decide)).intro.proof

private def positive : Rule carrierData (imp (inSquare D) (imp container (edge I 119 15))) := by
  let Γ := [container,inSquare D,carrierData]
  have d : Seq Γ carrierData := Seq.top.weak.weak
  have w : Seq Γ container := Seq.top
  have q : Seq Γ identity := d.first.first.first.second.first
  have g : Seq Γ generators := d.second.second.second.second
  have b : Seq Γ (imp (mem 119 D) (edge 92 119 119)) := q.second.inst 119 (by decide)
  have v : Seq Γ (ex 18 (conj (edge 92 119 18) (mem 15 18))) := by
    let n := all 18 (neg (conj (edge 92 119 18) (mem 15 18)))
    have h : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair (b.mp w.first) w.second.first).weak (h.inst 119 (by decide))
  have f : Seq Γ (imp (conj (mem 119 D) (mem 15 D))
      (iff (edge I 119 15) (ex 18 (conj (edge 92 119 18) (mem 15 18))))) :=
    (g.first.second.inst 119 (by decide)).inst 15 (by decide)
  exact ((f.mp (Seq.pair w.first (Seq.top.weak : Seq Γ (inSquare D)).first)).second.mp v).intro.intro.intro.proof

private def unitAction (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ready (acts I I I) := by
  have h : Seq [ready] ready := Seq.top
  have a := (Seq.mp.liftTree unit).mp h.first.first
  have u := (Seq.mp.liftTree units).mp h
  have b : Seq [ready] (imp (Stage.elt I) (conj (Stage.mul I I I) (Stage.mul I I I))) :=
    u.inst I (by decide)
  have r : Seq [ready] (imp (conj (Stage.elt I) (Stage.elt I))
      (all 112 (iff (Stage.mul I I 112) (acts I I 112)))) :=
    (h.first.second.inst I (by decide)).inst I (by decide)
  have s : Seq [ready] (iff (Stage.mul I I I) (acts I I I)) :=
    (r.mp (Seq.pair a a)).inst I (by decide)
  exact (s.first.mp (b.mp a).first).intro.proof

def commonLayer := conj (ex 128 (layer 128 121)) (inSquare 121)

/-- The hierarchy itself supplies a common sublevel.  This version
does not require a multiplication law or closure of the carrier. -/
def beforeProducts : Rule carrierData (tests D (ex 121 commonLayer)) := by
  let r := IdentityDiagonal.rankData
  have h : Seq [r] (imp (inSquare D) RankSquare.square) := ⟨RankSquare.common⟩
  have t : Seq [r] (imp (inSquare D) (ex 121 commonLayer)) :=
    (Seq.mp.liftTree (Alpha.sound 4 (imp (inSquare D) RankSquare.square)
      (imp (inSquare D) (ex 121 commonLayer)) (by decide +kernel))).mp h
  have u := Seq.gen 16 t (fresh (by decide +kernel))
  have w := Seq.gen 15 u (fresh (by decide +kernel))
  exact LTF.U1.cut C2.Geometry.rank w.intro.proof

private def hit := conj (pieceAt I 121 122) (conj (conj (mem 119 121) (mem 15 121))
  (conj (Lift.ordered 123 119 15) (edge I 122 123)))

private def readLayer : Rule layered (imp container (imp hit (ex 121 commonLayer))) := by
  let Γ := [hit,container,layered]
  have c : Seq Γ container := Seq.top.weak
  have a : Seq Γ hit := Seq.top
  have r : Seq Γ layered := Seq.top.weak.weak
  have t := (Seq.mp.liftTree layerFacts).mp r
  have d : Seq Γ (ex 121 commonLayer) := by
    apply Seq.obtainEx a.first _ (fresh (by decide)) (by decide)
    let m := conj (layer 128 121) (piece I 121 122)
    have h : Seq (m::Γ) m := Seq.top
    have u := (t.spec.spec.weak.mp h.first).second
    have l : Seq (m::Γ) (imp (mem 119 121) (all 41 (imp (mem 41 119) (mem 41 121)))) :=
      u.inst 119 (by decide)
    have k : Seq (m::Γ) (imp (mem 16 119) (mem 16 121)) :=
      (l.mp a.second.first.first.weak).inst 16 (by decide)
    exact Seq.witness 121 (Seq.pair (Seq.witness 128 h.first)
      (Seq.pair a.second.first.second.weak (k.mp c.second.second.weak)))
  exact d.intro.intro.intro.proof

def jointly (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ready (tests D (ex 121 commonLayer)) := by
  let Γ := [container,inSquare D,ready]
  have d : Seq Γ ready := Seq.top.weak.weak
  have l : Seq Γ layered := d.first.first.first.first.first.first
  have k := (Seq.mp.liftTree (unitAction unit units)).mp d
  have w : Seq Γ container := Seq.top
  have v := (((Seq.mp.liftTree positive).mp d.first.first).mp Seq.top.weak).mp w
  have e : Seq Γ (imp (conj (mem 119 D) (mem 15 D))
      (iff (edge I 119 15) (ex 121 (ex 122 (ex 123 hit))))) :=
    (k.second.inst 119 (by decide)).inst 15 (by decide)
  have y := (e.mp (Seq.pair w.first (Seq.top.weak : Seq Γ (inSquare D)).first)).first.mp v
  have z : Seq (hit::Γ) (ex 121 commonLayer) :=
    (((Seq.mp.liftTree readLayer).mp l.weak).mp w.weak).mp Seq.top
  have a : Seq Γ (ex 121 commonLayer) := (Height.unpack [121,122,123] z (by decide)).intro.mp y
  have h : Seq [inSquare D,ready] layered :=
    (Seq.top.weak : Seq [inSquare D,ready] ready).first.first.first.first.first.first
  have b : Seq [inSquare D,ready] (ex 119 container) :=
    ((Seq.mp.liftTree enclose).mp h).spec.spec.mp Seq.top
  have j := Seq.obtainEx b a (fresh (by decide)) (by decide)
  exact (Seq.gen 15 (Seq.gen 16 j.intro (fresh (by decide))) (fresh (by decide))).intro.proof

end LTF.UG3.Square
