import LTF.UG3.Relation
import LTF.UG3.Piece

/-! The two graphs attached to a column are constructed before the
column variable is hidden. The generator uses the very same construction. -/
namespace LTF.UG3.Columns
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Descent (edge R)
open Height (D segments)
open Stage (elt mul g carrier)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def resultAt (x y : Nat) := conj (elt 43) (conj (mul x y 43)
  (all 44 (imp (mul x y 44) (eq 43 44))))
private def col := conj (elt 110) (mul 110 115 111)

/-- The tests in the column range over unrestricted outputs. The uniqueness
clause of totality compares even such an output to the typed witness. -/
private def colBound : Rule (conj Stage.total (elt 115))
    (Relation.boundLaw col carrier carrier) := by
  let p := conj Stage.total (elt 115)
  let Γ := [col,p]
  have h : Seq Γ p := Seq.top.weak
  have k : Seq Γ col := Seq.top
  have z : Seq Γ (imp (conj (elt 110) (elt 115)) (ex 43 (resultAt 110 115))) :=
    (h.first.inst 110 (by decide)).inst 115 (by decide)
  have a : Seq Γ (elt 111) := by
    apply Seq.obtainEx (z.mp (Seq.pair k.first h.second)) _ (fresh (by decide)) (by decide)
    have r : Seq (resultAt 110 115::Γ) (resultAt 110 115) := Seq.top
    have f : Seq (resultAt 110 115::Γ) (imp (mul 110 115 111) (eq 43 111)) :=
      r.second.second.inst 111 (by decide)
    exact eqMove (f.mp k.second.weak) r.first (by decide)
  have d := Seq.gen 111 (Seq.pair k.first a).intro (fresh (by decide))
  exact (Seq.gen 110 d (fresh (by decide))).intro.proof

private def projectColumn : Rule (Relation.reading col R) (Stage.column 115) := by
  let Γ := [elt 42,Relation.reading col R]
  have h : Seq Γ (Relation.reading col R) := Seq.top.weak
  have k : Seq Γ (iff (edge R 42 43) (conj (elt 42) (mul 42 115 43))) :=
    (h.inst 42 (by decide)).inst 43 (by decide)
  have a : Seq Γ (elt 42) := Seq.top
  have d := Seq.pair (Seq.intro (k.first.weak.mp Seq.top).second)
    (Seq.intro (k.second.weak.mp (Seq.pair a.weak Seq.top)))
  exact (Seq.gen 42 (Seq.gen 43 d (fresh (by decide))).intro (fresh (by decide))).intro.proof

def column : Rule (conj Stage.total (elt 115)) (ex R (Stage.column 115)) :=
  cut colBound (cut (Relation.build col carrier carrier R (by constructor <;> rfl))
    (Stage.liftEx R projectColumn))

private def cutPoint (x s : Nat) := conj (pieceAt 115 126 s) (mem x 126)
private def segmentTest (x s : Nat) := ex 126 (cutPoint x s)
private def marks := conj (Endpoint.trans D)
  (conj (all 128 (all 121 (imp (layer 128 121) (conj (mem 121 D) (Endpoint.trans 121)))))
    (all 115 (all 121 (all 122 (imp (pieceAt 115 121 122) (mem 122 D))))))

private def domainTrans : Rule layered (Endpoint.trans D) := by
  have s : Seq [] (all 1 (all 3
      (imp (conj OpenB.low OpenB.domainStage) (Endpoint.trans 3)))) :=
    ⟨.generalize 1 (.generalize 3 OpenB.transitiveDomain)⟩
  have d : Seq [] (imp Square.rankData (Endpoint.trans D)) :=
    (s.inst 27 (by decide)).inst D (by decide)
  exact cut Square.fromLayered d.proof

private def marked : Rule layered marks :=
  both domainTrans (both Square.layerFacts Square.pieceMem)

/-- Both coordinates are in the original rank. The second is the very
same clean piece used in the existential test. -/
private def atPoint : Rule marks (imp (cutPoint 110 111) (Relation.box D D)) := by
  let Γ := [cutPoint 110 111,marks]
  have h : Seq Γ marks := Seq.top.weak
  have z : Seq Γ (cutPoint 110 111) := Seq.top
  have l : Seq Γ (imp (layer 128 126) (conj (mem 126 D) (Endpoint.trans 126))) :=
    h.second.first.spec.inst 126 (by decide)
  have v : Seq Γ (mem 126 D) := by
    apply Seq.obtainEx z.first _ (fresh (by decide)) (by decide)
    exact (l.weak.mp Seq.top.first).first
  have j : Seq Γ (imp (mem 126 D) (all 41 (imp (mem 41 126) (mem 41 D)))) :=
    h.first.inst 126 (by decide)
  have x : Seq Γ (imp (mem 110 126) (mem 110 D)) := (j.mp v).inst 110 (by decide)
  have y : Seq Γ (imp (pieceAt 115 126 111) (mem 111 D)) :=
    (h.second.second.spec.inst 126 (by decide)).inst 111 (by decide)
  exact (Seq.pair (x.mp z.second) (y.mp z.first)).intro.intro.proof

private def bounds : Rule marks (Relation.boundLaw (segmentTest 110 111) D D) := by
  let Γ := [segmentTest 110 111,marks]
  have z : Seq Γ (segmentTest 110 111) := Seq.top
  have h : Seq Γ (imp (cutPoint 110 111) (Relation.box D D)) :=
    (Seq.mp.liftTree atPoint).mp Seq.top.weak
  have d := Seq.obtainEx z (h.weak.mp Seq.top) (fresh (by decide)) (by decide)
  exact (Seq.gen 110 (Seq.gen 111 d.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private theorem safeCut : Relation.Safe (segmentTest 110 111) D D segments := by
  constructor <;> rfl

private def readCoords : Rule (Relation.reading (segmentTest 110 111) segments)
    (coords 115) := by
  let p := Relation.reading (segmentTest 110 111) segments
  have h : Seq [p] p := Seq.top
  have x : Seq [p] (iff (edge segments 124 125) (segmentTest 124 125)) :=
    (h.inst 124 (by decide)).inst 125 (by decide)
  exact (Seq.gen 124 (Seq.gen 125 x (fresh (by decide))) (fresh (by decide))).intro.proof

def graph : Rule marks (ex segments (coords 115)) :=
  cut bounds (cut (Relation.build (segmentTest 110 111) D D segments safeCut)
    (Stage.liftEx segments readCoords))

private def data (y : Nat) := conj (Stage.column y) (coords y)
private def two (y : Nat) := ex R (ex segments (data y))
private def support := conj Stage.total marks

/-- No column is distinguished in this rule. It is also used with the
free generator name before any orbit graph has been constructed. -/
private def each : Rule support (all 115 (imp (elt 115) (two 115))) := by
  let Γ := [elt 115,support]
  have h : Seq Γ support := Seq.top.weak
  have x := (Seq.mp.liftTree column).mp (Seq.pair h.first (Seq.top : Seq Γ (elt 115)))
  have y := (Seq.mp.liftTree graph).mp h.second
  have d : Seq Γ (two 115) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness R (Seq.witness segments (Seq.pair Seq.top.weak Seq.top))
  exact (Seq.gen 115 d.intro (fresh (by decide))).intro.proof

private def obtainBoth (total : Rule ready Stage.total) :
    Rule ready (all 115 (imp (elt 115) (two 115))) := by
  have h : Seq [ready] ready := Seq.top
  have l : Seq [ready] layered := h.first.first.first.first.first.first
  exact ((Seq.mp.liftTree each).mp (Seq.pair ((Seq.mp.liftTree total).mp h)
    ((Seq.mp.liftTree marked).mp l))).intro.proof

private def witnessBody (y : Nat) := conj (elt y) (data y)

private def witness41 : Rule (witnessBody 41) (ex 115 (witnessBody 115)) := by
  let n := all 115 (neg (witnessBody 115))
  have u : Seq [n,witnessBody 41] n := Seq.top
  have z : Seq [n,witnessBody 41] (neg (witnessBody 41)) := u.inst 41 (by decide)
  exact (Seq.deny Seq.top.weak z).intro.proof

private def witnessG : Rule (witnessBody g) (ex 115 (witnessBody 115)) := by
  let n := all 115 (neg (witnessBody 115))
  have u : Seq [n,witnessBody g] n := Seq.top
  have z : Seq [n,witnessBody g] (neg (witnessBody g)) := u.inst g (by decide)
  exact (Seq.deny Seq.top.weak z).intro.proof

/-- G19. Keep the two existential witnesses under the carrier guard. -/
def family (total : Rule ready Stage.total) : Rule ready (Stage.allColumns ticket) := by
  let Γ := [elt 41,ready]
  have h : Seq Γ ready := Seq.top.weak
  have u := (Seq.mp.liftTree (obtainBoth total)).mp h
  have v : Seq Γ (imp (elt 41) (two 41)) := u.inst 41 (by decide)
  have d : Seq Γ (ex R (ex segments (conj (Stage.column 41) ticket))) := by
    apply Seq.obtainEx (v.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := data 41::ex segments (data 41)::Γ
    have a : Seq Δ (data 41) := Seq.top
    have k : Seq Δ (witnessBody 41) := Seq.pair Seq.top.weak.weak a
    have z : Seq Δ ticket := Seq.pair h.weak.weak ((Seq.mp.liftTree witness41).mp k)
    exact Seq.witness R (Seq.witness segments (Seq.pair a.first z))
  exact (Seq.gen 41 d.intro (fresh (by decide))).intro.proof

/-- G20. Select the generator's own coordinates before discarding its name. -/
def chooseG (total : Rule ready Stage.total) (gen : Rule carrierData (elt g)) :
    Rule ready (ex R (ex segments selected)) := by
  have h : Seq [ready] ready := Seq.top
  have u := (Seq.mp.liftTree (obtainBoth total)).mp h
  have v : Seq [ready] (imp (elt g) (two g)) := u.inst g (by decide)
  have e := (Seq.mp.liftTree gen).mp h.first.first
  have d : Seq [ready] (ex R (ex segments selected)) := by
    apply Seq.obtainEx (v.mp e) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := [data g,ex segments (data g),ready]
    have a : Seq Δ (data g) := Seq.top
    have z : Seq Δ ticket := Seq.pair h.weak.weak
      ((Seq.mp.liftTree witnessG).mp (Seq.pair e.weak.weak a))
    exact Seq.witness R (Seq.witness segments (Seq.pair z a))
  exact d.intro.proof

end LTF.UG3.Columns
