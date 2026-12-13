/- Adapted for the G14 column construction from LTF/UG3/OrdinalTruth.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Connectives
import LTF.UG2.Column.Absolute

/-! Preserve transitivity and hereditary transitivity. A four-slot
    assignment with the same value in all slots suffices at the start.
    Every quantifier is relativized to the corresponding structure. -/
namespace LTF.UG2.Column.Three
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open Endpoint (trans)
open RankHeight (ordinal)
set_option maxRecDepth 8192

private def t31 : Proves (isTrans 3 31) (isTrans 4 31) := by
  have a := atom 33 32 (by unfold Name; decide) (by unfold Name; decide)
  have b := atom 33 31 (by unfold Name; decide) (by unfold Name; decide)
  have c := combine a b (by constructor <;> decide)
  have d := Three.bind 33 (by unfold Name; decide) c (by constructor <;> decide)
  have e := atom 32 31 (by unfold Name; decide) (by unfold Name; decide)
  have f := combine e d (by constructor <;> decide)
  exact Three.bind 32 (by unfold Name; decide) f (by constructor <;> decide)

private def t34 : Proves (isTrans 3 34) (isTrans 4 34) := by
  have a := atom 33 32 (by unfold Name; decide) (by unfold Name; decide)
  have b := atom 33 34 (by unfold Name; decide) (by unfold Name; decide)
  have c := combine a b (by constructor <;> decide)
  have d := Three.bind 33 (by unfold Name; decide) c (by constructor <;> decide)
  have e := atom 32 34 (by unfold Name; decide) (by unfold Name; decide)
  have f := combine e d (by constructor <;> decide)
  exact Three.bind 32 (by unfold Name; decide) f (by constructor <;> decide)

private def inherited : Proves (hereditary 3 31) (hereditary 4 31) := by
  have e := atom 34 31 (by unfold Name; decide) (by unfold Name; decide)
  have f := combine e t34 (by constructor <;> decide)
  exact Three.bind 34 (by unfold Name; decide) f (by constructor <;> decide)

private def rel (v x : Nat) := conj (isTrans v x) (hereditary v x)
private def transportRel : Rule (conj OpenB.elementary pairs) (iff (rel 3 31) (rel 4 41)) := by
  have d : Proves (rel 3 31) (rel 4 31) :=
    andBoth t31 inherited (by constructor <;> constructor <;> decide)
  exact transfer d (by constructor <;> decide)

private theorem freshE {v : Nat} (h : 6 ≤ v) : Fresh v [OpenB.elementary] := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  rw [OpenB.elementary,OpenB.read,← occurs_toB,roundtrip]
  exact (B.EmbeddingFormula.elementary (5 : Fin 6) 3 4).bounded v h

private def repeatFour (p : Formula) := conj p (conj p (conj p p))
private def four {Γ : List Formula} {p : Formula} (t : Seq Γ p) : Seq Γ (repeatFour p) :=
  Seq.pair t (Seq.pair t (Seq.pair t t))

private def diagonal : Rule OpenB.elementary
    (imp (query 5 31 61) (iff (rel 3 31) (rel 4 61))) := by
  have h : Seq [OpenB.elementary] OpenB.elementary := Seq.top
  have d : Seq [pairs,OpenB.elementary] (iff (rel 3 31) (rel 4 41)) :=
    (Seq.mp.liftTree transportRel).mp (Seq.pair h.weak Seq.top)
  have x := Seq.gen 44 d.intro (freshE (by decide))
  have y := Seq.gen 43 (Seq.gen 42 (Seq.gen 41 x (freshE (by decide)))
    (freshE (by decide))) (freshE (by decide))
  have z := Seq.gen 32 (Seq.gen 33 (Seq.gen 34 y (freshE (by decide)))
    (freshE (by decide))) (freshE (by decide))
  have a := ((z.inst 31 (by decide)).inst 31 (by decide)).inst 31 (by decide)
  have u : Seq [OpenB.elementary] (imp (repeatFour (query 5 31 61))
      (iff (rel 3 31) (rel 4 61))) :=
    (((a.inst 61 (by decide)).inst 61 (by decide)).inst 61 (by decide)).inst 61 (by decide)
  exact (u.weak.mp (four (Seq.top (p := query 5 31 61)))).intro.intro.proof

private def within : Rule OpenB.elementary
    (imp (query 5 31 61) (conj (mem 31 3) (mem 61 4))) := by
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  let Γ := [query 5 31 61,OpenB.elementary]
  have h : Seq Γ OpenB.elementary := Seq.top.weak
  have m := ((Seq.mp.liftTree AtomicClause.derive).mp h).first
  have x : Seq Γ (imp (AtomicClause.maps 5 3 4) (imp (query 5 31 61) (mem 31 3))) :=
    ((((Seq.mp.liftTree t).inst 5 (by decide)).inst 3 (by decide)).inst 4 (by decide)).spec.inst
      61 (by decide)
  have y : Seq Γ (imp (query 5 31 61) (mem 61 4)) :=
    (m.second.inst 31 (by decide)).inst 61 (by decide)
  exact (Seq.pair ((x.mp m).mp Seq.top) (y.mp Seq.top)).intro.intro.proof

def sends (f : Nat) := all 31 (all 61 (imp (query f 31 61) (imp (ordinal 31) (ordinal 61))))
def models (v w : Nat) := conj (trans v) (trans w)

def ordinals : Rule OpenB.elementary (imp (models 3 4) (sends 5)) := by
  let Γ := [query 5 31 61,models 3 4,OpenB.elementary]
  have h : Seq Γ OpenB.elementary := Seq.top.weak.weak
  have t : Seq Γ (models 3 4) := Seq.top.weak
  have d := ((Seq.mp.liftTree diagonal).mp h).mp Seq.top
  have e := ((Seq.mp.liftTree within).mp h).mp Seq.top
  have x := (Seq.mp.liftTree absoluteLow).mp (Seq.pair t.first e.first)
  have y := (Seq.mp.liftTree absolute).mp (Seq.pair t.second e.second)
  have k : Seq Γ (imp (ordinal 31) (ordinal 61)) :=
    Seq.intro (y.first.weak.mp (d.first.weak.mp (x.second.weak.mp Seq.top)))
  have b := Seq.gen 61 k.intro (Fresh.cons (freshE (by decide)) (by decide))
  exact (Seq.gen 31 b (Fresh.cons (freshE (by decide)) (by decide))).intro.intro.proof

end LTF.UG2.Column.Three
