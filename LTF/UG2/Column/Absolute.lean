/- Adapted for the G14 column construction from LTF/UG3/Absolute.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.RankHeight

/-! Absoluteness of the two bounded transitivity tests in a transitive
    domain. Slot 41 is bound inside Endpoint.trans. The target object
    therefore uses slot 61 before that test is introduced. -/
namespace LTF.UG2.Column.Three
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
set_option maxRecDepth 4096

def isTrans (v x : Nat) := all 32 (imp (mem 32 v) (imp (mem 32 x)
  (all 33 (imp (mem 33 v) (imp (mem 33 32) (mem 33 x))))))
def hereditary (v x : Nat) := all 34 (imp (mem 34 v) (imp (mem 34 x) (isTrans v 34)))
def ordinalIn (v x : Nat) := conj (isTrans v x) (hereditary v x)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs i) = true) : Fresh i Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

private def container := conj (Endpoint.trans 4) (mem 61 4)
private def absoluteTest := all 32 (imp (mem 32 61) (all 33 (imp (mem 33 32) (mem 33 61))))

private def strengthen : Rule container (imp (isTrans 4 61) (Endpoint.trans 61)) := by
  let Γ := [mem 33 32,mem 32 61,isTrans 4 61,container]
  have h : Seq Γ container := Seq.top.weak.weak.weak
  have t : Seq Γ (isTrans 4 61) := Seq.top.weak.weak
  have x : Seq Γ (mem 32 61) := Seq.top.weak
  have y : Seq Γ (mem 33 32) := Seq.top
  have f : Seq Γ (imp (mem 61 4) (all 41 (imp (mem 41 61) (mem 41 4)))) :=
    h.first.inst 61 (by decide)
  have a : Seq Γ (imp (mem 32 61) (mem 32 4)) := (f.mp h.second).inst 32 (by decide)
  have g : Seq Γ (imp (mem 32 4) (all 41 (imp (mem 41 32) (mem 41 4)))) :=
    h.first.inst 32 (by decide)
  have b : Seq Γ (imp (mem 33 32) (mem 33 4)) := (g.mp (a.mp x)).inst 33 (by decide)
  have z := ((((t.spec.mp (a.mp x)).mp x).spec).mp (b.mp y)).mp y
  have k : Seq [isTrans 4 61,container] absoluteTest :=
    Seq.gen 32 (Seq.intro (Seq.gen 33 z.intro (fresh (by decide)))) (fresh (by decide))
  have u : Seq [isTrans 4 61,container] (Endpoint.trans 61) := Alpha.convert k (by decide)
  exact u.intro.intro.proof

private def weaken : Rule (Endpoint.trans 61) (isTrans 4 61) := by
  let Γ := [mem 33 32,mem 33 4,mem 32 61,mem 32 4,Endpoint.trans 61]
  have t : Seq Γ (Endpoint.trans 61) := Seq.top.weak.weak.weak.weak
  have h : Seq Γ absoluteTest := Alpha.convert t (by decide)
  have a := (h.spec.mp Seq.top.weak.weak).spec.mp Seq.top
  have f := Seq.gen 33 a.intro.intro (fresh (by decide))
  exact (Seq.gen 32 f.intro.intro (fresh (by decide))).intro.proof

private def down := all 34 (imp (mem 34 61) (Endpoint.trans 34))
private def recover : Rule container (imp (hereditary 4 61) down) := by
  let Γ := [mem 34 61,hereditary 4 61,container]
  have h : Seq Γ container := Seq.top.weak.weak
  have y : Seq Γ (hereditary 4 61) := Seq.top.weak
  have t : Seq Γ (imp (mem 61 4) (all 41 (imp (mem 41 61) (mem 41 4)))) :=
    h.first.inst 61 (by decide)
  have a : Seq Γ (imp (mem 34 61) (mem 34 4)) := (t.mp h.second).inst 34 (by decide)
  have u : Seq Γ (imp (conj (Endpoint.trans 4) (mem 34 4))
      (imp (isTrans 4 34) (Endpoint.trans 34))) :=
    (Seq.mp.liftTree (.generalize 61 strengthen)).inst 34 (by decide)
  have b := a.mp Seq.top
  have z := (u.mp (Seq.pair h.first b)).mp ((y.spec.mp b).mp Seq.top)
  exact (Seq.gen 34 z.intro (fresh (by decide))).intro.intro.proof

private def restrict : Rule down (hereditary 4 61) := by
  let Γ := [mem 34 61,mem 34 4,down]
  have h : Seq Γ down := Seq.top.weak.weak
  have t : Seq Γ (imp (Endpoint.trans 34) (isTrans 4 34)) :=
    (Seq.mp.liftTree (.generalize 61 weaken)).inst 34 (by decide)
  exact (Seq.gen 34 (t.mp (h.spec.mp Seq.top)).intro.intro (fresh (by decide))).intro.proof

def absolute : Rule (conj (Endpoint.trans 4) (mem 61 4))
    (iff (ordinalIn 4 61) (RankHeight.ordinal 61)) := by
  have h : Seq [container] container := Seq.top
  have r : Seq [ordinalIn 4 61,container] (ordinalIn 4 61) := Seq.top
  have p := ((Seq.mp.liftTree strengthen).mp h.weak).mp r.first
  have q := ((Seq.mp.liftTree recover).mp h.weak).mp r.second
  have u : Seq [ordinalIn 4 61,container] (RankHeight.ordinal 61) :=
    Alpha.convert (Seq.pair p q) (by decide)
  have d : Seq [RankHeight.ordinal 61,container] (RankHeight.ordinal 61) := Seq.top
  have e : Seq [RankHeight.ordinal 61,container] down := Alpha.convert d.second (by decide)
  have v := Seq.pair ((Seq.mp.liftTree weaken).mp d.first) ((Seq.mp.liftTree restrict).mp e)
  exact (Seq.pair u.intro v.intro).intro.proof

def absoluteLow : Rule (conj (Endpoint.trans 3) (mem 31 3))
    (iff (ordinalIn 3 31) (RankHeight.ordinal 31)) := by
  have d : Seq [] (imp (conj (Endpoint.trans 3) (mem 31 3))
      (iff (ordinalIn 3 31) (RankHeight.ordinal 31))) :=
    ((Seq.mp.liftTree (.generalize 4 (.generalize 61 absolute))).inst 3
      (by decide)).inst 31 (by decide)
  exact d.proof

end LTF.UG2.Column.Three
