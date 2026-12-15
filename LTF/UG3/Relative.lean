import LTF.UG3.Agreement

/-! Relativize precisely the quantified tests used for G26.
The power-set test on the target side also uses closure under subsets. -/
namespace LTF.UG3.Relative
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open Rectangle (condition restrictedTo)
open RankRule (sub)
open RankImage (power)
open Big (supported support)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def included (r x y : Nat) := all 72 (imp (mem 72 r) (imp (mem 72 x) (mem 72 y)))
def bounded (r x y : Nat) := all 71 (imp (mem 71 r) (imp (mem 71 x) (included r 71 y)))
def restricted (r s t v : Nat) := conj (bounded r v v) (conj
  (all 70 (imp (mem 70 r) (imp (mem 70 t) (bounded r 70 v))))
  (all 70 (imp (mem 70 r) (imp (mem 70 s) (imp (bounded r 70 v) (mem 70 t))))))
def subsets (r a b : Nat) := all 70 (imp (mem 70 r) (imp (included r 70 a) (mem 70 b)))
def closedUnder (r : Nat) := all 64 (all 65 (imp (mem 64 r) (imp (sub 65 64) (mem 65 r))))
def points (r s t v : Nat) := conj (mem s r) (conj (mem t r) (mem v r))
def subTest : Tree (all 80 (all 81 (all 82 (imp (Endpoint.trans 80)
    (imp (mem 81 80) (iff (sub 81 82) (included 80 81 82))))))) := by
  let Γ := [mem 81 80,Endpoint.trans 80]
  have h : Seq Γ (Endpoint.trans 80) := Seq.top.weak
  have a : Seq Γ (imp (sub 81 82) (included 80 81 82)) := by
    have s : Seq (sub 81 82::Γ) (sub 81 82) := Seq.top
    have d : Seq (sub 81 82::Γ) (imp (mem 72 81) (mem 72 82)) := s.inst 72 (by decide)
    exact (Seq.gen 72 d.weak.intro (fresh (by decide))).intro
  have b : Seq Γ (imp (included 80 81 82) (sub 81 82)) := by
    have s : Seq (included 80 81 82::Γ) (included 80 81 82) := Seq.top
    have x : Seq Γ (all 81 (imp (mem 81 80) (all 72 (imp (mem 72 81) (mem 72 80))))) :=
      Alpha.convert h (by decide)
    have v := (x.spec.mp (Seq.top (p := mem 81 80))).spec
    have y : Seq (mem 72 81::included 80 81 82::Γ) (mem 72 82) :=
      (s.spec.weak.mp (v.weak.weak.mp Seq.top)).mp Seq.top
    have z : Seq (included 80 81 82::Γ) (sub 81 82) :=
      Alpha.convert (Seq.gen 72 y.intro (fresh (by decide))) (by decide)
    exact z.intro
  exact .generalize 80 (.generalize 81 (.generalize 82 (Seq.pair a b).intro.intro.proof))

private def doubleTest : Tree (all 80 (all 81 (all 82 (imp (Endpoint.trans 80)
    (imp (mem 81 80) (iff (supported 81 82) (bounded 80 81 82))))))) := by
  let Γ := [mem 81 80,Endpoint.trans 80]
  have h : Seq Γ (Endpoint.trans 80) := Seq.top.weak
  have t : Seq Γ (all 81 (imp (mem 81 80) (all 71 (imp (mem 71 81) (mem 71 80))))) :=
    Alpha.convert h (by decide)
  have d := (t.spec.mp (Seq.top (p := mem 81 80))).spec
  have i : Seq Γ (imp (Endpoint.trans 80) (imp (mem 71 80)
      (iff (sub 71 82) (included 80 71 82)))) :=
    (((Seq.mp.liftTree subTest).spec).inst 71 (by decide)).spec
  have a : Seq Γ (imp (supported 81 82) (bounded 80 81 82)) := by
    let Δ := mem 71 81::mem 71 80::supported 81 82::Γ
    have k : Seq Δ (supported 81 82) := Seq.top.weak.weak
    have z : Seq Δ (sub 71 82) := Alpha.convert (k.spec.mp Seq.top) (by decide)
    have u := ((i.mp h).weak.weak.weak.mp Seq.top.weak).first.mp z
    exact (Seq.gen 71 u.intro.intro (fresh (by decide))).intro
  have b : Seq Γ (imp (bounded 80 81 82) (supported 81 82)) := by
    let Δ := mem 71 81::bounded 80 81 82::Γ
    have k : Seq Δ (bounded 80 81 82) := Seq.top.weak
    have w : Seq Δ (mem 71 80) := d.weak.weak.mp Seq.top
    have z := ((i.mp h).weak.weak.mp w).second.mp ((k.spec.mp w).mp Seq.top)
    have u : Seq Δ (all 72 (imp (mem 72 71) (mem 72 82))) := Alpha.convert z (by decide)
    exact (Seq.gen 71 u.intro (fresh (by decide))).intro
  exact .generalize 80 (.generalize 81 (.generalize 82 (Seq.pair a b).intro.intro.proof))

private def setup := conj (Endpoint.trans 80) (points 80 81 82 83)
private def fromMember (h : Seq [setup] setup) :
    Seq [setup] (imp (mem 70 80) (iff (supported 70 83) (bounded 80 70 83))) := by
  have a : Seq [setup] (imp (Endpoint.trans 80) (imp (mem 70 80)
      (iff (supported 70 83) (bounded 80 70 83)))) :=
    (((Seq.mp.liftTree doubleTest).spec.inst 70 (by decide)).inst 83 (by decide))
  exact a.mp h.first

private def onCut : Seq [setup] (iff (Endpoint.trans 83) (bounded 80 83 83)) := by
  have h : Seq [setup] setup := Seq.top
  have a : Seq [setup] (imp (Endpoint.trans 80) (imp (mem 83 80)
      (iff (supported 83 83) (bounded 80 83 83)))) :=
    (((Seq.mp.liftTree doubleTest).spec.inst 83 (by decide)).inst 83 (by decide))
  exact Alpha.convert ((a.mp h.first).mp h.second.second.second) (by decide)

private def onSupport : Seq [setup] (iff (support 82 83)
    (all 70 (imp (mem 70 80) (imp (mem 70 82) (bounded 80 70 83))))) := by
  let p := all 70 (imp (mem 70 80) (imp (mem 70 82) (bounded 80 70 83)))
  have h : Seq [setup] setup := Seq.top
  have w := fromMember h
  have a : Seq [mem 70 82,mem 70 80,support 82 83,setup] (bounded 80 70 83) := by
    have t : Seq [mem 70 82,mem 70 80,support 82 83,setup] (support 82 83) := Seq.top.weak.weak
    exact (w.weak.weak.weak.mp Seq.top.weak).first.mp (t.spec.mp Seq.top)
  have v : Seq [setup] (all 82 (imp (mem 82 80) (all 70 (imp (mem 70 82) (mem 70 80))))) :=
    Alpha.convert h.first (by decide)
  have b : Seq [mem 70 82,p,setup] (supported 70 83) := by
    have t : Seq [mem 70 82,p,setup] p := Seq.top.weak
    have e : Seq [mem 70 82,p,setup] (mem 70 80) :=
      (v.spec.mp h.second.second.first).spec.weak.weak.mp Seq.top
    exact (w.weak.weak.mp e).second.mp ((t.spec.mp e).mp Seq.top)
  exact Seq.pair (Seq.gen 70 a.intro.intro (fresh (by decide))).intro
    (Seq.gen 70 b.intro (fresh (by decide))).intro

private def conditionHere := all 70 (imp (mem 70 80) (imp (mem 70 81)
  (imp (bounded 80 70 83) (mem 70 82))))
private def onCondition : Seq [setup] (iff (condition 81 82 83) conditionHere) := by
  have h : Seq [setup] setup := Seq.top
  have w := fromMember h
  have a : Seq [condition 81 82 83,setup] conditionHere := by
    let Γ := [bounded 80 70 83,mem 70 81,mem 70 80,condition 81 82 83,setup]
    have p : Seq Γ (condition 81 82 83) := Seq.top.weak.weak.weak
    have u : Seq Γ (supported 70 83) :=
      (w.weak.weak.weak.weak.mp Seq.top.weak.weak).second.mp Seq.top
    have t := (p.spec.mp Seq.top.weak).mp u
    exact Seq.gen 70 t.intro.intro.intro (fresh (by decide))
  have v : Seq [setup] (all 81 (imp (mem 81 80) (all 70 (imp (mem 70 81) (mem 70 80))))) :=
    Alpha.convert h.first (by decide)
  have b : Seq [conditionHere,setup] (condition 81 82 83) := by
    let Γ := [supported 70 83,mem 70 81,conditionHere,setup]
    have t : Seq Γ conditionHere := Seq.top.weak.weak
    have e : Seq Γ (mem 70 80) := (v.spec.mp h.second.first).spec.weak.weak.weak.mp Seq.top.weak
    have d := (w.weak.weak.weak.mp e).first.mp (Seq.top (p := supported 70 83))
    have r := ((t.spec.mp e).mp Seq.top.weak).mp d
    exact Seq.gen 70 r.intro.intro (fresh (by decide))
  exact Seq.pair a.intro b.intro

def restrictTest : Tree (all 80 (all 81 (all 82 (all 83
    (imp setup (iff (restrictedTo 81 82 83) (restricted 80 81 82 83))))))) := by
  have a : Seq [restrictedTo 81 82 83,setup] (restricted 80 81 82 83) := by
    have h : Seq [restrictedTo 81 82 83,setup] (restrictedTo 81 82 83) := Seq.top
    exact Seq.pair (onCut.first.weak.mp h.first) (Seq.pair
      (onSupport.first.weak.mp h.second.first) (onCondition.first.weak.mp h.second.second))
  have b : Seq [restricted 80 81 82 83,setup] (restrictedTo 81 82 83) := by
    have h : Seq [restricted 80 81 82 83,setup] (restricted 80 81 82 83) := Seq.top
    exact Seq.pair (onCut.second.weak.mp h.first) (Seq.pair
      (onSupport.second.weak.mp h.second.first) (onCondition.second.weak.mp h.second.second))
  exact .generalize 80 (.generalize 81 (.generalize 82 (.generalize 83
    (Seq.pair a.intro b.intro).intro.proof)))

def powerTest : Tree (all 80 (all 81 (all 82 (imp (Endpoint.trans 80)
    (imp (conj (closedUnder 80) (mem 81 80))
      (iff (power 81 82) (subsets 80 81 82))))))) := by
  let p := conj (closedUnder 80) (mem 81 80)
  let Γ := [p,Endpoint.trans 80]
  have h : Seq Γ (Endpoint.trans 80) := Seq.top.weak
  have m : Seq Γ p := Seq.top
  have i : Seq Γ (imp (Endpoint.trans 80) (imp (mem 70 80)
      (iff (sub 70 81) (included 80 70 81)))) :=
    (((Seq.mp.liftTree subTest).spec).inst 70 (by decide)).inst 81 (by decide)
  have j := i.mp h
  have a : Seq (power 81 82::Γ) (subsets 80 81 82) := by
    let Δ := included 80 70 81::mem 70 80::power 81 82::Γ
    have t : Seq Δ (power 81 82) := Seq.top.weak.weak
    have v : Seq Δ (imp (sub 70 81) (mem 70 82)) := t.inst 70 (by decide)
    have u := v.mp ((j.weak.weak.weak.mp Seq.top.weak).second.mp Seq.top)
    exact Seq.gen 70 u.intro.intro (fresh (by decide))
  have b : Seq (subsets 80 81 82::Γ) (power 81 82) := by
    let Δ := sub 70 81::subsets 80 81 82::Γ
    have t : Seq Δ (subsets 80 81 82) := Seq.top.weak
    have v : Seq Δ (imp (mem 81 80) (imp (sub 70 81) (mem 70 80))) :=
      (m.first.weak.weak.inst 81 (by decide)).inst 70 (by decide)
    have e := (v.mp m.second.weak.weak).mp Seq.top
    have u := (t.spec.mp e).mp ((j.weak.weak.mp e).first.mp Seq.top)
    exact Alpha.convert (Seq.gen 70 u.intro (fresh (by decide))) (by decide)
  exact .generalize 80 (.generalize 81 (.generalize 82 (Seq.pair a.intro b.intro).intro.intro.proof))

end LTF.UG3.Relative
