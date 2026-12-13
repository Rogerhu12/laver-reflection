/- Adapted for the G14 column construction from LTF/UG3/RankHeight.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.InitialSegment

/-! Reading ordinal bounds back from membership in a rank. At each stage
    all elements of the ordinal lie in one smaller rank. The induction
    hypothesis bounds those elements, so the initial segment lemma applies. -/
namespace LTF.UG2.Column.RankHeight
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open RankRule (H sub)
open EntryCanon (query)
set_option maxRecDepth 4096

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def ordinal (x : Nat) := conj (Endpoint.trans x)
  (all 64 (imp (mem 64 x) (Endpoint.trans 64)))
def linear (i : Nat) := all 34 (all 35 (imp (conj (mem 34 i) (mem 35 i))
  (imp (neg LimitPair.forward) (mem 35 34))))
def frame (i : Nat) := conj (Endpoint.trans i) (linear i)
def test (i a : Nat) := all 60 (imp (mem 60 a) (imp (ordinal 60) (mem 60 i)))
def good (i : Nat) := all 3 (imp (query H i 3) (test i 3))
def below (i : Nat) := all 61 (imp (mem 61 i) (good 61))
private def clause := conj (frame 1) (conj RankBridge.raw (below 1))
private def original := conj (frame 30) (conj (Endpoint.trans 60)
  (conj (mem 61 30) (sub 60 61)))

private def bound : Rule original (mem 60 30) := by
  have h : Seq [original] original := Seq.top
  have p : Seq [original] InitialSegment.premise := Alpha.convert h (by decide)
  exact ((Seq.mp.liftTree InitialSegment.bounded).mp p).intro.proof

private def inherit : Rule (ordinal 60) (imp (mem 63 60) (ordinal 63)) := by
  let Γ := [mem 63 60,ordinal 60]
  have h : Seq Γ (ordinal 60) := Seq.top.weak
  have a : Seq Γ (imp (mem 63 60) (Endpoint.trans 63)) := h.second.inst 63 (by decide)
  have t : Seq Γ (imp (mem 63 60) (all 41 (imp (mem 41 63) (mem 41 60)))) :=
    h.first.inst 63 (by decide)
  have b : Seq Γ (imp (mem 64 63) (mem 64 60)) := (t.mp Seq.top).inst 64 (by decide)
  have s := Seq.gen 64 (Seq.intro (h.second.spec.weak.mp (b.weak.mp Seq.top))) (fresh (by decide))
  exact (Seq.pair (a.mp Seq.top) s).intro.intro.proof

private def piece := RankPair.earlier 1 60 61 62
private def ctx := [piece,ex 62 piece,ordinal 60,mem 60 3,query H 1 3,clause]

private def elements : Seq ctx (sub 60 61) := by
  have h : Seq ctx clause := Seq.top.weak.weak.weak.weak.weak
  have w : Seq ctx piece := Seq.top
  have o : Seq ctx (ordinal 60) := Seq.top.weak.weak
  have s : Seq ctx (imp (query H 61 62) (test 61 62)) :=
    (h.second.second.spec.mp w.first).inst 62 (by decide)
  have x : Seq ctx (imp (mem 63 62) (imp (ordinal 63) (mem 63 61))) :=
    (s.mp w.second.first).inst 63 (by decide)
  have y : Seq ctx (imp (mem 63 60) (mem 63 62)) := w.second.second.inst 63 (by decide)
  have d : Seq (mem 63 60::ctx) (mem 63 61) :=
    (x.weak.mp (y.weak.mp Seq.top)).mp (((Seq.mp.liftTree inherit).mp o.weak).mp Seq.top)
  exact Alpha.convert (Seq.gen 63 d.intro (fresh (by decide))) (by decide)

private def step : Rule clause (good 1) := by
  let Γ := [ordinal 60,mem 60 3,query H 1 3,clause]
  have h : Seq Γ clause := Seq.top.weak.weak.weak
  have z : Seq Γ (iff (mem 60 3) (RankPair.test 1 60)) :=
    (h.second.first.spec.spec.mp Seq.top.weak.weak).inst 60 (by decide)
  have w : Seq Γ (ex 61 (ex 62 piece)) := Alpha.convert (z.first.mp Seq.top.weak) (by decide)
  have f : Seq ctx (imp (conj (frame 1) (conj (Endpoint.trans 60)
      (conj (mem 61 1) (sub 60 61)))) (mem 60 1)) :=
    (Seq.mp.liftTree (.generalize 30 bound)).inst 1 (by decide)
  have r : Seq Γ (mem 60 1) := by
    apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have o : Seq ctx (ordinal 60) := Seq.top.weak.weak
    have m : Seq ctx piece := Seq.top
    exact f.mp (Seq.pair h.first.weak.weak (Seq.pair o.first (Seq.pair m.first elements)))
  have a := Seq.gen 60 r.intro.intro (fresh (by decide))
  exact (Seq.gen 3 a.intro (fresh (by decide))).intro.proof

def input := conj (frame 30) (conj LimitPair.down RankBridge.raw)

private def nextFrame : Rule input (imp (mem 1 30) (frame 1)) := by
  let Γ := [mem 1 30,input]
  have h : Seq Γ input := Seq.top.weak
  have d : Seq Γ (imp (mem 1 30) (Endpoint.trans 1)) := h.second.first.inst 1 (by decide)
  have t : Seq Γ (imp (mem 1 30) (all 41 (imp (mem 41 1) (mem 41 30)))) :=
    h.first.first.inst 1 (by decide)
  have a : Seq Γ (imp (mem 34 1) (mem 34 30)) := (t.mp Seq.top).inst 34 (by decide)
  have b : Seq Γ (imp (mem 35 1) (mem 35 30)) := (t.mp Seq.top).inst 35 (by decide)
  let p := conj (mem 34 1) (mem 35 1)
  have k : Seq (p::Γ) p := Seq.top
  have l := h.first.second.spec.spec.weak.mp (Seq.pair (a.weak.mp k.first) (b.weak.mp k.second))
  have r := Seq.gen 34 (Seq.gen 35 l.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.pair (d.mp Seq.top) r).intro.intro.proof

private def bad := neg (good 0)
private def failure := ex 0 (conj (mem 0 30) bad)
private def first := conj (conj (mem 1 30) (neg (good 1)))
  (all 2 (imp (mem 2 1) (neg (neg (good 2)))))

private def noFailure : Rule input (neg failure) := by
  have h : Seq [first,input] input := Seq.top.weak
  have m : Seq [first,input] first := Seq.top
  have d : Seq [first,input] (imp (mem 61 1) (neg (neg (good 61)))) :=
    m.second.inst 61 (by decide)
  have p : Seq [first,input] (below 1) :=
    Seq.gen 61 (Seq.intro (d.weak.mp Seq.top).dne) (fresh (by decide))
  have f := ((Seq.mp.liftTree nextFrame).mp h).mp m.first.first
  have k := (Seq.mp.liftTree step).mp (Seq.pair f (Seq.pair h.second.second p))
  have n := Seq.gen 1 (Seq.deny k m.first.second) (fresh (by decide))
  let u := all bad.domain (imp (transitive bad.domain) (imp bad.inhabited bad.firstIn))
  have names : bad.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have t := Tree.omitBind u u.bound (transitiveMinimumProof bad names)
  have a : Seq [input] (imp (transitive 30) (imp failure (ex 1 first))) :=
    (Seq.mp.liftTree t).inst 30 (by decide)
  have g : Seq [input] input := Seq.top
  have b : Seq [input] (transitive 30) := Alpha.convert g.first.first (by decide)
  exact (Seq.deny n.weak ((a.mp b).weak.mp Seq.top)).intro.proof

def derive : Rule input (good 30) := by
  have g : Seq [input] input := Seq.top
  have l : Seq [input] (below 30) := by
    apply Seq.gen 61 _ (fresh (by decide))
    apply Seq.intro
    have w : Seq [neg (good 61),mem 61 30,input] failure := by
      apply Seq.deny (Seq.pair (Seq.top (p := mem 61 30)).weak (Seq.top (p := neg (good 61)))).weak
      exact (Seq.top (p := all 0 (neg (conj (mem 0 30) bad)))).inst 61 (by decide)
    exact Seq.raa w ((Seq.mp.liftTree noFailure).mp g.weak.weak)
  have s : Seq [input] (imp (conj (frame 30) (conj RankBridge.raw (below 30))) (good 30)) :=
    (Seq.mp.liftTree (.generalize 1 step)).inst 30 (by decide)
  exact (s.mp (Seq.pair g.first (Seq.pair g.second.second l))).intro.proof

end LTF.UG2.Column.RankHeight
