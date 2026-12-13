import LTF.C.GeometryMotion
import LTF.C.IterationPrefix

/-! If a cut contains a moved point, the critical point belongs to it.
Closure of the cut under the original embedding would then keep the
whole prefix and its next value gamma inside the cut. -/
namespace LTF.C.Hilbert.C2.Geometry.Escape
open Formula
open Descent (edge)
open Right (U)
open Height (D)
open Statement (inductiveAtZero)
open IdentityDiagonal (rankData)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def atMost := imp (neg (mem 100 27)) (eq 100 27)
private def moved := conj (mem 101 100) (neg (edge 53 101 101))
private def leaving := conj (mem 102 100) (conj (edge 53 102 103) (neg (mem 103 100)))
private def exitAt := ex 102 (ex 103 leaving)
private def contained := all 14 (imp (mem 14 100) (mem 14 27))
private def low := conj contained (conj (transitive 100) (neg (mem 27 100)))

private def under : Rule rankData (imp atMost low) := by
  let Γ := [atMost,rankData]
  have b : Seq Γ atMost := Seq.top
  have r := (Seq.mp.liftTree RankStages.orderProof).mp (Seq.top.weak : Seq Γ rankData)
  have t : Seq Γ (imp (mem 100 27) (all 2 (imp (mem 2 100) (mem 2 27)))) :=
    r.first.inst 100 (by decide)
  have d : Seq Γ (imp (mem 100 27) (transitive 100)) := r.second.first.inst 100 (by decide)
  have m : Seq (mem 14 100::Γ) (mem 14 100) := Seq.top
  have a : Seq (mem 14 100::Γ) (mem 14 27) := by
    let Δ := neg (mem 14 27)::mem 14 100::Γ
    have e : Seq Δ (neg (mem 100 27)) := by
      have q := (t.weak.weak.weak.mp (Seq.top : Seq (mem 100 27::Δ) (mem 100 27))).inst 14 (by decide)
      exact Seq.deny (q.mp m.weak.weak) Seq.top.weak
    exact Seq.raa (eqMove (b.weak.weak.mp e) m.weak (by decide)) Seq.top
  have i : Seq Γ contained := Seq.gen 14 a.intro (fresh (by decide +kernel))
  have n : Seq Γ (neg (mem 27 27)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 27 (by decide)
  have f : Seq Γ (neg (mem 27 100)) := Seq.deny ((i.inst 27 (by decide)).weak.mp Seq.top) n.weak
  have u : Seq Γ (transitive 100) := by
    have z : Seq (neg (transitive 100)::Γ) (neg (transitive 100)) := Seq.top
    have k := Seq.deny (d.weak.weak.mp Seq.top) z.weak
    exact Seq.raa r.first.weak (eqMove (b.weak.mp k) z (by decide))
  exact (Seq.pair i (Seq.pair u f)).intro.intro.proof

private def outside := conj rankData (conj restricts low)
private def onCut := all 14 (imp (mem 14 100) (all 16 (imp (edge 86 14 16) (edge 53 14 16))))
private def transfer : Rule outside onCut := by
  let Γ := [mem 14 100,outside]
  have h : Seq Γ outside := Seq.top.weak
  have a := (Seq.mp.liftTree IdentityDiagonal.level).mp h.first
  have m := (a.inst 14 (by decide)).mp (h.second.second.first.spec.mp Seq.top)
  have u : Seq Γ (iff (edge 53 14 16) (edge 86 14 16)) :=
    ((h.second.first.second.inst 14 (by decide)).mp m).inst 16 (by decide)
  have v := Seq.gen 16 u.second (fresh (by decide +kernel))
  exact (Seq.gen 14 v.intro (fresh (by decide +kernel))).intro.proof

private def stable := all 14 (imp (mem 14 100) (all 16 (imp (edge 86 14 16) (mem 16 100))))
private def ifClosed : Rule onCut (imp (neg exitAt) stable) := by
  let Γ := [edge 86 14 16,mem 14 100,neg exitAt,onCut]
  have t : Seq Γ onCut := Seq.top.weak.weak.weak
  have n : Seq Γ (neg exitAt) := Seq.top.weak.weak
  have m : Seq Γ (mem 14 100) := Seq.top.weak
  have k := (t.spec.mp m).spec.mp Seq.top
  have e : Seq (neg (mem 16 100)::Γ) exitAt :=
    Alpha.convert (Seq.witness 14 (Seq.witness 16 (Seq.pair m.weak (Seq.pair k.weak
      (Seq.top : Seq (neg (mem 16 100)::Γ) (neg (mem 16 100))))))) (by decide)
  have d : Seq Γ (mem 16 100) := Seq.raa e n.weak
  have v := Seq.gen 16 d.intro (fresh (by decide))
  exact (Seq.gen 14 v.intro (fresh (by decide))).intro.intro.proof

private def baseFacts := conj SameHierarchy.linear (conj low (conj onCut
  (conj moved (conj firstMotion Right.below))))
private def keep (i : Nat) := all 16 (imp (edge U i 16) (mem 16 100))

private def initial : Rule baseFacts (Induction.base (keep 0)) := by
  let Γ := [edge U 4 16,vacuous 4,baseFacts]
  have h : Seq Γ baseFacts := Seq.top.weak.weak
  have f := h.second.second.second
  have z := f.first
  have a := (f.second.first.spec.mp Seq.top.weak).spec.mp Seq.top
  have b : Seq Γ (mem 16 27) := (f.second.second.inst 4 (by decide)).spec.mp Seq.top
  have c := (h.second.first.first.inst 101 (by decide)).mp z.first
  have u : Seq Γ (imp (conj (mem 16 27) (mem 101 27))
      (imp (neg (imp (neg (mem 16 101)) (eq 16 101))) (mem 101 16))) :=
    (h.first.inst 16 (by decide)).inst 101 (by decide)
  have x : Seq Γ (imp (mem 101 16) (edge 86 101 101)) := a.second.inst 101 (by decide)
  have y : Seq Γ (imp (edge 86 101 101) (edge 53 101 101)) :=
    ((h.second.second.first.inst 101 (by decide)).mp z.first).inst 101 (by decide)
  have e : Seq Γ (imp (neg (mem 16 101)) (eq 16 101)) :=
    Seq.raa (y.weak.mp (x.weak.mp ((u.mp (Seq.pair b c)).weak.mp Seq.top))) z.second.weak
  have t : Seq Γ (imp (mem 16 101) (mem 16 100)) :=
    ((h.second.first.second.first.inst 101 (by decide)).mp z.first).inst 16 (by decide)
  have n : Seq (neg (mem 16 100)::Γ) (neg (mem 16 100)) := Seq.top
  have v := Seq.deny (t.weak.weak.mp Seq.top) n.weak
  have p : Seq Γ (mem 16 100) := Seq.raa z.first.weak (eqMove (e.weak.mp v) n (by decide))
  have q := Seq.gen 16 p.intro (fresh (by decide +kernel))
  exact (Seq.gen 4 q.intro (fresh (by decide +kernel))).intro.proof

private def steps : Rule (conj stable RestrictedPoints.fullPoints) (Induction.step (keep 0)) := by
  let t := conj stable RestrictedPoints.fullPoints
  let Γ := [edge U 5 16,succAt 4 5,keep 4,t]
  have h : Seq Γ t := Seq.top.weak.weak.weak
  have k : Seq Γ (keep 4) := Seq.top.weak.weak
  have a := (h.second.spec.spec.mp Seq.top.weak).spec.mp Seq.top
  have r : Seq Γ (mem 16 100) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    let p := conj (edge U 4 14) (edge 86 14 16)
    have m : Seq (p::Γ) p := Seq.top
    exact (h.first.spec.weak.mp ((k.inst 14 (by decide)).weak.mp m.first)).spec.mp m.second
  have u := Seq.gen 16 r.intro (fresh (by decide))
  have v := Seq.gen 5 u.intro (fresh (by decide))
  exact (Seq.gen 4 v.intro (fresh (by decide))).intro.proof

private def finalLink := conj inductiveAtZero (conj (edge U 0 95) (edge 86 95 27))
private def data := conj baseFacts (conj RestrictedPoints.fullPoints finalLink)

private def cross : Rule data exitAt := by
  let Γ := [neg exitAt,data]
  have h : Seq Γ data := Seq.top.weak
  have t := h.second.second
  have f := h.first
  have s := ((Seq.mp.liftTree ifClosed).mp f.second.second.first).mp Seq.top
  have a := (Seq.mp.liftTree initial).mp f
  have b := (Seq.mp.liftTree steps).mp (Seq.pair s h.second.first)
  have p := Induction.proof (keep 0) ⟨by decide,by decide,by decide,by decide,by decide⟩
  have k := (((Seq.mp.liftTree p).mp a).mp b).spec.mp t.first
  have x := (k.inst 95 (by decide)).mp t.second.first
  have y : Seq Γ (imp (edge 86 95 27) (mem 27 100)) :=
    ((s.inst 95 (by decide)).mp x).inst 27 (by decide)
  exact (Seq.raa (y.mp t.second.second) f.second.first.second.second).intro.proof

private def actual := conj restricted prefixU

private def source : Rule actual (imp atMost (imp moved data)) := by
  let Γ := [moved,atMost,actual]
  have h : Seq Γ actual := Seq.top.weak.weak
  have l : Seq Γ layered := h.first.first
  have q := l.first
  have r : Seq Γ rankData := Seq.pair l.second.first.first l.second.second.first
  have y := ((Seq.mp.liftTree under).mp r).mp Seq.top.weak
  have c := (Seq.mp.liftTree transfer).mp (Seq.pair r (Seq.pair h.first.second.second y))
  have f := ((Seq.mp.liftTree strictFirst).mp q).mp h.second
  have p := ((Seq.mp.liftTree prefixPoints).mp q).mp h.second
  have o := ((Seq.mp.liftTree RankStages.orderProof).mp r).second.second
  have a : Seq Γ baseFacts := Seq.pair o (Seq.pair y
    (Seq.pair c (Seq.pair Seq.top (Seq.pair f p.first))))
  have z := q.second.second.second.second
  have g := (Seq.mp.liftTree uAtZero).mp (Seq.pair h.second (Seq.pair q.first.second.first z.first))
  have v : Seq Γ finalLink := Seq.pair q.first.first (Seq.pair g z.second.second.second.second.second.first)
  exact (Seq.pair a (Seq.pair p.second v)).intro.intro.intro.proof

private def derive : Rule actual (escapes 53) := by
  let Γ := [moved,atMost,actual]
  have h : Seq Γ actual := Seq.top.weak.weak
  have d := (Seq.mp.liftTree cross).mp ((((Seq.mp.liftTree source).mp h).mp Seq.top.weak).mp Seq.top)
  have v := Height.unpack [101] d (by decide +kernel)
  exact (Seq.gen 100 v.intro.intro (fresh (by decide +kernel))).intro.proof

def build : Rule restricted (escapes 53) := by
  have h : Seq [restricted] restricted := Seq.top
  have d : Seq [restricted] (escapes 53) := by
    apply Seq.obtainEx (Seq.mp.liftTree Iteration.Prefix.build) _ (fresh (by decide +kernel)) (by decide)
    exact (Seq.mp.liftTree derive).mp (Seq.pair h.weak Seq.top)
  exact d.intro.proof

#check build
#print axioms build
end LTF.C.Hilbert.C2.Geometry.Escape
