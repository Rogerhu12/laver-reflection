/- Adapted for the G14 column construction from LTF/UG3/Relation.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Rules
import LTF.C.SlotPair
import LTF.C.PairEnvelope

/-! Bounded binary separation in the pure calculus. The cut is made on the
actual set of pair objects. Injectivity recovers the two coordinates, including
when they coincide. No functionality or admissibility of the relation is used. -/
namespace LTF.UG2.Column.Relation
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Descent (edge)
open Ordered (op)
open Restriction (unordered)
open PairEnvelope (cover)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def pairIn (t : Nat) := ex 205 (conj (mem 205 t) (op 205 110 111))
def box (a b : Nat) := conj (mem 110 a) (mem 111 b)
def area (a b : Nat) := all 110 (all 111 (imp (box a b) (pairIn 200)))

private def joined := unordered 59 201 202 63
private def unionLaw := all 67 (iff (mem 67 60)
  (ex 66 (conj (mem 66 59) (mem 67 66))))
private def powerLaw (i j : Nat) := all 55 (iff (mem 55 j) (RankRule.sub 55 i))

private def wide : Tree (imp joined (imp unionLaw (imp (box 201 202) (box 60 60)))) := by
  let Γ := [box 201 202,unionLaw,joined]
  have p : Seq Γ joined := Seq.top.weak.weak
  have u : Seq Γ unionLaw := Seq.top.weak
  have t : Seq Γ (box 201 202) := Seq.top
  have l : Seq Γ (iff (mem 201 59) (imp (neg (eq 201 201)) (eq 201 202))) :=
    p.inst 201 (by decide)
  have r : Seq Γ (iff (mem 202 59) (imp (neg (eq 202 201)) (eq 202 202))) :=
    p.inst 202 (by decide)
  have a := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 201)) Seq.top))
  have b := r.second.mp (Seq.intro (Seq.ax (.refl 202)))
  have c : Seq Γ (iff (mem 110 60) (ex 66 (conj (mem 66 59) (mem 110 66)))) :=
    u.inst 110 (by decide)
  have d : Seq Γ (iff (mem 111 60) (ex 66 (conj (mem 66 59) (mem 111 66)))) :=
    u.inst 111 (by decide)
  exact (Seq.pair (c.second.mp (Alpha.convert (Seq.witness 201 (Seq.pair a t.first)) (by decide)))
    (d.second.mp (Alpha.convert (Seq.witness 202 (Seq.pair b t.second)) (by decide)))).intro.intro.intro.proof

private def coverAt (i j : Nat) (h : (powerLaw i j).occurs 55 = false) :
    Rule (powerLaw i j) (cover i j) := by
  have d : Seq [powerLaw i j] (powerLaw i j) := Seq.top
  exact (Seq.gen 55 d.spec.second (by simp [Fresh,h])).intro.proof

private def encase : Tree (imp (conj (cover 60 61) (cover 61 200))
    (imp (box 60 60) (imp (op 205 110 111) (mem 205 200)))) := by
  have h : Seq [] (all 62 (all 34 (all 37 (all 38
      (imp (conj (cover 60 61) (cover 61 62))
      (imp (conj (mem 37 60) (mem 38 60)) (imp (op 34 37 38) (mem 34 62)))))))) :=
    ⟨.generalize 62 (.generalize 34 (.generalize 37 (.generalize 38 PairEnvelope.boundPair)))⟩
  exact ((((h.inst 200 (by decide)).inst 205 (by decide)).inst 110 (by decide)).inst
    111 (by decide)).proof

private def existsPair : Tree (ex 205 (op 205 110 111)) := by
  have s : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
    ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩
  have u : Seq [] (ex 30 (op 30 110 111)) :=
    (s.inst 110 (by decide)).inst 111 (by decide)
  exact (Alpha.convert u (q := ex 205 (op 205 110 111)) (by decide)).proof

private def areaProof : Tree (all 201 (all 202 (ex 200 (area 201 202)))) := by
  have j : Seq [] (ex 59 joined) :=
    Alpha.convert (((Seq.ax .pair).inst 201 (by decide)).inst 202 (by decide)) (by decide)
  have u : Seq [] (ex 60 unionLaw) :=
    Alpha.convert ((Seq.ax .union).inst 59 (by decide)) (by decide)
  have p : Seq [] (ex 61 (powerLaw 60 61)) :=
    Alpha.convert ((Seq.ax .power).inst 60 (by decide)) (by decide)
  have q : Seq [] (ex 200 (powerLaw 61 200)) :=
    Alpha.convert ((Seq.ax .power).inst 61 (by decide)) (by decide)
  have d : Seq [] (ex 200 (area 201 202)) := by
    apply Seq.obtainEx j _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx u.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx p.weak.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx q.weak.weak.weak _ (fresh (by decide)) (by decide)
    apply Seq.witness 200
    apply Seq.gen 110 _ (fresh (by decide))
    apply Seq.gen 111 _ (fresh (by decide))
    apply Seq.intro
    let Γ := [box 201 202,powerLaw 61 200,powerLaw 60 61,unionLaw,joined]
    have c : Seq Γ (box 60 60) :=
      (((Seq.mp.liftTree wide).mp Seq.top.weak.weak.weak.weak).mp Seq.top.weak.weak.weak).mp Seq.top
    have l : Seq Γ (cover 60 61) :=
      (Seq.mp.liftTree (coverAt 60 61 (by decide))).mp Seq.top.weak.weak
    have r : Seq Γ (cover 61 200) :=
      (Seq.mp.liftTree (coverAt 61 200 (by decide))).mp Seq.top.weak
    have v := ((Seq.mp.liftTree encase).mp (Seq.pair l r)).mp c
    apply Seq.obtainEx (Seq.mp.liftTree existsPair) _ (fresh (by decide)) (by decide)
    exact Seq.witness 205 (Seq.pair (v.weak.mp Seq.top) Seq.top)
  exact .generalize 201 (.generalize 202 d.proof)

private def samePair : Tree (imp (op 205 110 111) (imp (op 205 203 204)
    (conj (eq 110 203) (eq 111 204)))) := by
  have s : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
      (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
    ⟨.generalize 30 (.generalize 31 (.generalize 32 (.generalize 33 (.generalize 34 Ordered.inject))))⟩
  exact (((((s.inst 205 (by decide)).inst 110 (by decide)).inst 111 (by decide)).inst
    203 (by decide)).inst 204 (by decide)).proof

def access (t : Nat) := iff (pairIn t) (edge t 110 111)

private def bridge : Tree (all 206 (access 206)) := by
  have s : Seq [] (all 20 (all 21 (all 22
      (iff (EntryCanon.query 20 21 22) (edge 20 21 22))))) :=
    ⟨.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))⟩
  have z : Seq [] (iff (EntryCanon.query 206 110 111) (edge 206 110 111)) :=
    ((s.inst 206 (by decide)).inst 110 (by decide)).inst 111 (by decide)
  have h : Seq [] (access 206) := Alpha.convert z (by decide)
  exact .generalize 206 h.proof

def side (p : Formula) (u : Nat) :=
  conj (op u 203 204) ((p.change 110 203).change 111 204)
def mask (p : Formula) (u : Nat) := ex 203 (ex 204 (side p u))
def test (p : Formula) (t u : Nat) :=
  iff (mem u t) (conj (mem u 200) (mask p u))
def cutLaw (p : Formula) (t : Nat) := all 0 (test p t 0)
def boundLaw (p : Formula) (a b : Nat) := all 110 (all 111 (imp p (box a b)))
def reading (p : Formula) (t : Nat) := all 110 (all 111 (iff (edge t 110 111) p))
def areFresh (i : Nat) (Γ : List Formula) := Γ.all (fun r => !r.occurs i)

/-- Only variable hygiene and the computed substitution identities.
Each use discharges every field by reduction. -/
structure Safe (p : Formula) (a b t : Nat) : Prop where
  start : (all 202 (ex 200 (area 201 202))).allowed 201 a = true
  startEq : (all 202 (ex 200 (area 201 202))).change 201 a = all 202 (ex 200 (area a 202))
  finish : (ex 200 (area a 202)).allowed 202 b = true
  finishEq : (ex 200 (area a 202)).change 202 b = ex 200 (area a b)
  readAt : (access 206).allowed 206 t = true
  readEq : (access 206).change 206 t = access t
  atDomain : (ex (mask p 0).subset (mask p 0).defining).allowed (mask p 0).domain 200 = true
  domainEq : (ex (mask p 0).subset (mask p 0).defining).change (mask p 0).domain 200 =
    ex (mask p 0).subset (cutLaw p (mask p 0).subset)
  atSubset : (cutLaw p t).allowed t (mask p 0).subset = true
  subsetEq : (cutLaw p t).change t (mask p 0).subset = cutLaw p (mask p 0).subset
  subsetFresh : (ex t (cutLaw p t)).occurs (mask p 0).subset = false
  testAt : (test p t 0).allowed 0 205 = true
  testEq : (test p t 0).change 0 205 = test p t 205
  leftFresh : areFresh 203 [mask p 205,op 205 110 111] = true
  rightFresh : areFresh 204 [ex 204 (side p 205),mask p 205,op 205 110 111] = true
  free1 : p.occurs 203 = false
  free2 : p.occurs 204 = false
  shift1 : p.allowed 110 203 = true
  shift2 : (p.change 110 203).allowed 111 204 = true
  back1 : (ex 204 (side p 205)).allowed 203 110 = true
  back2 : ((side p 205).change 203 110).allowed 204 111 = true
  backEq : ((side p 205).change 203 110).change 204 111 = conj (op 205 110 111) p
  pair1 : areFresh 205 [pairIn t,cutLaw p t,area a b,boundLaw p a b] = true
  pair2 : areFresh 205 [p,cutLaw p t,area a b,boundLaw p a b] = true
  pair3 : p.occurs 205 = false
  pair4 : (pairIn t).occurs 205 = false
  inputFree : areFresh 110 [cutLaw p t,area a b,boundLaw p a b] = true
  outputFree : areFresh 111 [cutLaw p t,area a b,boundLaw p a b] = true
  graphFree : areFresh t [area a b,boundLaw p a b] = true
  boxFree : (boundLaw p a b).occurs 200 = false
  noneAtBox : (ex t (conj (all 205 (imp (mem 205 t) (mask p 205))) (reading p t))).occurs 200 = false
  noneAtPair : areFresh 205 [cutLaw p t,area a b,boundLaw p a b] = true

variable {p : Formula} {a b t : Nat} {Γ : List Formula}

private def buildCut (s : Safe p a b t) : Tree (ex t (cutLaw p t)) := by
  let r := mask p 0
  let w := all r.domain (ex r.subset r.defining)
  have f : Seq [] w := ⟨Tree.omitBind w w.bound (.leaf (.separation r))⟩
  have z : Seq [] (ex r.subset (cutLaw p r.subset)) := s.domainEq ▸ f.inst 200 s.atDomain
  have d : Seq [all t (neg (cutLaw p t))] (all t (neg (cutLaw p t))) := Seq.top
  have u : Seq [all t (neg (cutLaw p t))] (neg ((cutLaw p t).change t r.subset)) :=
    d.inst r.subset s.atSubset
  have v : Seq [all t (neg (cutLaw p t))] (neg (cutLaw p r.subset)) := s.subsetEq ▸ u
  have fr : Fresh r.subset [all t (neg (cutLaw p t))] := by
    intro m hm
    obtain rfl := List.mem_singleton.mp hm
    exact s.subsetFresh
  have fin : Seq [] (ex t (cutLaw p t)) := Seq.deny (Seq.gen r.subset v fr) z.weak
  exact fin.proof

private def back {x y : Nat} (e : Seq Γ (eq x y)) (d : Seq Γ (p.change x y))
    (ok : p.allowed x y = true) : Seq Γ p :=
  ((Seq.ax (.classic (p.change x y) p)).mp ((Seq.ax (.eqChange x y (neg p) ok)).mp e)).mp d

private def unmask (s : Safe p a b t) : Rule (op 205 110 111) (imp (mask p 205) p) := by
  let Δ := [mask p 205,op 205 110 111]
  have m : Seq Δ (mask p 205) := Seq.top
  have h : Seq Δ (op 205 110 111) := Seq.top.weak
  have d : Seq Δ p := by
    apply Seq.obtainEx m _ (fresh s.leftFresh) s.free1
    have u : Seq (ex 204 (side p 205)::Δ) (ex 204 (side p 205)) := Seq.top
    apply Seq.obtainEx u _ (fresh s.rightFresh) s.free2
    have z : Seq (side p 205::ex 204 (side p 205)::Δ) (side p 205) := Seq.top
    have e := ((Seq.mp.liftTree samePair).mp h.weak.weak).mp z.first
    exact back (p := p) e.first (back (p := p.change 110 203) e.second z.second s.shift2) s.shift1
  exact d.intro.intro.proof

private def remask (s : Safe p a b t) (h : Seq Γ (op 205 110 111)) (v : Seq Γ p) :
    Seq Γ (mask p 205) := by
  let n := all 203 (neg (ex 204 (side p 205)))
  have d : Seq (n::Γ) n := Seq.top
  have z : Seq (n::Γ) (neg (ex 204 ((side p 205).change 203 110))) := d.inst 110 s.back1
  have w := z.dne.inst 111 s.back2
  have u : Seq (n::Γ) (neg (((side p 205).change 203 110).change 204 111)) := w
  have x : Seq (n::Γ) (neg (conj (op 205 110 111) p)) := s.backEq ▸ u
  exact Seq.deny (Seq.pair h v).weak x

private def readCut (s : Safe p a b t) :
    Seq [cutLaw p t,area a b,boundLaw p a b] (reading p t) := by
  let Δ := [cutLaw p t,area a b,boundLaw p a b]
  have k : Seq Δ (cutLaw p t) := Seq.top
  have u : Seq Δ (area a b) := Seq.top.weak
  have v : Seq Δ (boundLaw p a b) := Seq.top.weak.weak
  have m : Seq Δ (test p t 205) := s.testEq ▸ k.inst 205 s.testAt
  have h : Seq Δ (all 206 (access 206)) := Seq.mp.liftTree bridge
  have c : Seq Δ (access t) := s.readEq ▸ h.inst t s.readAt
  have f : Seq Δ (imp (pairIn t) p) := by
    apply Seq.intro
    have i : Seq (pairIn t::Δ) (pairIn t) := Seq.top
    apply Seq.obtainEx i _ (fresh s.pair1) s.pair3
    have z : Seq (conj (mem 205 t) (op 205 110 111)::pairIn t::Δ)
        (conj (mem 205 t) (op 205 110 111)) := Seq.top
    exact ((Seq.mp.liftTree (unmask s)).mp z.second).mp (m.first.weak.weak.mp z.first).second
  have g : Seq Δ (imp p (pairIn t)) := by
    apply Seq.intro
    have i : Seq (p::Δ) (pairIn 200) := u.spec.spec.weak.mp (v.spec.spec.weak.mp Seq.top)
    apply Seq.obtainEx i _ (fresh s.pair2) s.pair4
    have z : Seq (conj (mem 205 200) (op 205 110 111)::p::Δ)
        (conj (mem 205 200) (op 205 110 111)) := Seq.top
    have l := m.second.weak.weak.mp (Seq.pair z.first (remask s z.second Seq.top.weak))
    exact Seq.witness 205 (Seq.pair l z.second)
  have w := Seq.pair (Seq.intro (f.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (g.weak.mp Seq.top)))
  exact Seq.gen 110 (Seq.gen 111 w (fresh s.outputFree)) (fresh s.inputFree)

/-- Retain the membership condition on the actual pair objects. -/
def clean (p : Formula) (t : Nat) := all 205 (imp (mem 205 t) (mask p 205))

def buildClean (p : Formula) (a b t : Nat) (ok : Safe p a b t) :
    Rule (boundLaw p a b) (ex t (conj (clean p t) (reading p t))) := by
  have h : Seq [boundLaw p a b] (all 201 (all 202 (ex 200 (area 201 202)))) :=
    Seq.mp.liftTree areaProof
  have k : Seq [boundLaw p a b] (all 202 (ex 200 (area a 202))) :=
    ok.startEq ▸ h.inst a ok.start
  have e : Seq [boundLaw p a b] (ex 200 (area a b)) := ok.finishEq ▸ k.inst b ok.finish
  have d : Seq [boundLaw p a b] (ex t (conj (clean p t) (reading p t))) := by
    apply Seq.obtainEx e _ (by simp [Fresh,ok.boxFree]) ok.noneAtBox
    have c : Seq [area a b,boundLaw p a b] (ex t (cutLaw p t)) := Seq.mp.liftTree (buildCut ok)
    apply Seq.obtainEx c _ (fresh ok.graphFree) (by simp [ex,occurs])
    let Δ := [cutLaw p t,area a b,boundLaw p a b]
    have v : Seq Δ (cutLaw p t) := Seq.top
    have m : Seq Δ (test p t 205) := ok.testEq ▸ v.inst 205 ok.testAt
    have u : Seq Δ (clean p t) := Seq.gen 205
      (Seq.intro (m.first.weak.mp Seq.top).second) (fresh ok.noneAtPair)
    exact Seq.witness t (Seq.pair u (readCut ok))
  exact d.intro.proof

/-- Construct an exact relation, including negative tests on all sets. -/
def build (p : Formula) (a b t : Nat) (ok : Safe p a b t) :
    Rule (all 110 (all 111 (imp p (conj (mem 110 a) (mem 111 b)))))
      (ex t (all 110 (all 111 (iff (edge t 110 111) p)))) := by
  have r : Rule (conj (clean p t) (reading p t)) (reading p t) :=
    (Seq.top (Γ := []) (p := conj (clean p t) (reading p t))).second.intro.proof
  exact cut (buildClean p a b t ok) (Stage.liftEx t r)

end LTF.UG2.Column.Relation
