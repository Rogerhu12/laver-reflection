import LTF.UG2.Relation
import LTF.U1.Adjunction

/-! G09. Separate the realised heights without choosing representatives.
The second coordinate is bounded using uniqueness at gamma for each map. -/
namespace LTF.UG2.Fibres
open LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Height (D clean describes)
open Descent (edge H A)
open Stage (elt)
open Relation (fresh)

set_option maxRecDepth 4096

private def back {Γ : List Formula} {i j : Nat} {p : Formula}
    (e : Seq Γ (eq i j)) (d : Seq Γ (p.change i j)) (ok : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp d

def successor : Tree (ex A (succAt 90 A)) := by
  let a := Junk.add 90 90 A
  have h : Seq [] (ex A a) := Alpha.convert
    (((Seq.mp.liftTree Junk.adjoin).inst 90 (by decide +kernel)).inst 90 (by decide +kernel)) (by decide +kernel)
  have d : Seq [a] a := Seq.top
  let test := imp (neg (mem 7 90)) (eq 7 90)
  have u : Seq [a] (conj (imp (mem 7 90) (mem 7 A)) (imp (mem 7 A) test)) :=
    d.second.inst 7 (by decide +kernel)
  have v : Seq [test,a] (mem 7 A) := by
    have n : Seq [neg (mem 7 A),test,a] (neg (mem 7 90)) :=
      Seq.deny (u.first.weak.weak.weak.mp Seq.top) Seq.top.weak
    have e : Seq [neg (mem 7 A),test,a] (eq 7 90) := Seq.top.weak.mp n
    exact Seq.raa (back (p := mem 7 A) e d.first.weak.weak rfl) Seq.top
  have k := Seq.gen 7 (Seq.pair u.second v.intro) (fresh (by decide +kernel))
  exact (Stage.liftEx A k.intro.proof).mp h.proof

private def le (y : Nat) := imp (neg (mem y 90)) (eq y 90)
private def data := conj (valid 108 106) (conj (agrees 110 108)
  (conj (edge 110 27 106) (all 109 (imp (edge 110 27 109) (eq 109 106)))))
private def outputs (x : Nat) := all 109 (imp (edge x 27 109) (le 109))
def allOutputs := all 110 (imp (mem 110 Height.pool) (outputs 110))

private def extract : Rule (eligible 110) (outputs 110) := by
  have h : Seq [data] data := Seq.top
  have b : Seq [data] (le 106) := h.first.first
  have f : Seq [data] (all 109 (imp (edge 110 27 109) (eq 109 106))) :=
    h.second.second.second
  have law : Rule (conj (le 106) (all 109 (imp (edge 110 27 109) (eq 109 106))))
      (outputs 110) := by
    let s := conj (le 106) (all 109 (imp (edge 110 27 109) (eq 109 106)))
    have m : Seq [edge 110 27 109,s] s := Seq.top.weak
    have z : Seq [edge 110 27 109,s] (le 109) :=
      back (p := le 109) (m.second.spec.mp Seq.top) m.first rfl
    exact (Seq.gen 109 z.intro (fresh (by decide +kernel))).intro.proof
  have k := (Seq.mp.liftTree law).mp (Seq.pair b f)
  exact (Height.unpack [106,107,108] k (by decide +kernel)).intro.proof

def bounds : Rule poolLaw allOutputs := by
  have h : Seq [poolLaw] poolLaw := Seq.top
  have e : Seq [mem 110 Height.pool,poolLaw] (eligible 110) :=
    (h.spec.first.weak.mp Seq.top).second
  exact (Seq.gen 110 ((Seq.mp.liftTree extract).mp e).intro
    (by simp [Fresh, poolLaw, occurs])).intro.proof

/-- A common bound for the two coordinates of a realised height. -/
private def combined := conj (all 110 (imp (elt 110) (mem 110 60)))
  (all 112 (imp (mem 112 A) (mem 112 60)))

private def joinSets : Tree (ex 60 combined) := by
  let p := Restriction.unordered 70 Stage.carrier A 71
  let q := Junk.over 70 60
  have a : Seq [] (ex 70 p) := Alpha.convert
    (((Seq.ax .pair).inst Stage.carrier (by decide +kernel)).inst A (by decide +kernel)) (by decide +kernel)
  have b : Seq [] (ex 60 q) :=
    Alpha.convert ((Seq.mp.liftTree Junk.bound).inst 70 (by decide +kernel)) (by decide +kernel)
  have h : Seq [q,p] p := Seq.top.weak
  have k : Seq [q,p] q := Seq.top
  have l : Seq [q,p] (iff (mem Stage.carrier 70)
      (imp (neg (eq Stage.carrier Stage.carrier)) (eq Stage.carrier A))) :=
    h.inst Stage.carrier (by decide +kernel)
  have r : Seq [q,p] (iff (mem A 70)
      (imp (neg (eq A Stage.carrier)) (eq A A))) := h.inst A (by decide +kernel)
  have w := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl Stage.carrier)) Seq.top))
  have v := r.second.mp (Seq.intro (Seq.ax (.refl A)))
  have x : Seq [q,p] (imp (mem Stage.carrier 70) (imp (elt 110) (mem 110 60))) :=
    (k.inst 110 (by decide +kernel)).inst Stage.carrier (by decide +kernel)
  have y : Seq [q,p] (imp (mem A 70) (imp (mem 112 A) (mem 112 60))) :=
    (k.inst 112 (by decide +kernel)).inst A (by decide +kernel)
  have d : Seq [q,p] combined := Seq.pair (Seq.gen 110 (x.mp w) (fresh (by decide +kernel)))
    (Seq.gen 112 (y.mp v) (fresh (by decide +kernel)))
  have t : Seq [] (ex 60 combined) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 60 d
  exact t.proof

private def entry (x y : Nat) := conj (mem 111 Height.pool)
  (conj (describes D x 111) (edge 111 27 y))
private def actual (x y : Nat) := conj (clean x) (ex 111 (entry x y))

private def separate : Tree (ex H (Relation.separated actual)) := by
  let p := Relation.matrix actual 0
  let t := all p.domain (ex p.subset p.defining)
  have h : Seq [] t := ⟨Tree.omitBind t t.bound (.leaf (.separation p))⟩
  exact (Alpha.convert (h.inst 62 (by decide +kernel))
    (q := ex H (Relation.separated actual)) (by decide +kernel)).proof

def source := conj allOutputs (conj traces (succAt 90 A))

private def checkBound : Seq [combined,source] (Relation.bounded actual) := by
  apply Seq.gen 110 _ (fresh (by decide +kernel))
  apply Seq.gen 112 _ (fresh (by decide +kernel))
  apply Seq.intro
  let Γ := [actual 110 112,combined,source]
  have d : Seq Γ (actual 110 112) := Seq.top
  apply Seq.obtainEx d.second _ (fresh (by decide +kernel)) (by decide +kernel)
  let Δ := entry 110 112 :: Γ
  have w : Seq Δ (entry 110 112) := Seq.top
  have h : Seq Δ source := Seq.top.weak.weak.weak
  have k : Seq Δ combined := Seq.top.weak.weak
  have t := h.second.first.spec.second.mp (Seq.pair d.first.weak
    (Seq.witness 111 (Seq.pair w.first w.second.first)))
  have f : Seq Δ (imp (mem 111 Height.pool) (outputs 111)) := h.first.inst 111 (by decide +kernel)
  have m : Seq Δ (imp (edge 111 27 112) (le 112)) := (f.mp w.first).inst 112 (by decide +kernel)
  have a : Seq Δ (iff (mem 112 A) (le 112)) := h.second.second.inst 112 (by decide +kernel)
  exact Seq.pair (k.first.spec.mp t) (k.second.spec.mp (a.second.mp (m.mp w.second.second)))

def collect : Rule source (ex H fibres) := by
  have s : Relation.Slots actual := by constructor <;> rfl
  have q : Seq [combined,source] (ex H fibres) :=
    (Seq.mp.liftTree (Relation.exactOnly s separate)).mp checkBound
  have t : Seq [source] (ex H fibres) :=
    Seq.obtainEx (Seq.mp.liftTree joinSets) q (fresh (by decide +kernel)) (by decide +kernel)
  exact t.intro.proof

end LTF.UG2.Fibres
