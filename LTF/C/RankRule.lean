import LTF.C.DescentProof
import LTF.C.Transport

/-!
# Syntactic uniqueness of a cumulative hierarchy

Two graphs may have extra entries away from the common transitive domain.
On the domain we ask for totality and the membership recursion for each
entry. Functionality is not an extra premise. A first disagreement would
have the same predecessor values on both sides. Equality substitution
transports the subset test, and extensionality identifies the two values.
-/
namespace LTF.C.Hilbert.RankRule
open Formula
open Descent (edge)

def H := 20
def G := 21

/-- Every value of H at i is equal to every value of G at i. -/
def agree (i : Nat) :=
  all 3 (imp (edge H i 3) (all 4 (imp (edge G i 4) (eq 3 4))))

def mismatch := neg (agree 0)
def D := mismatch.domain

def sub (x b : Nat) := all 16 (imp (mem 16 x) (mem 16 b))

def entry (g b : Nat) := conj (edge g 2 b) (sub 15 b)
def before (g b : Nat) := conj (mem 2 1) (ex b (entry g b))
def rhs (g b : Nat) := ex 2 (before g b)

/-- For every i in D and every A with (i,A) in g,
x belongs to A iff some earlier value B contains x as a subset.
The arguments a,b give the names of A,B. -/
def rankRule (g a b : Nat) :=
  all 1 (imp (mem 1 D) (all a (imp (edge g 1 a)
    (all 15 (iff (mem 15 a) (rhs g b))))))

def total (g b : Nat) := all 2 (imp (mem 2 D) (ex b (edge g 2 b)))

def hypotheses :=
  conj (transitive D) (conj (total H 13) (conj (total G 14)
    (conj (rankRule H 3 13) (rankRule G 4 14))))

def conclusion := all 0 (imp (mem 0 D) (agree 0))
def sentence := closed (imp hypotheses conclusion)

private theorem names : mismatch.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩

private def first :=
  conj (conj (mem 1 D) (neg (agree 1)))
    (all 2 (imp (mem 2 1) (neg (neg (agree 2)))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula}

private def earlier (h : Seq Γ hypotheses) (u : Seq Γ first) (m : Seq Γ (mem 2 1)) :
    Seq Γ (conj (mem 2 D) (agree 2)) :=
  Seq.pair ((h.first.spec.mp u.first.first).spec.mp m) (Seq.dne (u.second.spec.mp m))

private def values (s : Seq Γ (agree 2))
    (e : Seq Γ (edge H 2 13)) (f : Seq Γ (edge G 2 14)) : Seq Γ (eq 13 14) := by
  have x : Seq Γ (imp (edge H 2 13) (all 4 (imp (edge G 2 4) (eq 13 4)))) :=
    s.inst 13 (by decide)
  have y : Seq Γ (imp (edge G 2 14) (eq 13 14)) := (x.mp e).inst 14 (by decide)
  exact y.mp f

private def backwards (d : Seq Γ (eq 13 14)) : Seq Γ (eq 14 13) := by
  have e : Seq Γ (eq 14 14) := Seq.ax (.refl 14)
  have u : Seq Γ (imp (eq 14 14) (eq 14 13)) :=
    ((Seq.ax (.eqChange 13 14 (neg (eq 14 13)) (by decide))).mp d |>
      fun a => (Seq.ax (.classic (eq 14 14) (eq 14 13))).mp a)
  exact u.mp e

private def localCtx := [first,hypotheses]

private def forward : Seq localCtx (imp (rhs H 13) (rhs G 14)) := by
  apply Seq.intro
  have r : Seq (rhs H 13::localCtx) (rhs H 13) := Seq.top
  apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
  let Δ := before H 13::rhs H 13::localCtx
  have b : Seq Δ (before H 13) := Seq.top
  have m : Seq Δ first := Seq.top.weak.weak
  have h : Seq Δ hypotheses := Seq.top.weak.weak.weak
  have k := earlier h m b.first
  have y := h.second.second.first.spec.mp k.first
  apply Seq.obtainEx b.second _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
  let Ω := edge G 2 14 :: entry H 13 :: Δ
  have e : Seq Ω (edge G 2 14) := Seq.top
  have a : Seq Ω (entry H 13) := Seq.top.weak
  have v := values k.second.weak.weak a.first e
  have t : Seq Ω (sub 15 14) := eqMove v a.second (by decide)
  exact Seq.witness 2 (Seq.pair b.first.weak.weak (Seq.witness 14 (Seq.pair e t)))

private def reverse : Seq localCtx (imp (rhs G 14) (rhs H 13)) := by
  apply Seq.intro
  have r : Seq (rhs G 14::localCtx) (rhs G 14) := Seq.top
  apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
  let Δ := before G 14::rhs G 14::localCtx
  have b : Seq Δ (before G 14) := Seq.top
  have m : Seq Δ first := Seq.top.weak.weak
  have h : Seq Δ hypotheses := Seq.top.weak.weak.weak
  have k := earlier h m b.first
  have y := h.second.first.spec.mp k.first
  apply Seq.obtainEx b.second _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
  let Ω := edge H 2 13 :: entry G 14 :: Δ
  have e : Seq Ω (edge H 2 13) := Seq.top
  have a : Seq Ω (entry G 14) := Seq.top.weak
  have v := backwards (values k.second.weak.weak e a.first)
  have t : Seq Ω (sub 15 13) := eqMove v a.second (by decide)
  exact Seq.witness 2 (Seq.pair b.first.weak.weak (Seq.witness 13 (Seq.pair e t)))


private def paired := edge G 1 4 :: edge H 1 3 :: localCtx

private def allSets : Seq paired (all 15 (iff (mem 15 3) (mem 15 4))) := by
  have a : Seq paired (edge H 1 3) := Seq.top.weak
  have b : Seq paired (edge G 1 4) := Seq.top
  have i : Seq paired first := Seq.top.weak.weak
  have h : Seq paired hypotheses := Seq.top.weak.weak.weak
  have rules := h.second.second.second
  have x := ((rules.first.spec.mp i.first.first).spec.mp a).spec
  have y := ((rules.second.spec.mp i.first.first).spec.mp b).spec
  have f : Seq paired (imp (rhs H 13) (rhs G 14)) := forward.weak.weak
  have r : Seq paired (imp (rhs G 14) (rhs H 13)) := reverse.weak.weak
  apply Seq.gen 15 _ (fresh (by decide))
  exact Seq.pair
    (Seq.intro (y.second.weak.mp (f.weak.mp (x.first.weak.mp Seq.top))))
    (Seq.intro (x.second.weak.mp (r.weak.mp (y.first.weak.mp Seq.top))))

private def equal : Seq paired (eq 3 4) := by
  have t : Seq paired (iff (mem 2 3) (mem 2 4)) := allSets.inst 2 (by decide)
  have e : Seq paired (imp (all 2 (iff (mem 2 3) (mem 2 4))) (eq 3 4)) :=
    ((Seq.ax .ext).inst 3 (by decide)).inst 4 (by decide)
  exact e.mp (Seq.gen 2 t (fresh (by decide)))

private def noFirst : Seq [hypotheses] (all 1 (neg first)) := by
  have a : Seq localCtx (agree 1) := by
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 4 _ (fresh (by decide))
    exact equal.intro
  have u : Seq localCtx first := Seq.top
  exact Seq.gen 1 (Seq.deny a u.first.second) (fresh (by decide))

private def consistent : Seq [hypotheses] (neg mismatch.inhabited) := by
  let r := all D (imp (transitive D) (imp mismatch.inhabited mismatch.firstIn))
  have t : Tree r := Tree.omitBind r r.bound (transitiveMinimumProof mismatch names)
  have h : Seq [hypotheses] hypotheses := Seq.top
  have d : Seq [hypotheses] (imp mismatch.inhabited (ex 1 first)) :=
    (Seq.mp.liftTree t.specSelf).mp h.first
  exact Seq.deny noFirst.weak (d.weak.mp Seq.top)

/-- The open version is ready for instantiation in a larger tree. -/
def openProof : Tree (imp hypotheses conclusion) := by
  have a : Seq [hypotheses] conclusion := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    let Δ := [neg (agree 0),mem 0 D,hypotheses]
    have bad : Seq Δ mismatch.inhabited := Seq.witness 0 (Seq.pair Seq.top.weak Seq.top)
    exact Seq.raa bad consistent.weak.weak
  exact a.intro.proof

/-- A closed pure ZF derivation. Only the domain and the two graphs are
parameters. No well-order or ordinal assumptions enter the argument. -/
def uniqueness : Tree sentence := Tree.bindAll openProof

end LTF.C.Hilbert.RankRule
