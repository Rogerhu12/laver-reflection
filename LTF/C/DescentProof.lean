import LTF.C.Restriction

/-!
# A formal descent argument

This file only uses trees of the pure Hilbert calculus. The absence
of a minimal member is expressed by an existential predecessor for
each candidate, with the domain bound retained.

The application uses four parameters: a collection of traces X, a
distinguished unit I, a binary relation R giving possible next traces
under a fixed right factor, and a relation H of realized trace-height
pairs. All sets, including the bound on the heights, are quantified in
the conclusion. No global choice of representatives is required.
-/
namespace LTF.C.Hilbert.Descent
open Formula

/-- Every point satisfying p in the domain has a predecessor in the
same domain satisfying p. -/
def smaller (p : Formula) := ex 2 (conj (mem 2 1) (p.meets 2))
def down (p : Formula) := all 1 (imp (p.meets 1) (smaller p))
def none (p : Formula) := imp (down p) (neg p.inhabited)

/-- Neither transitivity nor an ordinal hypothesis is necessary for the
general implication. Separation supplies the set to which foundation applies. -/
def noDescent (p : Formula) (h : p.Names) : Tree (none p) := by
  let Δ := [p.inhabited,down p]
  have has : Seq Δ p.minimal := by
    let s := all p.domain (imp p.inhabited p.minimal)
    let d := Tree.omitBind s s.bound (minimumProof p h)
    exact (Seq.mp.liftTree d.specSelf).mp Seq.top
  have hs := h.space
  unfold subset at hs
  have n₁ : 1 ≠ p.domain := by omega
  have n₂ : 2 ≠ p.domain := by omega
  have fresh₁ : Fresh 1 Δ := by
    simp [Fresh,Δ,inhabited,conj,ex,down,occurs,n₁,h.one]
    <;> grind
  have fresh₂ : Fresh 2 (p.candidate::Δ) := by
    have f := p.unchangedFree (x:=0) (y:=1) h.two (by decide)
    simp [Fresh,Δ,inhabited,candidate,down,smaller,meets,conj,ex,occurs,n₂,h.two,f]
    <;> grind
  have impossible : Seq Δ (all 1 (neg p.candidate)) := by
    have m : Seq (p.candidate::Δ) p.candidate := Seq.top
    have step : Seq (p.candidate::Δ) (down p) := Seq.top.weak.weak
    have l := step.spec.mp m.first
    apply Seq.gen 1 _ fresh₁
    apply Seq.deny _ l
    apply Seq.gen 2 _ fresh₂
    apply Seq.deny Seq.top.second
    exact m.second.spec.weak.mp Seq.top.first
  exact (Seq.deny impossible has).intro.proof

def bounded (p : Formula) (h : p.Names) : Tree (none p).closed :=
  Tree.bindAll (noDescent p h)

-- The coordinates and pair witnesses are disjoint from the four parameters.
def X := 20
def I := 21
def R := 22
def H := 23

def edge (g x y : Nat) := ex 7 (conj (mem 7 g)
  (ex 8 (conj (singleton 8 x 10)
    (ex 9 (conj (Restriction.unordered 9 x y 11) (Restriction.unordered 7 8 9 12))))))

def datum (i x : Nat) := conj (mem x X) (conj (neg (eq x I)) (edge H x i))

/-- A realized height of a nonunit trace in X. -/
def heights := ex 3 (datum 0 3)
def A := heights.domain

theorem names : heights.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩

def heightDescent : Tree (none heights).closed := bounded heights names

def nonempty := ex 3 (mem 3 X)
def cover := all 3 (imp (mem 3 X) (ex 0 (conj (mem 0 A) (edge H 3 0))))
def rightClosed := all 3 (all 4 (imp (conj (mem 3 X) (edge R 3 4)) (mem 4 X)))
def move := conj (mem 2 1) (conj (edge R 3 4) (edge H 4 2))
def drop := all 1 (all 3 (imp (conj (mem 1 A) (conj (neg (eq 3 I)) (edge H 3 1)))
  (ex 2 (ex 4 move))))
def found := ex 3 (conj (mem 3 X) (eq 3 I))

def conclusion := closed (imp (transitive A) (imp nonempty
  (imp cover (imp rightClosed (imp drop found)))))

private def ctx := [neg found, drop, rightClosed, cover, nonempty, transitive A]

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def avoid {Γ : List Formula} {i : Nat} (n : Seq Γ (neg found))
    (hx : Seq Γ (mem i X)) : Seq Γ (neg (eq i I)) := by
  have u : Seq Γ (neg (conj (mem i X) (eq i I))) := (Seq.dne n).inst i rfl
  exact Seq.deny (Seq.pair hx.weak Seq.top) u.weak

/-- Under failure of the conclusion, nonemptiness and coverage give an
actual member of the definable subset. -/
private def start : Seq ctx heights.inhabited := by
  have init : Seq ctx nonempty := Seq.top.weak.weak.weak.weak
  have total : Seq ctx cover := Seq.top.weak.weak.weak
  apply Seq.obtainEx init _ (fresh (by decide)) (by decide)
  have x : Seq (mem 3 X::ctx) (mem 3 X) := Seq.top
  have r := total.weak.spec.mp x
  apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
  let Δ := conj (mem 0 A) (edge H 3 0)::mem 3 X::ctx
  have d : Seq Δ (conj (mem 0 A) (edge H 3 0)) := Seq.top
  have n : Seq Δ (neg found) := Seq.top.weak.weak
  exact Seq.witness 0 (Seq.pair d.first
    (Seq.witness 3 (Seq.pair x.weak (Seq.pair (avoid n x.weak) d.second))))

private def report {Γ : List Formula} (v : Seq Γ (datum 2 4)) :
    Seq Γ (ex 3 (datum 2 3)) := by
  apply Seq.deny v.weak
  have z : Seq (all 3 (neg (datum 2 3))::Γ) (all 3 (neg (datum 2 3))) := Seq.top
  exact z.inst 4 (by decide)

/-- A one-step image stays in X by right closure and its strictly smaller
height stays in A by transitivity. Neither relation has to be functional. -/
private def descend : Seq ctx (down heights) := by
  have step : Seq ctx drop := Seq.top.weak
  have closedR : Seq ctx rightClosed := Seq.top.weak.weak
  have closedA : Seq ctx (transitive A) := Seq.top.weak.weak.weak.weak.weak
  apply Seq.gen 1 _ (fresh (by decide))
  apply Seq.intro
  have current : Seq (heights.meets 1::ctx) (heights.meets 1) := Seq.top
  have dx : Seq (heights.meets 1::ctx) (ex 3 (datum 1 3)) := current.second
  apply Seq.obtainEx dx _ (fresh (by decide)) (by decide)
  let Δ := datum 1 3::heights.meets 1::ctx
  have d : Seq Δ (datum 1 3) := Seq.top
  have next : Seq Δ (ex 2 (ex 4 move)) :=
    step.weak.weak.spec.spec.mp (Seq.pair current.first.weak d.second)
  apply Seq.obtainEx next _ (fresh (by decide)) (by decide)
  have next' : Seq (ex 4 move::Δ) (ex 4 move) := Seq.top
  apply Seq.obtainEx next' _ (fresh (by decide)) (by decide)
  let Ω := move::ex 4 move::Δ
  have t : Seq Ω move := Seq.top
  have n : Seq Ω (neg found) := Seq.top.weak.weak.weak.weak
  have xu : Seq Ω (mem 4 X) := closedR.spec.spec.weak.weak.weak.weak.mp
    (Seq.pair d.first.weak.weak t.second.first)
  have lower : Seq Ω (mem 2 A) :=
    (closedA.spec.weak.mp current.first).spec.weak.weak.weak.mp t.first
  have point : Seq Ω (datum 2 4) := Seq.pair xu (Seq.pair (avoid n xu) t.second.second)
  exact Seq.witness 2 (Seq.pair t.first (Seq.pair lower (report point)))

/-- Any nonempty right-closed collection with representatives of bounded
height contains a trace equal to the unit, provided every bounded nonunit
representative admits one strictly descending step along R. -/
def containsUnit : Tree conclusion := by
  have no : Seq ctx (neg heights.inhabited) :=
    (Seq.mp.liftTree (noDescent heights names)).mp descend
  have yes : Seq [drop,rightClosed,cover,nonempty,transitive A] found :=
    Seq.raa start no
  exact Tree.bindAll yes.intro.intro.intro.intro.intro.proof

end LTF.C.Hilbert.Descent
