import LTF.C.Height
import LTF.C.Induction

/-!
# First return of the left-associated powers

Q is indexed from zero, so its entry at i is the (i+1)-st positive
left-associated power. The same transitive set A bounds both the heights
and the indices. The recurrence is only an equality of rows at a given
successor. Successors of natural indices are constructed in the proof.
-/
namespace LTF.C.Hilbert.Orbit
open Formula
open Descent (edge A H I R X)
open Statement (inductiveAtZero)

def Q := 55
def atUnit (i : Nat) := edge Q i I

def indices := all 0 (iff inductiveAtZero (ex 3 (edge Q 0 3)))
def bounded := all 0 (imp inductiveAtZero (mem 0 A))
def values := all 3 (iff (mem 3 X) (ex 0 (edge Q 0 3)))
def recurrence := all 0 (all 3 (imp (edge Q 0 3)
  (all 5 (imp (succAt 0 5) (all 4 (iff (edge Q 5 4) (edge R 3 4)))))))
def realized := all 0 (all 3 (imp (edge Q 0 3)
  (ex 0 (conj (mem 0 A) (edge H 3 0)))))

def graphLaws := conj indices (conj bounded (conj values (conj recurrence realized)))
def laws := conj (conj Height.presentations Height.interpolation)
  (conj (transitive A) graphLaws)

def earliest := conj (conj (mem 1 A) (atUnit 1)) (all 2 (imp (mem 2 1) (neg (atUnit 2))))
def firstReturn := ex 1 earliest
def naturalReturn := ex 1 (conj (inductiveAtZero.change 0 1) earliest)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q : Formula}

private def rename {i j : Nat} (h : Seq Γ (ex i p)) (f : Fresh i Γ)
    (side : q.occurs i = false) (ok : q.allowed j i = true)
    (e : q.change j i = p) : Seq Γ (ex j q) := by
  have a : Seq (all j (neg q)::Γ) (all j (neg q)) := Seq.top
  have t : Seq (all j (neg q)::Γ) (neg (q.change j i)) := a.inst i ok
  rw [e] at t
  exact Seq.deny (Seq.gen i t (f.cons (by simp [occurs,side]))) h.weak

-- Work with the witness to the infinity axiom in slot 6.
private def start (n : Nat) := conj (vacuous n) (mem n 6)
private def follow (n : Nat) := conj (succAt 4 n) (mem n 6)
private def closedSet := conj (ex 4 (start 4)) (all 4 (imp (mem 4 6) (ex 5 (follow 5))))
private def hasZero := all 4 (imp (vacuous 4) (mem 4 6))
private def hasSucc := all 4 (imp (mem 4 6) (all 5 (imp (succAt 4 5) (mem 5 6))))

private def base : Seq [closedSet] hasZero := by
  have g : Seq [closedSet] closedSet := Seq.top
  have e : Seq [closedSet] (ex 8 (start 8)) :=
    rename g.first (fresh (by decide)) (by decide) (by decide) rfl
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.obtainEx e.weak _ (fresh (by decide)) (by decide)
  have a : Seq [start 8,vacuous 4,closedSet] (start 8) := Seq.top
  exact (((Seq.mp.liftTree emptyTransport).mp a.first).mp Seq.top.weak).mp a.second

private def step : Seq [closedSet] hasSucc := by
  have g : Seq [closedSet] closedSet := Seq.top
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  have k : Seq [mem 4 6,closedSet] (ex 5 (follow 5)) := g.second.spec.weak.mp Seq.top
  have e : Seq [mem 4 6,closedSet] (ex 8 (follow 8)) :=
    rename k (fresh (by decide)) (by decide) (by decide) rfl
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.obtainEx e.weak _ (fresh (by decide)) (by decide)
  have a : Seq [follow 8,succAt 4 5,mem 4 6,closedSet] (follow 8) := Seq.top
  exact (((Seq.mp.liftTree succTransport).mp a.first).mp Seq.top.weak).mp a.second

/-- Infinity gives a particular inductive set. Its closure supplies
a successor for every member of the intersection of inductive sets. -/
def successorExists : Tree (imp inductiveAtZero (ex 5 (succAt 0 5))) := by
  have e : Seq [inductiveAtZero] (ex 6 closedSet) := Seq.ax .infinity
  have d : Seq [closedSet,inductiveAtZero] (ex 5 (succAt 0 5)) := by
    let Δ := [closedSet,inductiveAtZero]
    have s : Seq Δ closedSet := Seq.top
    have n : Seq Δ inductiveAtZero := Seq.top.weak
    have atSix : Seq Δ (imp hasZero (imp hasSucc (mem 0 6))) := n.inst 6 (by decide)
    have b : Seq Δ hasZero := (Seq.mp.liftTree base.intro.proof).mp s
    have k : Seq Δ hasSucc := (Seq.mp.liftTree step.intro.proof).mp s
    have q : Seq Δ (imp (mem 0 6) (ex 5 (conj (succAt 0 5) (mem 5 6)))) :=
      s.second.inst 0 (by decide)
    apply Seq.obtainEx (q.mp ((atSix.mp b).mp k)) _ (fresh (by decide)) (by decide)
    exact Seq.witness 5 Seq.top.first
  exact (Seq.obtainEx e d (fresh (by decide)) (by decide)).intro.proof

/-- The orbit starts at index zero. The empty-set axiom supplies that
index, and the graph domain supplies its value. -/
def nonempty : Seq [graphLaws] Descent.nonempty := by
  have g : Seq [graphLaws] graphLaws := Seq.top
  have z : Seq [graphLaws] (ex 0 (vacuous 0)) := Seq.ax .empty
  apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
  have n : Seq [vacuous 0,graphLaws] (imp (vacuous 0) inductiveAtZero) :=
    (Seq.mp.liftTree Induction.natBase).inst 0 (by decide)
  have d := g.first.spec.first.weak.mp (n.mp Seq.top)
  apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
  exact Seq.witness 3 (g.second.second.first.spec.second.weak.weak.mp (Seq.witness 0 Seq.top))

def coverage : Seq [graphLaws] Descent.cover := by
  have g : Seq [graphLaws] graphLaws := Seq.top
  apply Seq.gen 3 _ (fresh (by decide))
  apply Seq.intro
  have x : Seq [mem 3 X,graphLaws] (mem 3 X) := Seq.top
  have atIndex := g.second.second.first.spec.first.weak.mp x
  apply Seq.obtainEx atIndex _ (fresh (by decide)) (by decide)
  exact g.second.second.second.second.spec.spec.weak.weak.mp Seq.top

private def entry {Γ : List Formula} (h : Seq Γ (edge Q 5 4)) :
    Seq Γ (ex 0 (edge Q 0 4)) := by
  apply Seq.deny h.weak
  have k : Seq (all 0 (neg (edge Q 0 4))::Γ) (all 0 (neg (edge Q 0 4))) := Seq.top
  exact k.inst 5 (by decide)

/-- If x is an orbit value and x R y, read y at the successor of an
index of x. This proves closure without presupposing a first return. -/
def rightClosed : Seq [graphLaws] Descent.rightClosed := by
  have g : Seq [graphLaws] graphLaws := Seq.top
  apply Seq.gen 3 _ (fresh (by decide))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  let a := conj (mem 3 X) (edge R 3 4)
  have x : Seq [a,graphLaws] a := Seq.top
  have z := g.second.second.first.spec.first.weak.mp x.first
  apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
  let Δ := [edge Q 0 3,a,graphLaws]
  have q : Seq Δ (edge Q 0 3) := Seq.top
  have isNat := g.first.spec.second.weak.weak.mp (Seq.witness 3 q)
  have nxt := (Seq.mp.liftTree successorExists).mp isNat
  apply Seq.obtainEx nxt _ (fresh (by decide)) (by decide)
  have functor := g.second.second.second.first.spec.spec.weak.weak.mp q
  have value := (functor.spec.weak.mp Seq.top).spec.second.mp x.second.weak.weak
  have v : Seq [graphLaws] (iff (mem 4 X) (ex 0 (edge Q 0 4))) :=
    g.second.second.first.inst 4 (by decide)
  exact v.second.weak.weak.weak.mp (entry value)

private def found : Seq [laws] Descent.found := by
  let s := imp Height.presentations (imp Height.interpolation (imp (transitive A)
    (imp Descent.nonempty (imp Descent.cover (imp Descent.rightClosed Descent.found)))))
  have u : Seq [laws] s :=
    Seq.mp.liftTree (Tree.omitBind s s.bound Height.unitFromInterpolation)
  have l : Seq [laws] laws := Seq.top
  have g := l.second.second
  have a := ((u.mp l.first.first).mp l.first.second).mp l.second.first
  have b := a.mp ((Seq.mp.liftTree nonempty.intro.proof).mp g)
  have c := b.mp ((Seq.mp.liftTree coverage.intro.proof).mp g)
  exact c.mp ((Seq.mp.liftTree rightClosed.intro.proof).mp g)

def atSomeIndex := ex 0 (conj (mem 0 A) (atUnit 0))

def hit : Seq [laws] atSomeIndex := by
  have l : Seq [laws] laws := Seq.top
  have g := l.second.second
  have m : Seq [laws] (mem I X) := by
    apply Seq.obtainEx found _ (fresh (by decide)) (by decide)
    have z : Seq [conj (mem 3 X) (eq 3 I),laws] (conj (mem 3 X) (eq 3 I)) := Seq.top
    exact eqMove z.second z.first rfl
  have v : Seq [laws] (iff (mem I X) (ex 0 (atUnit 0))) :=
    g.second.second.first.inst I (by decide)
  apply Seq.obtainEx (v.first.mp m) _ (fresh (by decide)) (by decide)
  have n : Seq [laws] (imp (atUnit 0) inductiveAtZero) := by
    apply Seq.intro
    apply g.first.spec.second.weak.mp
    apply Seq.deny (Seq.top : Seq [atUnit 0,laws] (atUnit 0)).weak
    have r : Seq [all 3 (neg (edge Q 0 3)),atUnit 0,laws] (all 3 (neg (edge Q 0 3))) := Seq.top
    exact r.inst I (by decide)
  exact Seq.witness 0 (Seq.pair (g.second.first.spec.weak.mp (n.weak.mp Seq.top)) Seq.top)

private def least : Tree (imp (transitive A) (imp atSomeIndex firstReturn)) := by
  let p := atUnit 0
  let s := all p.domain (imp (transitive p.domain) (imp p.inhabited p.firstIn))
  have d : Tree s := Tree.omitBind s s.bound
    (transitiveMinimumProof p ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have u : Seq [] s := ⟨d⟩
  exact (u.inst A (by decide)).proof

def derive : Tree (imp laws firstReturn) := by
  have l : Seq [laws] laws := Seq.top
  exact (((Seq.mp.liftTree least).mp l.second.first).mp hit).intro.proof

def closedReturn : Tree (closed (imp laws firstReturn)) := Tree.bindAll derive

/-- The returned index itself belongs to every inductive set. -/
def deriveNatural : Tree (imp laws naturalReturn) := by
  have l : Seq [laws] laws := Seq.top
  have leastHit := (Seq.mp.liftTree derive).mp l
  have d : Seq [earliest,laws] naturalReturn := by
    let Δ := [earliest,laws]
    have m : Seq Δ earliest := Seq.top
    have existsValue : Seq Δ (ex 3 (edge Q 1 3)) := by
      apply Seq.deny m.first.second.weak
      have r : Seq (all 3 (neg (edge Q 1 3))::Δ) (all 3 (neg (edge Q 1 3))) := Seq.top
      exact r.inst I (by decide)
    have n : Seq Δ (iff (inductiveAtZero.change 0 1) (ex 3 (edge Q 1 3))) :=
      l.second.second.first.weak.inst 1 (by decide)
    exact Seq.witness 1 (Seq.pair (n.second.mp existsValue) m)
  exact (Seq.obtainEx leastHit d (fresh (by decide)) (by decide)).intro.proof

end LTF.C.Hilbert.Orbit
