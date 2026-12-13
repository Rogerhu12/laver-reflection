import LTF.C.Reduction

/-!
# A nontrivial kernel for each nonidentity left translation

Inside any set closed under squaring, a nonunit x annihilates a nonunit.
Indeed, if no such point exists, the nonunits u satisfying x*u = u*u
form a nonempty set containing x and closed under u ↦ u*u. Separation
of its complement and HeightInduction rule this out. The orbit instance
only needs its multiplication closure, with no assumption on its size.
-/
namespace LTF.C.Hilbert.Readout.Kill
open Formula
open Stage (mul elt)
open Descent (I edge)
open Orbit (Q)

def laws := conj (elt I) (conj Stage.total (conj Stage.ld HeightInduction.inductionOnSets))
def squareClosed (s : Nat) := all 3 (all 4 (imp (mem 3 s)
  (imp (mul 3 3 4) (imp (elt 4) (mem 4 s)))))
def killed (u : Nat) := conj (elt u) (conj (neg (eq u I)) (mul 60 u I))
def inSet (s : Nat) := all 60 (imp (elt 60) (imp (neg (eq 60 I))
  (imp (mem 60 s) (ex 61 (conj (mem 61 s) (killed 61))))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def law (u : Nat) := all 47 (imp (mul 60 u 47) (mul u u 47))
private def cell (a : Nat) := conj (elt 43) (conj (mul a 3 43)
  (all 44 (imp (mul a 3 44) (eq 43 44))))
private def args := conj (elt 60) (elt 3)
private def equality := imp args (imp (law 3) (imp (mul 3 3 4) (mul 60 3 4)))

/-- The one-way inclusion of graph rows suffices when the square is
supplied by the induction hypothesis. -/
private def converse : Tree (imp Stage.total equality) := by
  let Γ := [mul 3 3 4,law 3,args,Stage.total]
  have t : Seq Γ Stage.total := Seq.top.weak.weak.weak
  have a : Seq Γ args := Seq.top.weak.weak
  have h : Seq Γ (law 3) := Seq.top.weak
  have unique : Seq Γ (all 43 (imp (mul 3 3 43) (eq 43 4))) := by
    have b : Seq Γ (imp (conj (elt 3) (elt 3)) (ex 43 (cell 3))) :=
      (t.inst 3 (by decide)).inst 3 (by decide)
    have d : Seq Γ (ex 43 (cell 3)) := b.mp (Seq.pair a.second a.second)
    have p : Seq (cell 3::Γ) (cell 3) := Seq.top
    have e : Seq (cell 3::Γ) (imp (mul 3 3 4) (eq 43 4)) :=
      p.second.second.inst 4 (by decide)
    have step : Seq (cell 3::Γ) (all 44 (imp (mul 3 3 44) (eq 44 4))) := by
      apply Seq.gen 44 _ (fresh (by decide))
      apply Seq.intro
      exact eqMove (p.second.second.spec.weak.mp Seq.top) (e.mp Seq.top.weak).weak rfl
    have f : Seq Γ (all 44 (imp (mul 3 3 44) (eq 44 4))) :=
      Seq.obtainEx d step (fresh (by decide)) (by decide)
    exact Seq.gen 43 (f.inst 43 (by decide)) (fresh (by decide))
  have b : Seq Γ (imp args (ex 43 (cell 60))) :=
    (t.inst 60 (by decide)).inst 3 (by decide)
  have d : Seq Γ (mul 60 3 4) := by
    apply Seq.obtainEx (b.mp a) _ (fresh (by decide)) (by decide)
    have p : Seq (cell 60::Γ) (cell 60) := Seq.top
    have r : Seq Γ (imp (mul 60 3 43) (mul 3 3 43)) := h.inst 43 (by decide)
    exact eqMove (unique.spec.weak.mp (r.weak.mp p.second.first)) p.second.first (by decide)
  exact d.intro.intro.intro.intro.proof

private def advance : Tree (imp Stage.ld (imp args
    (imp (mul 60 3 4) (imp (mul 3 3 4) (law 4))))) := by
  let Γ := [mul 3 3 4,mul 60 3 4,args,Stage.ld]
  have h : Seq Γ Stage.ld := Seq.top.weak.weak.weak
  have a : Seq Γ args := Seq.top.weak.weak
  have b : Seq Γ (mul 60 3 4) := Seq.top.weak
  have d : Seq Γ (imp (conj (elt 60) (conj (elt 3) (elt 3)))
      (all 44 (all 45 (all 46 (imp (conj (mul 60 3 44)
        (conj (mul 60 3 45) (mul 3 3 46)))
        (all 47 (imp (mul 60 46 47) (mul 44 45 47)))))))) :=
    ((h.inst 60 (by decide)).inst 3 (by decide)).inst 3 (by decide)
  have e := d.mp (Seq.pair a.first (Seq.pair a.second a.second))
  have m : Seq Γ (imp (conj (mul 60 3 4) (conj (mul 60 3 4) (mul 3 3 4))) (law 4)) :=
    ((e.inst 4 (by decide)).inst 4 (by decide)).inst 4 (by decide)
  exact (m.mp (Seq.pair b (Seq.pair b Seq.top))).intro.intro.intro.intro.proof

private def inBad (u : Nat) := conj (mem u 62) (conj (neg (eq u I)) (law u))
private def good := (neg (inBad 0)).subset
private def cut := all 0 (iff (mem 0 good) (conj (elt 0) (neg (inBad 0))))

private def separateBad : Tree (ex good cut) := by
  let p := neg (inBad 0)
  let s := all p.domain (ex p.subset p.defining)
  have d : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (d.inst Stage.carrier (by decide)).proof

private def value := conj (mul 3 41 4) (conj (elt 4) (mem 4 good))
private def successors := all 41 (imp (elt 41) (ex 4 value))
private def step := all 3 (imp (elt 3) (imp successors (mem 3 good)))
private def full := all 3 (imp (elt 3) (mem 3 good))
private def failed := all 61 (neg (conj (mem 61 62) (killed 61)))
private def ctx := [failed,cut,mem 60 62,neg (eq 60 I),elt 60,squareClosed 62,laws]
private def atSquare := conj (mul 3 3 4) (conj (elt 4) (mem 4 good))
private def next := inBad 3::atSquare::successors::elt 3::ctx

private def badSquare : Seq next (inBad 4) := by
  have s : Seq next atSquare := Seq.top.weak
  have u : Seq next (inBad 3) := Seq.top
  have w : Seq next (elt 3) := Seq.top.weak.weak.weak
  have n : Seq ctx failed := Seq.top
  have x : Seq ctx (elt 60) := Seq.top.weak.weak.weak.weak
  have c : Seq ctx (squareClosed 62) := Seq.top.weak.weak.weak.weak.weak
  have h : Seq ctx laws := Seq.top.weak.weak.weak.weak.weak.weak
  have a : Seq next args := Seq.pair x.weak.weak.weak.weak w
  have b : Seq next (mem 4 62) :=
    ((c.spec.spec.weak.weak.weak.weak.mp u.first).mp s.first).mp s.second.first
  have v : Seq next (mul 60 3 4) :=
    ((((Seq.mp.liftTree converse).mp h.second.first).weak.weak.weak.weak.mp a).mp
      u.second.second).mp s.first
  have z : Seq next (neg (eq 4 I)) := by
    have f : Seq ctx (neg (conj (mem 3 62) (killed 3))) := n.inst 3 (by decide)
    have m : Seq (eq 4 I::next) (mul 60 3 I) := eqMove Seq.top v.weak (by decide)
    exact Seq.deny (Seq.pair u.first.weak (Seq.pair w.weak (Seq.pair u.second.first.weak m)))
      f.weak.weak.weak.weak.weak
  have p := (Seq.mp.liftTree advance).mp h.second.second.first
  exact Seq.pair b (Seq.pair z (((p.weak.weak.weak.weak.mp a).mp v).mp s.first))

private def closedStep : Seq ctx step := by
  have d : Seq ctx cut := Seq.top.weak
  have a : Seq ctx (iff (mem 3 good) (conj (elt 3) (neg (inBad 3)))) :=
    d.inst 3 (by decide)
  have b : Seq ctx (iff (mem 4 good) (conj (elt 4) (neg (inBad 4)))) :=
    d.inst 4 (by decide)
  apply Seq.gen 3 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  let Γ := successors::elt 3::ctx
  have x : Seq Γ (elt 3) := Seq.top.weak
  have f : Seq Γ successors := Seq.top
  have z : Seq Γ (imp (elt 3) (ex 4 atSquare)) := f.inst 3 (by decide)
  apply a.second.weak.weak.mp
  apply Seq.pair x
  apply Seq.obtainEx (z.mp x) _ (fresh (by decide)) (by decide)
  have s : Seq next atSquare := Seq.top.weak
  exact Seq.deny badSquare (b.first.weak.weak.weak.weak.mp s.second.second).second

private def allIn : Seq ctx full := by
  have d : Seq ctx cut := Seq.top.weak
  have h : Seq ctx laws := Seq.top.weak.weak.weak.weak.weak.weak
  have a : Seq ctx (iff (mem I good) (conj (elt I) (neg (inBad I)))) :=
    d.inst I (by decide)
  have e := a.second.mp (Seq.pair h.first (Seq.deny (Seq.ax (.refl I)) Seq.top.second.first))
  have f : Seq ctx (imp (mem I good) (imp step full)) :=
    h.second.second.second.inst good (by decide)
  exact (f.mp e).mp closedStep

private def initial : Seq ctx (inBad 60) := by
  have m : Seq ctx (mem 60 62) := Seq.top.weak.weak
  have n : Seq ctx (neg (eq 60 I)) := Seq.top.weak.weak.weak
  exact Seq.pair m (Seq.pair n (Seq.gen 47 (Seq.self _) (fresh (by decide))))

/-- A subset of the carrier only needs closure under squaring. -/
def inSquareClosed : Tree (imp laws (all 62 (imp (squareClosed 62) (inSet 62)))) := by
  have x : Seq ctx (elt 60) := Seq.top.weak.weak.weak.weak
  have d : Seq ctx cut := Seq.top.weak
  have a : Seq ctx (iff (mem 60 good) (conj (elt 60) (neg (inBad 60)))) :=
    d.inst 60 (by decide)
  have f : Seq ctx (imp (elt 60) (mem 60 good)) := allIn.inst 60 (by decide)
  have z : Seq [squareClosed 62,laws] (inSet 62) := by
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.intro
    apply Seq.obtainEx (Seq.mp.liftTree separateBad) _ (fresh (by decide)) (by decide)
    exact Seq.deny initial (a.first.mp (f.mp x)).second
  exact (Seq.gen 62 z.intro (fresh (by decide))).intro.proof

private def general : Tree (imp Reduction.data (all 62 (imp (squareClosed 62) (inSet 62)))) := by
  have d : Seq [Reduction.data] Reduction.data := Seq.top
  have t := d.second.first
  have h : Seq [Reduction.data] laws := Seq.pair t.first.first
    (Seq.pair t.second.first (Seq.pair t.second.second.second d.second.second.first))
  exact ((Seq.mp.liftTree inSquareClosed).mp h).intro.proof

def result := all 60 (imp (elt 60) (imp (neg (eq 60 I)) (ex 61 (killed 61))))

def derive : Tree (imp Reduction.data result) := by
  have g : Seq [Reduction.data] (imp (squareClosed Stage.carrier) (inSet Stage.carrier)) :=
    ((Seq.mp.liftTree general).mp Seq.top).inst Stage.carrier (by decide)
  have t : Seq [Reduction.data] (squareClosed Stage.carrier) := by
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.gen 4 _ (fresh (by decide))
    exact Seq.top.intro.intro.intro
  have z : Seq [Reduction.data] result := by
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    let Γ := [neg (eq 60 I),elt 60,Reduction.data]
    have u : Seq Γ (elt 60) := Seq.top.weak
    have a := (((g.mp t).spec.weak.weak.mp u).mp Seq.top).mp u
    exact Seq.obtainEx a (Seq.witness 61 Seq.top.second) (fresh (by decide)) (by decide)
  exact z.intro.proof

def hit (x : Nat) := ex 13 (edge Q 13 x)
def closed := all 41 (all 42 (all 43 (imp (hit 41) (imp (hit 42)
  (imp (mul 41 42 43) (hit 43))))))
def orbitResult := all 60 (imp (elt 60) (imp (neg (eq 60 I))
  (imp (hit 60) (ex 61 (conj (hit 61) (killed 61))))))

private def points := (hit 0).subset
private def restriction := all 0 (iff (mem 0 points) (conj (elt 0) (hit 0)))

private def separateOrbit : Tree (ex points restriction) := by
  let p := hit 0
  let s := all p.domain (ex p.subset p.defining)
  have d : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (d.inst Stage.carrier (by decide)).proof

private def closedOrbit : Seq [restriction,closed] (squareClosed points) := by
  have h : Seq [restriction,closed] closed := Seq.top.weak
  have d : Seq [restriction,closed] restriction := Seq.top
  have a : Seq [restriction,closed] (iff (mem 3 points) (conj (elt 3) (hit 3))) :=
    d.inst 3 (by decide)
  have b : Seq [restriction,closed] (iff (mem 4 points) (conj (elt 4) (hit 4))) :=
    d.inst 4 (by decide)
  have f : Seq [restriction,closed] (imp (hit 3) (imp (hit 3) (imp (mul 3 3 4) (hit 4)))) :=
    ((h.inst 3 (by decide)).inst 3 (by decide)).inst 4 (by decide)
  apply Seq.gen 3 _ (fresh (by decide))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  have x := (a.first.weak.mp (Seq.top : Seq [mem 3 points,restriction,closed] (mem 3 points))).second
  apply Seq.intro
  apply Seq.intro
  exact b.second.weak.weak.weak.mp (Seq.pair Seq.top (((f.weak.mp x).mp x).weak.weak.mp Seq.top.weak))

/-- The entire orbit can serve as the square-closed set. The formula
for its closure is shared with OrbitClosure, even without any uniqueness
conditions on the indexing graph. -/
def orbit : Tree (imp Reduction.data (imp closed orbitResult)) := by
  let Γ := [restriction,closed,Reduction.data]
  have d : Seq Γ restriction := Seq.top
  have s : Seq Γ (squareClosed points) :=
    ((Seq.mp.liftTree closedOrbit.intro.intro.proof).mp Seq.top.weak).mp d
  have f : Seq Γ (imp (squareClosed points) (inSet points)) :=
    ((Seq.mp.liftTree general).mp Seq.top.weak.weak).inst points (by decide)
  have a : Seq Γ (iff (mem 60 points) (conj (elt 60) (hit 60))) := d.inst 60 (by decide)
  have b : Seq Γ (iff (mem 61 points) (conj (elt 61) (hit 61))) := d.inst 61 (by decide)
  have z : Seq [closed,Reduction.data] orbitResult := by
    apply Seq.obtainEx (Seq.mp.liftTree separateOrbit) _ (fresh (by decide)) (by decide)
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.intro
    let Δ := hit 60::neg (eq 60 I)::elt 60::Γ
    have x : Seq Δ (elt 60) := Seq.top.weak.weak
    have p : Seq Δ (mem 60 points) := a.second.weak.weak.weak.mp (Seq.pair x Seq.top)
    have m := (((f.mp s).spec.weak.weak.weak.mp x).mp Seq.top.weak).mp p
    apply Seq.obtainEx m _ (fresh (by decide)) (by decide)
    have y : Seq (conj (mem 61 points) (killed 61)::Δ) (conj (mem 61 points) (killed 61)) := Seq.top
    exact Seq.witness 61 (Seq.pair (b.first.weak.weak.weak.weak.mp y.first).second y.second)
  exact z.intro.intro.proof

end LTF.C.Hilbert.Readout.Kill
