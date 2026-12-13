import LTF.C.Reduction

/-!
# The left-associated powers form a graph in pure ZF

Q stores the (i+1)-st positive power at index i. The column R is only
specified on the carrier. First propagate a unique carrier-valued entry
by induction, then use the domain law to type every occurrence of the
graph, even when the index was supplied without a naturalness guard.
-/
namespace LTF.C.Hilbert.Readout.LeftGraph
open Formula
open Descent (edge R)
open Stage (elt g mul)
open Orbit (Q)

def value (i x : Nat) := conj (elt x)
  (conj (edge Q i x) (all 44 (imp (edge Q i 44) (eq x 44))))
def fiber (i : Nat) := ex 3 (value i 3)
def typed := all 0 (all 3 (imp (edge Q 0 3) (elt 3)))
def single := all 0 (all 3 (all 44 (imp (edge Q 0 3) (imp (edge Q 0 44) (eq 3 44)))))
def next := all 0 (all 3 (imp (edge Q 0 3)
  (all 5 (imp (succAt 0 5) (all 4 (iff (edge Q 5 4) (mul 3 g 4)))))))
def laws := conj (Induction.result (fiber 0)) (conj typed (conj single next))

def input := conj (elt g) (conj Stage.total (conj Stage.origin
  (conj (Stage.column g) Orbit.recurrence)))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def base : Seq [input] (Induction.base (fiber 0)) := by
  change Seq [input] (all 4 (imp (vacuous 4) (fiber 4)))
  have h : Seq [input] input := Seq.top
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  let Γ := [vacuous 4,input]
  have z := h.second.second.first.spec.weak.mp (Seq.top : Seq Γ (vacuous 4))
  have uniq : Seq Γ (all 44 (imp (edge Q 4 44) (eq g 44))) := by
    have u : Seq Γ (imp (edge Q 4 44) (eq 44 g)) := z.second.first.inst 44 (by decide)
    apply Seq.gen 44 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.raa (Seq.ax (.refl g))
    have n : Seq [neg (eq g 44),edge Q 4 44,vacuous 4,input] (neg (eq g 44)) := Seq.top
    exact eqMove (u.weak.mp Seq.top).weak n rfl
  have v : Seq Γ (value 4 g) := Seq.pair h.first.weak (Seq.pair z.first uniq)
  apply Seq.deny v.weak
  have d : Seq (all 3 (neg (value 4 3))::Γ) (all 3 (neg (value 4 3))) := Seq.top
  exact d.inst g (by decide)

private def prod := conj (elt 43) (conj (mul 3 g 43)
  (all 44 (imp (mul 3 g 44) (eq 43 44))))
private def ctx := [value 4 3,succAt 4 5,fiber 4,input]

/-- Instantiate the recurrence after obtaining a carrier-valued
predecessor. No assertion on the other rows of R is needed. -/
private def following : Seq ctx (all 44 (iff (edge Q 5 44) (mul 3 g 44))) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak
  have x : Seq ctx (value 4 3) := Seq.top
  have s : Seq ctx (succAt 4 5) := Seq.top.weak
  have c : Seq ctx (imp (elt 3) (all 43 (iff (edge R 3 43) (mul 3 g 43)))) :=
    h.second.second.second.first.inst 3 (by decide)
  have r : Seq ctx (imp (edge Q 4 3)
      (all 5 (imp (succAt 4 5) (all 4 (iff (edge Q 5 4) (edge R 3 4)))))) :=
    (h.second.second.second.second.inst 4 (by decide)).spec
  have a : Seq ctx (iff (edge Q 5 44) (edge R 3 44)) :=
    ((r.mp x.second.first).spec.mp s).inst 44 (by decide)
  have b : Seq ctx (iff (edge R 3 44) (mul 3 g 44)) :=
    (c.mp x.first).inst 44 (by decide)
  exact Seq.gen 44 (Seq.pair
    (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))) (fresh (by decide))

private def successor : Seq ctx (fiber 5) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak
  have x : Seq ctx (value 4 3) := Seq.top
  have t : Seq ctx (imp (conj (elt 3) (elt g)) (ex 43 prod)) :=
    (h.second.first.inst 3 (by decide)).inst g (by decide)
  apply Seq.obtainEx (t.mp (Seq.pair x.first h.first)) _ (fresh (by decide)) (by decide)
  let Γ := prod::ctx
  have y : Seq Γ prod := Seq.top
  have a : Seq ctx (iff (edge Q 5 43) (mul 3 g 43)) := following.inst 43 (by decide)
  have b : Seq Γ (all 44 (imp (edge Q 5 44) (eq 43 44))) := by
    apply Seq.gen 44 _ (fresh (by decide))
    apply Seq.intro
    exact y.second.second.spec.weak.mp (following.spec.first.weak.weak.mp Seq.top)
  have v : Seq Γ (value 5 43) := Seq.pair y.first
    (Seq.pair (a.second.weak.mp y.second.first) b)
  apply Seq.deny v.weak
  have d : Seq (all 3 (neg (value 5 3))::Γ) (all 3 (neg (value 5 3))) := Seq.top
  exact d.inst 43 (by decide)

private def step : Seq [input] (Induction.step (fiber 0)) := by
  change Seq [input] (all 4 (imp (fiber 4) (all 5 (imp (succAt 4 5) (fiber 5)))))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  exact Seq.obtainEx Seq.top.weak successor (fresh (by decide)) (by decide)

/-- Totality and uniqueness on natural indices already follow without
Orbit.indices and without a return witness. -/
def total : Tree (imp input (Induction.result (fiber 0))) := by
  have p := Induction.proof (fiber 0)
    ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree p).mp base).mp step).intro.proof

private def domain := conj Orbit.indices (Induction.result (fiber 0))
private def args := [edge Q 0 15,domain]

private def atEntry : Seq args (fiber 0) := by
  have h : Seq args domain := Seq.top.weak
  have e : Seq args (edge Q 0 15) := Seq.top
  have d : Seq args (ex 3 (edge Q 0 3)) := by
    apply Seq.deny e.weak
    have n : Seq (all 3 (neg (edge Q 0 3))::args) (all 3 (neg (edge Q 0 3))) := Seq.top
    exact n.inst 15 (by decide)
  exact h.second.spec.mp (h.first.spec.second.mp d)

private def checkEntry : Seq args (conj (elt 15) (all 44 (imp (edge Q 0 44) (eq 15 44)))) := by
  apply Seq.obtainEx atEntry _ (fresh (by decide)) (by decide)
  let Γ := value 0 3::args
  have x : Seq Γ (value 0 3) := Seq.top
  have f : Seq Γ (imp (edge Q 0 15) (eq 3 15)) := x.second.second.inst 15 (by decide)
  exact eqMove (f.mp Seq.top.weak) (Seq.pair x.first x.second.second) (by decide)

private def range : Tree (imp domain (conj typed single)) := by
  have a := Seq.gen 15 checkEntry.intro (fresh (by decide))
  have u : Seq [domain] (imp (edge Q 0 3)
      (conj (elt 3) (all 44 (imp (edge Q 0 44) (eq 3 44))))) := a.inst 3 (by decide)
  have t : Seq [domain] typed := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.gen 3 _ (fresh (by decide))
    exact (u.weak.mp Seq.top).first.intro
  have s : Seq [domain] single := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.gen 44 _ (fresh (by decide))
    exact (u.weak.mp Seq.top).second.spec.intro
  exact (Seq.pair t s).intro.proof

private def equation : Tree (imp input (imp typed next)) := by
  let Γ := [succAt 0 5,edge Q 0 3,typed,input]
  have h : Seq Γ input := Seq.top.weak.weak.weak
  have u : Seq Γ typed := Seq.top.weak.weak
  have e : Seq Γ (edge Q 0 3) := Seq.top.weak
  have a := ((h.second.second.second.second.spec.spec.mp e).spec.mp Seq.top).spec
  have c : Seq Γ (imp (elt 3) (all 43 (iff (edge R 3 43) (mul 3 g 43)))) :=
    h.second.second.second.first.inst 3 (by decide)
  have b : Seq Γ (iff (edge R 3 4) (mul 3 g 4)) :=
    (c.mp (u.spec.spec.mp e)).inst 4 (by decide)
  have d : Seq [typed,input] next := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 4 _ (fresh (by decide))
    exact Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
      (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))
  exact d.intro.intro.proof

def derive : Tree (imp Reduction.data laws) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have c := h.second.first
  have p := h.second.second.second.first
  have d : Seq [Reduction.data] input := Seq.pair c.first.second
    (Seq.pair c.second.first (Seq.pair p.first.second.second
      (Seq.pair p.first.first p.second.second.first)))
  have t := (Seq.mp.liftTree total).mp d
  have r := (Seq.mp.liftTree range).mp (Seq.pair p.second.first t)
  have n := ((Seq.mp.liftTree equation).mp d).mp r.first
  exact (Seq.pair t (Seq.pair r.first (Seq.pair r.second n))).intro.proof

end LTF.C.Hilbert.Readout.LeftGraph
