import LTF.B.FromTape.IterateIndices

/-! Downward closure for the initial segment used by a recursion.
A second induction proves transitivity of each natural. This is the
direction needed when proving an invariant about the entire graph. -/
namespace LTF.B.FromTape.Iterate
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula

def inclusion (x y : Nat) := all 9 (imp (mem 9 x) (mem 9 y))
def transitive (y : Nat) := all 8 (imp (mem 8 y) (inclusion 8 y))

private def base : Tree (Induction.base (transitive 0)) := by
  have h : Seq [vacuous 4] (vacuous 4) := Seq.top
  have n : Seq [vacuous 4] (neg (mem 8 4)) := h.inst 8 (by decide)
  have k : Seq [mem 8 4,vacuous 4] (inclusion 8 4) := Seq.boom Seq.top n.weak
  exact Tree.generalize 4 (Seq.gen 8 k.intro (fresh (by decide))).intro.proof

private def enlarge : Tree (imp (Formula.succAt 4 5) (inclusion 4 5)) := by
  have s : Seq [Formula.succAt 4 5] (Formula.succAt 4 5) := Seq.top
  have t : Seq [Formula.succAt 4 5] (iff (mem 9 5) (leq 9 4)) := s.inst 9 (by decide)
  have u : Seq [mem 9 4,Formula.succAt 4 5] (leq 9 4) := Seq.intro (Seq.boom Seq.top.weak Seq.top)
  exact (Seq.gen 9 (t.second.weak.mp u).intro (fresh (by decide))).intro.proof

private def compose : Tree (imp (inclusion 4 5) (imp (inclusion 8 4) (inclusion 8 5))) := by
  let Δ := [inclusion 8 4,inclusion 4 5]
  have a : Seq Δ (inclusion 8 4) := Seq.top
  have b : Seq Δ (inclusion 4 5) := Seq.top.weak
  have k := b.spec.weak.mp (a.spec.weak.mp Seq.top)
  exact (Seq.gen 9 k.intro (fresh (by decide))).intro.intro.proof

private def step : Tree (Induction.step (transitive 0)) := by
  let Δ := [mem 8 5,Formula.succAt 4 5,transitive 4]
  have m : Seq Δ (mem 8 5) := Seq.top
  have s : Seq Δ (Formula.succAt 4 5) := Seq.top.weak
  have h : Seq Δ (transitive 4) := Seq.top.weak.weak
  have t : Seq Δ (iff (mem 8 5) (leq 8 4)) := s.inst 8 (by decide)
  have u := (Seq.mp.liftTree enlarge).mp s
  have l := ((Seq.mp.liftTree compose).mp u).weak.mp (h.spec.weak.mp Seq.top)
  have e : Seq (neg (inclusion 8 5)::eq 8 4::Δ) (eq 8 4) := Seq.top.weak
  have z : Seq (neg (inclusion 8 5)::eq 8 4::Δ) (neg (inclusion 8 5)) := Seq.top
  have r : Seq (eq 8 4::Δ) (inclusion 8 5) :=
    Seq.raa u.weak.weak (eqMove e z (by decide))
  have k := choice (t.first.mp m) l.intro r.intro
  have b := Seq.gen 8 k.intro (fresh (by decide))
  exact Tree.generalize 4 (Seq.gen 5 b.intro (fresh (by decide))).intro.proof

def naturalTransitive : Tree (Induction.result (transitive 0)) :=
  let h : Induction.Clear (transitive 0) :=
    ⟨by decide,by decide,by decide,by decide⟩
  Tree.mp (Tree.mp (Induction.unrestricted _ h) base) step

def previousIndex : Tree (imp (nat 20) (imp (Formula.succAt 20 1)
    (imp (Formula.succAt 4 5) (imp (interval 5) (conj (mem 4 20) (interval 4)))))) := by
  let Δ := [interval 5,Formula.succAt 4 5,Formula.succAt 20 1,nat 20]
  have m : Seq Δ (interval 5) := Seq.top
  have a : Seq Δ (Formula.succAt 4 5) := Seq.top.weak
  have s : Seq Δ (Formula.succAt 20 1) := Seq.top.weak.weak
  have n : Seq Δ (nat 20) := Seq.top.weak.weak.weak
  have t : Seq Δ (Induction.result (transitive 0)) := Seq.mp.liftTree naturalTransitive
  have u : Seq Δ (transitive 20) := (t.inst 20 (by decide)).mp n
  have l : Seq Δ (imp (mem 5 20) (inclusion 5 20)) := u.inst 5 (by decide)
  have r : Seq Δ (iff (mem 4 5) (leq 4 4)) := a.inst 4 (by decide)
  have w : Seq Δ (mem 4 5) := r.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have d : Seq Δ (iff (interval 5) (leq 5 20)) := s.inst 5 (by decide)
  have p : Seq (mem 5 20::Δ) (mem 4 20) := ((l.weak.mp Seq.top).inst 4 (by decide)).mp w.weak
  have e : Seq (eq 5 20::Δ) (eq 5 20) := Seq.top
  have q : Seq (eq 5 20::Δ) (mem 4 20) := eqMove e w.weak rfl
  have k := choice (d.first.mp m) p.intro q.intro
  have c : Seq Δ (iff (interval 4) (leq 4 20)) := s.inst 4 (by decide)
  have v := c.second.mp (Seq.intro (Seq.boom k.weak Seq.top))
  exact (k.pair v).intro.intro.intro.intro.proof

def intervalNatural : Tree (imp (nat 0) (imp (Formula.succAt 0 1)
    (all 9 (imp (interval 9) (nat 9))))) := by
  let Δ := [Formula.succAt 0 1,nat 0]
  have s : Seq Δ (Formula.succAt 0 1) := Seq.top
  have n : Seq Δ (nat 0) := Seq.top.weak
  have a : Seq Δ (Induction.step LTF.C.Statement.inductiveAtZero) :=
    Seq.mp.liftTree Induction.natStep
  have z : Seq Δ (nat 1) := (((a.inst 0 (by decide)).mp n).inst 1 (by decide)).mp s
  have b : Seq Δ (Induction.result (below 0)) := Seq.mp.liftTree memberBound
  have y : Seq Δ (below 1) := (b.inst 1 (by decide)).mp z
  have v : Seq (interval 8::Δ) (nat 8) := (y.spec.weak.mp Seq.top).first
  have u := Seq.gen 8 v.intro (fresh (by decide))
  exact (Seq.gen 9 (u.inst 9 (by decide)) (fresh (by decide))).intro.intro.proof

#print axioms naturalTransitive
#print axioms previousIndex
#print axioms intervalNatural

end LTF.B.FromTape.Iterate
