import LTF.C.Induction
import LTF.Integration.FixedTape

/-! For every natural endpoint y, a member i is natural, and
the successor of i belongs to y+1. The proof uses the guarded
ZF induction tree, with no assumption on the ambient model. -/
namespace LTF.B.FromTape.Iterate
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Statement (inductiveAtZero)

variable {p q r : Formula} {Γ : List Formula}

theorem fresh {i : Nat} {Δ : List Formula}
    (h : Δ.all (fun a => !a.occurs i) = true) : Fresh i Δ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def specialize (i j : Nat) (d : Tree p) (ok : p.allowed i j = true) :
    Tree (p.change i j) := by
  have h : Seq [] (all i p) := ⟨Tree.generalize i d⟩
  exact (h.inst j ok).proof

def choice (d : Seq Γ (imp (neg p) q)) (a : Seq Γ (imp p r))
    (b : Seq Γ (imp q r)) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.weak.mp (d.weak.mp n)) Seq.top

def nat (i : Nat) := inductiveAtZero.change 0 i
def leq (x y : Nat) := imp (neg (mem x y)) (eq x y)

private def boundAt (y : Nat) := all 9 (imp (Formula.succAt 8 9) (leq 9 y))
private def index (y : Nat) := conj (nat 8) (boundAt y)
def below (y : Nat) := all 8 (imp (mem 8 y) (index y))

private def sameSuccessor : Tree (imp (Formula.succAt 4 9) (imp (Formula.succAt 4 5) (eq 9 5))) :=
  specialize 8 9 succUnique (by decide)

def uniqueSuccessor : Tree (imp (Formula.succAt 8 17) (imp (Formula.succAt 8 9) (eq 17 9))) :=
  specialize 5 9 (specialize 4 8 (specialize 8 17 succUnique (by decide))
    (by decide)) (by decide)

private def advance : Tree (imp (Formula.succAt 4 5) (imp (boundAt 4) (boundAt 5))) := by
  let Δ := [boundAt 4,Formula.succAt 4 5]
  have b : Seq Δ (boundAt 4) := Seq.top
  have s : Seq Δ (Formula.succAt 4 5) := Seq.top.weak
  have t : Seq Δ (iff (mem 9 5) (leq 9 4)) := s.inst 9 (by decide)
  have m : Seq (Formula.succAt 8 9::Δ) (mem 9 5) := t.second.weak.mp (b.spec.weak.mp Seq.top)
  have l : Seq (Formula.succAt 8 9::Δ) (leq 9 5) := Seq.intro (Seq.boom m.weak Seq.top)
  exact (Seq.gen 9 l.intro (fresh (by decide))).intro.intro.proof

private def last : Tree (imp (nat 4) (imp (Formula.succAt 4 5) (imp (eq 8 4) (index 5)))) := by
  let Δ := [eq 8 4,Formula.succAt 4 5,nat 4]
  have e : Seq Δ (eq 8 4) := Seq.top
  have s : Seq Δ (Formula.succAt 4 5) := Seq.top.weak
  have n : Seq Δ (nat 4) := Seq.top.weak.weak
  have notN : Seq (neg (nat 8)::Δ) (neg (nat 8)) := Seq.top
  have u : Seq Δ (nat 8) := Seq.raa n.weak (eqMove e.weak notN (by decide))
  have t : Seq (Formula.succAt 8 9::Δ) (Formula.succAt 8 9) := Seq.top
  have r : Seq (Formula.succAt 8 9::Δ) (Formula.succAt 4 9) := eqMove e.weak t (by decide)
  have z := ((Seq.mp.liftTree sameSuccessor).mp r).mp s.weak
  have b : Seq (Formula.succAt 8 9::Δ) (leq 9 5) := z.weak.intro
  exact (u.pair (Seq.gen 9 b.intro (fresh (by decide)))).intro.intro.intro.proof

private def base : Tree (Induction.base (below 0)) := by
  change Tree (all 4 (imp (vacuous 4) (below 4)))
  have h : Seq [vacuous 4] (vacuous 4) := Seq.top
  have n : Seq [vacuous 4] (neg (mem 8 4)) := h.inst 8 (by decide)
  have k : Seq [mem 8 4,vacuous 4] (index 4) := Seq.boom Seq.top n.weak
  exact Tree.generalize 4 (Seq.gen 8 k.intro (fresh (by decide))).intro.proof

private def step : Tree (Induction.onNaturals (below 0)) := by
  change Tree (all 4 (imp (nat 4) (imp (below 4)
    (all 5 (imp (Formula.succAt 4 5) (below 5))))))
  let Δ := [mem 8 5,Formula.succAt 4 5,below 4,nat 4]
  have m : Seq Δ (mem 8 5) := Seq.top
  have s : Seq Δ (Formula.succAt 4 5) := Seq.top.weak
  have h : Seq Δ (below 4) := Seq.top.weak.weak
  have n : Seq Δ (nat 4) := Seq.top.weak.weak.weak
  have t : Seq Δ (iff (mem 8 5) (leq 8 4)) := s.inst 8 (by decide)
  have ih : Seq (mem 8 4::Δ) (index 4) := h.spec.weak.mp Seq.top
  have l := ih.first.pair (((Seq.mp.liftTree advance).mp s.weak).mp ih.second)
  have r := ((Seq.mp.liftTree last).mp n).mp s
  have k := choice (t.first.mp m) l.intro r
  have b := Seq.gen 8 k.intro (fresh (by decide))
  have a := Seq.gen 5 b.intro (fresh (by decide))
  exact Tree.generalize 4 a.intro.intro.proof

def memberBound : Tree (Induction.result (below 0)) :=
  let h : Induction.Clear (below 0) :=
    ⟨by decide,by decide,by decide,by decide⟩
  Tree.mp (Tree.mp (Induction.guardedProof _ h) base) step

def interval (i : Nat) := mem i 1

def indices : Tree (imp (nat 0) (imp (Formula.succAt 0 1) (imp (mem 8 0)
    (imp (Formula.succAt 8 9) (conj (interval 8) (interval 9)))))) := by
  let Δ := [Formula.succAt 8 9,mem 8 0,Formula.succAt 0 1,nat 0]
  have s : Seq Δ (Formula.succAt 8 9) := Seq.top
  have m : Seq Δ (mem 8 0) := Seq.top.weak
  have t : Seq Δ (Formula.succAt 0 1) := Seq.top.weak.weak
  have n : Seq Δ (nat 0) := Seq.top.weak.weak.weak
  have k : Seq Δ (all 0 (imp (nat 0) (below 0))) := Seq.mp.liftTree memberBound
  have a : Seq Δ (iff (interval 8) (leq 8 0)) := t.inst 8 (by decide)
  have b : Seq Δ (iff (interval 9) (leq 9 0)) := t.inst 9 (by decide)
  have l : Seq Δ (leq 8 0) := Seq.intro (Seq.boom m.weak Seq.top)
  have r := (((k.spec.mp n).spec.mp m).second.spec).mp s
  exact ((a.second.mp l).pair (b.second.mp r)).intro.intro.intro.intro.proof

#check memberBound
#check indices
#print axioms memberBound
#print axioms indices

end LTF.B.FromTape.Iterate
