import LTF.C.Right

/-! No segment containing a moved ordinal can be closed under the
embedding if the critical sequence reaches outside the segment.
The index of the last term is quantified in the set language. -/
namespace LTF.C.Hilbert.Cut
open Formula
open Descent (edge)
open Right (U F γ)

def first := 50
def D := 20
def initial := all 4 (imp (vacuous 4) (all 16 (imp (edge U 4 16) (eq 16 first))))
def fixes := all 13 (imp (mem 13 first) (edge F 13 13))
def compare := imp (neg (mem 13 first)) (imp (neg (eq 13 first)) (mem first 13))
def moved := conj (mem 13 D) (neg (edge F 13 13))
def meets := ex 13 (conj moved compare)
def closedUnder := all 14 (all 16 (imp (conj (mem 14 D) (edge F 14 16)) (mem 16 D)))
def test (i : Nat) := all 16 (imp (edge U i 16) (mem 16 D))
def endTerm := ex 0 (conj Statement.inductiveAtZero (edge U 0 γ))
def leaves := conj endTerm (neg (mem γ D))
def localGraph := conj initial (conj Right.points (conj fixes (transitive D)))
def out := ex 14 (ex 16 (conj (mem 14 D)
  (conj (edge F 14 16) (neg (mem 16 D)))))
def conclusion := imp localGraph (imp meets (imp leaves out))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

private def start : Tree (imp localGraph (imp meets (mem first D))) := by
  have h : Seq [meets,localGraph] meets := Seq.top
  have a : Seq [meets,localGraph] (mem first D) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    let Γ := [neg (mem first D),conj moved compare,meets,localGraph]
    have s : Seq Γ localGraph := Seq.top.weak.weak.weak
    have m : Seq Γ (conj moved compare) := Seq.top.weak
    have n : Seq Γ (neg (mem first D)) := Seq.top
    have p : Seq Γ (neg (mem 13 first)) :=
      Seq.deny (s.second.second.first.spec.weak.mp Seq.top) m.first.second.weak
    have q : Seq Γ (neg (eq 13 first)) := by
      apply Seq.deny _ n.weak
      have e : Seq (eq 13 first::Γ) (eq 13 first) := Seq.top
      exact eqMove e m.first.first.weak (by decide)
    have t := (m.second.mp p).mp q
    have x : Seq Γ (imp (mem 13 D) (all 2 (imp (mem 2 13) (mem 2 D)))) :=
      s.second.second.second.inst 13 (by decide)
    have y : Seq Γ (imp (mem first 13) (mem first D)) :=
      (x.mp m.first.first).inst first (by decide)
    exact Seq.raa (y.mp t) n
  exact a.intro.intro.proof

private def ctx := [closedUnder,mem first D,localGraph]
private def base : Seq ctx (Induction.base (test 0)) := by
  change Seq ctx (all 4 (imp (vacuous 4) (test 4)))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  let Γ := edge U 4 16::vacuous 4::ctx
  have s : Seq ctx localGraph := Seq.top.weak.weak
  have e : Seq Γ (eq 16 first) :=
    (s.first.spec.weak.mp Seq.top).spec.weak.mp Seq.top
  have m : Seq Γ (mem first D) := Seq.top.weak.weak.weak
  apply Seq.raa m.weak
  have n : Seq (neg (mem 16 D)::Γ) (neg (mem 16 D)) := Seq.top
  exact eqMove e.weak n (by decide)

private def step : Seq ctx (Induction.step (test 0)) := by
  change Seq ctx (all 4 (imp (test 4) (all 5 (imp (succAt 4 5) (test 5)))))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  let Γ := edge U 5 16::succAt 4 5::test 4::ctx
  have h : Seq ctx localGraph := Seq.top.weak.weak
  have d : Seq Γ (ex 14 Right.prevPoint) :=
    (h.second.first.spec.spec.weak.weak.mp Seq.top).spec.weak.mp Seq.top
  apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
  have a : Seq (Right.prevPoint::Γ) Right.prevPoint := Seq.top
  have t : Seq Γ (test 4) := Seq.top.weak.weak
  have prior : Seq Γ (imp (edge U 4 14) (mem 14 D)) := t.inst 14 (by decide)
  have c : Seq Γ closedUnder := Seq.top.weak.weak.weak
  exact c.spec.spec.weak.mp (Seq.pair (prior.weak.mp a.first) a.second)

private def run : Tree (imp localGraph (imp (mem first D)
    (imp closedUnder (Induction.result (test 0))))) := by
  have h := Induction.proof (test 0) ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree h).mp base).mp step).intro.intro.intro.proof

private def close : Seq [neg out] closedUnder := by
  apply Seq.gen 14 _ (fresh (by decide))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  let Δ := [neg (mem 16 D),conj (mem 14 D) (edge F 14 16),neg out]
  have m : Seq Δ (conj (mem 14 D) (edge F 14 16)) := Seq.top.weak
  have bad : Seq Δ out := Seq.witness 14
    (Seq.witness 16 (Seq.pair m.first (Seq.pair m.second Seq.top)))
  exact Seq.raa bad Seq.top.weak.weak

def cross : Tree conclusion := by
  let Γ := [neg out,leaves,meets,localGraph]
  have n : Seq Γ (neg out) := Seq.top
  have l : Seq Γ leaves := Seq.top.weak
  have s : Seq Γ localGraph := Seq.top.weak.weak.weak
  have init := ((Seq.mp.liftTree start).mp s).mp Seq.top.weak.weak
  have c := (Seq.mp.liftTree close.intro.proof).mp n
  have t := (((Seq.mp.liftTree run).mp s).mp init).mp c
  have done : Seq Γ (mem γ D) := by
    apply Seq.obtainEx l.first _ (fresh (by decide)) (by decide)
    have a : Seq (conj Statement.inductiveAtZero (edge U 0 γ)::Γ)
        (conj Statement.inductiveAtZero (edge U 0 γ)) := Seq.top
    have z : Seq (conj Statement.inductiveAtZero (edge U 0 γ)::Γ)
        (imp (edge U 0 γ) (mem γ D)) := (t.spec.weak.mp a.first).inst γ (by decide)
    exact z.mp a.second
  exact (Seq.raa done l.second).intro.intro.intro.proof

def escape : Tree conclusion.closed := Tree.bindAll cross

end LTF.C.Hilbert.Cut
