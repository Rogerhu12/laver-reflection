import LTF.C.Return
import LTF.C.MemberTest

/-! A finite but arbitrary number of independent assignment coordinates.
    The first context fixes a zero. Each following context supplies its
    successor. The names are proof variables only. The natural index
    object, its members, and their inequalities are all derived inside
    the pure calculus. -/
namespace LTF.UG3.Slots
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
set_option maxRecDepth 8192

def name (i : Nat) := i + 80
def natural (x : Nat) := Statement.inductiveAtZero.change 0 x
def stages : Nat → List Formula
  | 0 => [vacuous (name 0)]
  | n+1 => succAt (name n) (name (n+1)) :: stages n

private theorem low (n : Nat) : 8 ≤ name n := by unfold name; omega

private theorem absent {i n : Nat} (h : n < i) : Fresh (name i) (stages n) := by
  induction n with
  | zero =>
    have e : name 0 ≠ name i := by unfold name; omega
    have f : 7 ≠ name i := by unfold name; omega
    simp [Fresh,stages,vacuous,occurs,e.symm,f.symm]
  | succ n ih =>
    have e : name n ≠ name i := by unfold name; omega
    have f : name (n+1) ≠ name i := by unfold name; omega
    have g : 7 ≠ name i := by unfold name; omega
    exact (ih (by omega)).cons (by simp [succAt,iff,conj,occurs,e.symm,f.symm,g.symm])

private theorem highAllowed (p : Formula) {x y : Nat} (h : p.bound ≤ y) :
    p.allowed x y = true := by
  induction p with
  | eq | mem => rfl
  | neg p ih => exact ih h
  | imp p q hp hq =>
    simp only [bound] at h
    exact Bool.and_eq_true_iff.mpr ⟨hp (by omega),hq (by omega)⟩
  | all z p ih =>
    simp only [bound] at h
    have e : z ≠ y := by omega
    simp [allowed,e,ih (by omega)]

def typed (n : Nat) : Seq (stages n) (natural (name n)) := by
  induction n with
  | zero =>
    have t : Seq (stages 0) (imp (vacuous (name 0)) (natural (name 0))) :=
      (Seq.mp.liftTree Induction.natBase).inst (name 0) (by decide)
    exact t.mp Seq.top
  | succ n ih =>
    let Γ := stages (n+1)
    have s : Seq Γ (succAt (name n) (name (n+1))) := Seq.top
    have t : Seq Γ (imp (natural (name n)) (all 5
        (imp (succAt (name n) 5) (natural 5)))) :=
      (Seq.mp.liftTree Induction.natStep).inst (name n)
        (highAllowed _ (Nat.le_trans (by decide) (low n)))
    have d : Seq Γ (imp (succAt (name n) (name (n+1))) (natural (name (n+1)))) := by
      have b : (imp (succAt (name n) 5) (natural 5)).allowed 5 (name (n+1)) = true := by
        have g : 7 ≠ name (n+1) := by unfold name; omega
        have a : (natural 5).allowed 5 (name (n+1)) = true :=
          highAllowed _ (Nat.le_trans (by decide) (low (n+1)))
        simp [succAt,iff,conj,allowed,g,a]
      have w := (t.mp ih.weak).inst (name (n+1)) b
      have f : name n ≠ 5 := by unfold name; omega
      change Seq Γ (imp (succAt (if name n = 5 then name (n+1) else name n) (name (n+1)))
        (natural (name (n+1)))) at w
      simpa only [if_neg f] using w
    exact d.mp s

private def next (n : Nat) : Seq (stages n) (ex (name (n+1)) (succAt (name n) (name (n+1)))) := by
  have f : Seq (stages n) (imp (natural (name n)) (ex 5 (succAt (name n) 5))) :=
    (Seq.mp.liftTree (.generalize 0 Orbit.successorExists)).inst (name n)
      (highAllowed _ (Nat.le_trans (by decide) (low n)))
  let x := name n
  let y := name (n+1)
  let bad := all y (neg (succAt x y))
  have a : Seq [bad,ex 5 (succAt x 5)] bad := Seq.top
  have d : x ≠ y := by unfold x y name; omega
  have e : x ≠ 5 := by unfold x name; omega
  have g : 7 ≠ y := by unfold y name; omega
  have u : Seq [bad,ex 5 (succAt x 5)] (neg (succAt x 5)) := by
    have k := a.inst 5 (by simp [succAt,iff,conj,allowed])
    simpa [succAt,iff,conj,change,d,g] using k
  have fr : Fresh 5 [bad,ex 5 (succAt x 5)] := by
    have l : y ≠ 5 := by unfold y name; omega
    simp [Fresh,bad,ex,succAt,iff,conj,occurs,e.symm,l.symm]
  have t : Seq [ex 5 (succAt x 5)] (ex y (succAt x y)) :=
    Seq.deny (Seq.gen 5 u fr) Seq.top.weak
  exact (Seq.mp.liftTree t.intro.proof).mp (f.mp (typed n))

private def bottom : Seq [] (ex (name 0) (vacuous (name 0))) :=
  Alpha.convert (Seq.ax .empty) (by decide)

def discharge {q : Formula} (hq : ∀ i, q.occurs (name i) = false) :
    ∀ n, Seq (stages n) q → Tree q
  | 0, d => (Seq.obtainEx bottom d (by simp [Fresh]) (hq 0)).proof
  | n+1, d => discharge hq n
    (Seq.obtainEx (next n) d (absent (Nat.lt_succ_self n)) (hq (n+1)))

private def memberStep (n k : Nat) : Seq (stages (n+1))
    (iff (mem (name k) (name (n+1)))
      (imp (neg (mem (name k) (name n))) (eq (name k) (name n)))) := by
  have s : Seq (stages (n+1)) (succAt (name n) (name (n+1))) := Seq.top
  have e : name n ≠ 7 := by unfold name; omega
  have f : name (n+1) ≠ 7 := by unfold name; omega
  have d := s.inst (name k) (by simp [iff,conj,allowed])
  simpa [iff,conj,change,e,f] using d

def index {i n : Nat} (h : i < n) : Seq (stages n) (mem (name i) (name n)) := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ n ih =>
    apply (memberStep n i).second.mp
    by_cases e : i = n
    · subst i
      exact Seq.intro (Seq.ax (.refl _))
    · have u : Seq (stages (n+1)) (mem (name i) (name n)) := (ih (by omega)).weak
      exact Seq.intro (Seq.boom u.weak Seq.top)

def ordered {i j n : Nat} (h : i < j) (k : j ≤ n) :
    Seq (stages n) (mem (name i) (name j)) := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ n ih =>
    by_cases e : j = n+1
    · subst j
      exact index h
    · exact (ih (by omega)).weak

def apart {i j n : Nat} (hi : i < n) (hj : j < n) (e : i ≠ j) :
    Seq (stages n) (neg (eq (name i) (name j))) := by
  let Γ := eq (name i) (name j)::stages n
  have t : Seq Γ (eq (name i) (name j)) := Seq.top
  have no : Seq Γ (neg (mem (name j) (name j))) :=
    (Seq.mp.liftTree (.generalize 20 CriticalMove.noSelf)).inst (name j) rfl
  have self : Seq Γ (mem (name j) (name j)) := by
    by_cases h : i < j
    · have m : Seq Γ (mem (name i) (name j)) := (ordered h (Nat.le_of_lt hj)).weak
      simpa [change] using eqMove t m rfl
    · have m : Seq Γ (mem (name j) (name i)) :=
        (ordered (show j < i by omega) (Nat.le_of_lt hi)).weak
      simpa [change] using eqMove t m rfl
  exact Seq.deny self no

end LTF.UG3.Slots
