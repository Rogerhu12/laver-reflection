import LTF.B.HeadGraph
import LTF.A.DropModel

/-! Constructors for the actual compiled scan formulas in an arbitrary PA model.
The arguments of a program, all indices and all output numbers belong to M. -/
namespace LTF.B.FromTape.Scan
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.B.Internal
open LTF.B.HeadCheck
open Raw.TapeAux

variable {M : Type} [Ops M] {n : Nat}

def WF (q : M) := Runs Raw.wf q (num 1)

def Ax (o q : M) := Runs (Raw.ax embedding) (pair o q) (num 1)

def Valid (p : M) :=
  ∀ i z, Drops p i z → z ≠ num 0 → Runs (good Raw.wf (Raw.ax embedding)) z (num 1)

def Has (p q : M) :=
  WF q ∧ ∃ i r t, Drops p i (row q r t)

def Accept (d q : M) := sat (ext d (ext q Fin.elim0)) prfTE

variable {a b c f : Raw.A} {x y u v : M}

theorem idRun (x : M) : Runs .id x x := rfl

theorem litRun (i : Nat) (x : M) : Runs (.lit i) x (num i) := rfl

theorem compRun (ha : Runs a x u) (hb : Runs b u v) : Runs (.comp b a) x v := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindOne, sat_ex, sat_and, satGraph, val_lift, val]
  exact ⟨u,ha,hb⟩

theorem pairRun (ha : Runs a x u) (hb : Runs b x v) : Runs (.pair a b) x (pair u v) := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo, Raw.bindOne, sat_ex, sat_and, satGraph, sat,
    valPair, val_lift, val]
  exact ⟨u,ha,v,hb,rfl⟩

theorem hdRun (h : Runs a x (pair u v)) : Runs a.hd x u := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindOne, Raw.proj, ↓reduceIte, satUnion, sat_ex, sat_and, satGraph,
    sat, valPair, val_lift, val]
  exact ⟨_,h,.inr ⟨v,rfl⟩⟩

theorem tlRun (h : Runs a x (pair u v)) : Runs a.tl x v := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindOne, Raw.proj, Bool.false_eq_true, ↓reduceIte, satUnion,
    sat_ex, sat_and, satGraph, sat, valPair, val_lift, val]
  exact ⟨_,h,.inr ⟨u,rfl⟩⟩

theorem hdZero (h : Runs a x (num 0)) : Runs a.hd x (num 0) := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindOne, Raw.proj, ↓reduceIte, satUnion, sat_ex, sat_and, satGraph,
    sat, valPair, val_lift, val]
  exact ⟨_,h,.inl ⟨rfl,rfl⟩⟩

theorem tlZero (h : Runs a x (num 0)) : Runs a.tl x (num 0) := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindOne, Raw.proj, Bool.false_eq_true, ↓reduceIte, satUnion,
    sat_ex, sat_and, satGraph, sat, valPair, val_lift, val]
  exact ⟨_,h,.inl ⟨rfl,rfl⟩⟩

theorem ifPos (ha : Runs a x u) (hb : Runs b x u) (hc : Runs c x y) :
    Runs (.ite a b c f) x y := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo, Raw.bindOne, Raw.branch, sat_ex, sat_and, satGraph,
    satUnion, sat, val_lift, val]
  exact ⟨u,ha,u,hb,.inl ⟨rfl,hc⟩⟩

theorem ifNeg (ha : Runs a x u) (hb : Runs b x v) (h : u ≠ v) (hf : Runs f x y) :
    Runs (.ite a b c f) x y := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo, Raw.bindOne, Raw.branch, sat_ex, sat_and, satGraph,
    satUnion, sat, val_lift, val]
  exact ⟨u,ha,v,hb,.inr ⟨h,hf⟩⟩

theorem eqRun (ha : Runs a x u) (hb : Runs b x u) : Runs (eqT a b) x (num 1) :=
  ifPos ha hb (litRun 1 x)

theorem bothRun (ha : Runs a x (num 1)) (hb : Runs b x (num 1)) :
    Runs (both a b) x (num 1) := ifPos ha (litRun 1 x) hb

theorem eitherLeft (ha : Runs a x (num 1)) :
    Runs (either a b) x (num 1) := ifPos ha (litRun 1 x) (litRun 1 x)

theorem addRun (ha : Runs a x u) (hb : Runs b x v) : Runs (.add a b) x (add u v) := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo, Raw.bindOne, sat_ex, sat_and, satGraph, sat, val_lift, val]
  exact ⟨u,ha,v,hb,rfl⟩


private theorem leWitness (ρ : Fin n → M) (x y : Term n) :
    sat ρ (B.Order.le x y) ↔ ∃ t, val ρ y = add (val ρ x) t := by
  simp only [B.Order.le, sat_ex, sat, val_lift, val]
  rfl

theorem subRun (ha : Runs a x u) (hb : Runs b x v) (e : add y v = u) :
    Runs (.sub a b) x y := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo, Raw.bindOne, Raw.minus, satUnion, leWitness, sat_ex,
    sat_and, satGraph, sat, val_lift, val]
  exact ⟨u,ha,v,hb,.inl e⟩

theorem subZero (ha : Runs a x u) (hb : Runs b x v) (e : ∃ t, v = add u t) :
    Runs (.sub a b) x (num 0) := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo, Raw.bindOne, Raw.minus, satUnion, leWitness, sat_ex,
    sat_and, satGraph, sat, val_lift, val]
  exact ⟨u,ha,v,hb,.inr ⟨rfl,e⟩⟩

variable [IsPA M] {d k : M}

theorem primRun (ha : Runs a x d) (hb : Runs b x k) (h : ∀ s : M,
    (A.Model.mark s (num 0) d ∧ ∀ i, (∃ t, k = add i t) → ∀ z w,
      A.Model.mark s i z → Runs f (pair x (pair i z)) w → A.Model.mark s (S i) w) →
    A.Model.mark s k y) : Runs (.prim a b f) x y := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo, Raw.bindOne, Raw.recGraph, Raw.closed, Raw.rule,
    Raw.advance, Raw.mark, Raw.stepArg, satBit, leWitness, sat_and, sat_ex, sat,
    satGraph, valNext, valPair, val_lift, val]
  exact ⟨d,ha,k,hb,h⟩

theorem iterRun (ha : Runs a x d) (hb : Runs b x k) (h : ∀ s : M,
    (A.Model.mark s (num 0) d ∧ ∀ i, (∃ t, k = add i t) → ∀ z w,
      A.Model.mark s i z → Runs f z w → A.Model.mark s (S i) w) →
    A.Model.mark s k y) : Runs (.iter f a b) x y := by
  apply primRun ha hb
  intro s hs
  refine h s ⟨hs.1, ?_⟩
  intro i hi z w hz hw
  exact hs.2 i hi z w hz (compRun (tlRun (tlRun (idRun _))) hw)

end LTF.B.FromTape.Scan

