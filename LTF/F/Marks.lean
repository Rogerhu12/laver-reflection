import Std

/-! Sparse evaluations. Both the formula and the environment belong
to the arithmetic domain. Reconstruct a value in *every* closed table
from local positive or negative answers on just the visited cells. -/
namespace LTF.F

structure Marks (M : Type) where
  z : M
  succ : M → M
  lt : M → M → Prop
  pair : M → M → M
  node : Nat → M → M → M
  bit : M → M → M → Prop
  term : M → M → M → M → Prop
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  weak : ∀ {x y}, lt x y → lt x (succ y)
  left : ∀ i x y, lt x (node i x y)
  right : ∀ i x y, lt y (node i x y)

namespace Marks
set_option maxHeartbeats 800000
variable {M : Type} (D : Marks M)

/-- The endpoint is required for availability even when v is zero. -/
def ready (B p a y v : M) :=
  ∀ i, D.lt i (D.succ v) → D.lt (D.pair i a) B ∧ D.bit p y (D.pair i a)

/-- Check just one node. p is a mask of visited cells and q a mask
of positive answers. Outside p, the bits in q are unconstrained. -/
def localStep (B p q c a : M) : Prop :=
  (c = D.node 10 D.z D.z ∧ ¬D.bit q c a) ∨
  (∃ x y, c = D.node 6 x y ∧ ∃ v w,
    D.term B x a v ∧ D.term B y a w ∧ (D.bit q c a ↔ v = w)) ∨
  (∃ x y, c = D.node 7 x y ∧ ∃ v w,
    D.term B x a v ∧ D.term B y a w ∧ (D.bit q c a ↔ D.lt v w)) ∨
  (∃ x y, c = D.node 8 x y ∧ D.bit p x a ∧ D.bit p y a ∧
    (D.bit q c a ↔ (D.bit q x a → D.bit q y a))) ∨
  (∃ x y, c = D.node 9 x y ∧ D.bit p x a ∧ D.bit p y a ∧
    (D.bit q c a ↔ D.bit q x a ∧ D.bit q y a)) ∨
  (∃ x y, c = D.node 11 x y ∧ ∃ v, D.term B x a v ∧ D.ready B p a y v ∧
    (D.bit q c a ↔ ∀ i, D.lt i v → D.bit q y (D.pair i a))) ∨
  (∃ x y, c = D.node 12 x y ∧ ∃ v, D.term B x a v ∧ D.ready B p a y v ∧
    (D.bit q c a ↔ ∃ i, D.lt i v ∧ D.bit q y (D.pair i a)))

def checked (B p q : M) :=
  ∀ c a, D.lt c B → D.lt a B → D.bit p c a → D.localStep B p q c a

def value (s u c a : M) (P : Prop) :=
  D.bit s c a ∧ (D.bit u c a ↔ P)

def rule (B s u c a : M) (P : Prop) :=
  D.lt c B → D.value s u c a P

/-- Arithmetic closure rules of the receiving table. -/
def closed (B s u : M) :=
  ∀ a, D.lt a B →
    D.rule B s u (D.node 10 D.z D.z) a False ∧
    ∀ x, D.lt x B → ∀ y, D.lt y B →
      (∀ v w, D.term B x a v → D.term B y a w →
        D.rule B s u (D.node 6 x y) a (v = w) ∧
        D.rule B s u (D.node 7 x y) a (D.lt v w)) ∧
      (D.bit s x a → D.bit s y a →
        D.rule B s u (D.node 8 x y) a (D.bit u x a → D.bit u y a) ∧
        D.rule B s u (D.node 9 x y) a (D.bit u x a ∧ D.bit u y a)) ∧
      (∀ v, D.term B x a v → D.ready B s a y v →
        D.rule B s u (D.node 11 x y) a (∀ i, D.lt i v → D.bit u y (D.pair i a)) ∧
        D.rule B s u (D.node 12 x y) a (∃ i, D.lt i v ∧ D.bit u y (D.pair i a)))

def row (B p q s u c : M) :=
  ∀ a, D.lt c B → D.lt a B → D.bit p c a → D.value s u c a (D.bit q c a)

/-- This is a rule for one displayed predicate. For a PA model its
premise is discharged by the definability of row with parameters. -/
def BelowInduction (P : M → Prop) :=
  (∀ c, (∀ x, D.lt x c → P x) → P c) → ∀ c, P c

theorem transfer {B p q s u : M} (localChecks : D.checked B p q)
    (cl : D.closed B s u) (ind : D.BelowInduction (D.row B p q s u)) :
    ∀ c, D.row B p q s u c := by
  refine ind ?_
  intro c ih a hc ha visit
  have child (x : M) (hx : D.lt x c) := ih x hx
  have descend (y v : M) (hy : D.lt y c) (r : D.ready B p a y v) :
      D.ready B s a y v ∧ ∀ i, D.lt i v →
        (D.bit u y (D.pair i a) ↔ D.bit q y (D.pair i a)) := by
    constructor
    · intro i hi
      obtain ⟨h,hit⟩ := r i hi
      exact ⟨h,(child y hy _ (D.trans hy hc) h hit).1⟩
    · intro i hi
      obtain ⟨h,hit⟩ := r i (D.weak hi)
      exact (child y hy _ (D.trans hy hc) h hit).2
  rcases localChecks c a hc ha visit with
    ⟨rfl,no⟩ | ⟨x,y,rfl,v,w,hx,hy,e⟩ | ⟨x,y,rfl,v,w,hx,hy,e⟩ |
    ⟨x,y,rfl,hx,hy,e⟩ | ⟨x,y,rfl,hx,hy,e⟩ |
    ⟨x,y,rfl,v,hv,r,e⟩ | ⟨x,y,rfl,v,hv,r,e⟩
  · have f := (cl _ ha).1 hc
    exact ⟨f.1,f.2.trans ⟨False.elim,no⟩⟩
  · have f := (((cl _ ha).2 x (D.trans (D.left _ _ _) hc) y
      (D.trans (D.right _ _ _) hc)).1 v w hx hy).1 hc
    exact ⟨f.1,f.2.trans e.symm⟩
  · have f := (((cl _ ha).2 x (D.trans (D.left _ _ _) hc) y
      (D.trans (D.right _ _ _) hc)).1 v w hx hy).2 hc
    exact ⟨f.1,f.2.trans e.symm⟩
  · have l := child x (D.left _ _ _) a (D.trans (D.left _ _ _) hc) ha hx
    have r := child y (D.right _ _ _) a (D.trans (D.right _ _ _) hc) ha hy
    have f := (((cl _ ha).2 x (D.trans (D.left _ _ _) hc) y
      (D.trans (D.right _ _ _) hc)).2.1 l.1 r.1).1 hc
    exact ⟨f.1,f.2.trans ((imp_congr l.2 r.2).trans e.symm)⟩
  · have l := child x (D.left _ _ _) a (D.trans (D.left _ _ _) hc) ha hx
    have r := child y (D.right _ _ _) a (D.trans (D.right _ _ _) hc) ha hy
    have f := (((cl _ ha).2 x (D.trans (D.left _ _ _) hc) y
      (D.trans (D.right _ _ _) hc)).2.1 l.1 r.1).2 hc
    exact ⟨f.1,f.2.trans ((and_congr l.2 r.2).trans e.symm)⟩
  · obtain ⟨r',conv⟩ := descend y v (D.right _ _ _) r
    have f := (((cl _ ha).2 x (D.trans (D.left _ _ _) hc) y
      (D.trans (D.right _ _ _) hc)).2.2 v hv r').1 hc
    refine ⟨f.1,f.2.trans (Iff.trans ?_ e.symm)⟩
    exact ⟨fun h i hi => (conv i hi).mp (h i hi),
      fun h i hi => (conv i hi).mpr (h i hi)⟩
  · obtain ⟨r',conv⟩ := descend y v (D.right _ _ _) r
    have f := (((cl _ ha).2 x (D.trans (D.left _ _ _) hc) y
      (D.trans (D.right _ _ _) hc)).2.2 v hv r').2 hc
    refine ⟨f.1,f.2.trans (Iff.trans ?_ e.symm)⟩
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨i,hi,(conv i hi).mp h⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨i,hi,(conv i hi).mpr h⟩

#check transfer
#print axioms transfer
end Marks
end LTF.F
