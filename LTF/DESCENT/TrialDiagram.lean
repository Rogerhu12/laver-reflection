import LTF.DESCENT.TrialAtoms

/-! A definable family of local diagrams. One certificate can be
required to meet extra arithmetic tests at the same cutoff. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.TOP2.Branch (Late Read Traced)
variable {M : Type} [Ops M] [IsPA M] {V : M → Prop} {k u x y z i j e : M}

theorem observedDef (tag : Nat) :
    Definable₂ (fun k u : M => Observed tag k (bit u)) := by
  unfold Definable₂ Observed address LTF.H6.Diagonal.atom
  repeat' first
    | apply LTF.H6.Assignment.dpLookup
    | apply dp_bit
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem diagramDef : Definable₂ (fun k u : M => Diagram k (bit u)) := by
  refine dp_and logicalDef (dp_and (observedDef 0) (dp_and (observedDef 1) ?_))
  change Definable₂ (fun k u : M => Reflex k (bit u) ∧ Swap k (bit u) ∧
    ChainEq k (bit u) ∧ LeftMem k (bit u) ∧ RightMem k (bit u))
  unfold Definable₂ Reflex Swap ChainEq LeftMem RightMem E R address
  repeat' first
    | apply dp_bit
    | apply dp_and
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

variable (t : Traced V Diagram)
include t

theorem observe (tag : Nat) (law : ∀ (k : M) U, Diagram k U → Observed tag k U)
    (i j e x y : M) (a : Lookup e i x) (b : Lookup e j y) :
    V (pair (LTF.H6.Diagonal.atom tag i j) e) ↔ V (address tag x y) := by
  obtain ⟨k,U,h,l,m,r,s⟩ := t.two (pair (LTF.H6.Diagonal.atom tag i j) e) (address tag x y)
  exact r.trans ((law k U h i j e x y a b l m).trans s.symm)

theorem equivalence : Equivalence (E V) where
  refl x := by
    obtain ⟨_,_,h,l,r⟩ := t.one (address 0 x x)
    exact r.mpr (h.2.2.2.1 x l)
  symm := by
    intro x y eq
    obtain ⟨_,_,h,l,m,r,s⟩ := t.two (address 0 x y) (address 0 y x)
    exact s.mpr (h.2.2.2.2.1 x y l m (r.mp eq))
  trans := by
    intro x y z a b
    obtain ⟨_,_,h,l,m,n,r,s,q⟩ := t.three (address 0 x y) (address 0 y z) (address 0 x z)
    exact q.mpr (h.2.2.2.2.2.1 x y z l m n (r.mp a) (s.mp b))

theorem transport {a b : M} (f : E V x a) (g : E V y b) (hit : R V x y) : R V a b := by
  have mid : R V a y := by
    obtain ⟨_,_,h,l,m,n,r,s,q⟩ := t.three (address 0 x a) (address 1 x y) (address 1 a y)
    exact q.mpr (h.2.2.2.2.2.2.1 x a y l m n (r.mp f) (s.mp hit))
  obtain ⟨_,_,h,l,m,n,r,s,q⟩ := t.three (address 0 y b) (address 1 a y) (address 1 a b)
  exact q.mpr (h.2.2.2.2.2.2.2 y b a l m n (r.mp g) (s.mp mid))

theorem atomic : Atomic V where
  eqAt := observe t 0 (fun _ _ h => h.2.1)
  memAt := observe t 1 (fun _ _ h => h.2.2.1)
  equiv := equivalence t
  congr := fun a b => ⟨transport t a b,transport t ((equivalence t).symm a) ((equivalence t).symm b)⟩

omit t in
theorem selectDiagram {Q : M → (M → Prop) → Prop}
    (d : Definable₂ (fun k u : M => Q k (bit u)))
    (late : Late (fun k u : M => Diagram k (bit u) ∧ Q k (bit u))) :
    ∃ V : M → Prop, Definable V ∧ Truth V ∧ Atomic V ∧ Traced V Q := by
  have dd : Definable₂ (fun k u : M => Diagram k (bit u) ∧ Q k (bit u)) :=
    dp_and diagramDef d
  have both : Traced (Read (fun k u : M => Diagram k (bit u) ∧ Q k (bit u)))
      (fun k U => Diagram k U ∧ Q k U) := .ofLate late dd (fun _ _ h => h)
  exact ⟨_,readDef dd,trace (both.map (fun _ _ h => h.1.1)),
    atomic (both.map (fun _ _ h => h.1)),both.map (fun _ _ h => h.2)⟩

#print axioms selectDiagram
end LTF.DESCENT.Trial
