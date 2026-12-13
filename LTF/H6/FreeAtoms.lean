import LTF.H6.ToFreePA
import LTF.H6.Coherence

/-!
# Atom decisions in the partial semantics

Both signs are characterized by equivalences. The strict pair test
uses one common admissible assignment and witnesses actual negative
certificates in addition to ruling out positive ones.
-/
namespace LTF.H6.Free
open Laver.Arith LTF.A.Model
open Choice (Choices atomT val_atom lookupF sat_lookup assignedF sat_assigned)
open Diagonal (Lookup atom)
variable {M : Type} [Ops M] [IsPA M] {D : M → Prop} {W : Choices M}
variable {c e i j x y : M} {P : Prop} {n : Nat}

theorem realized (g : BoolSigns.Realizes D W e c P) :
    (Positive D W c e ↔ P) ∧ (Negative D W c e ↔ ¬ P) := by
  have yes : P → Positive D W c e := fun h => ofChoice (g.yes h)
  have no : ¬ P → Negative D W c e := fun h => ofNegative (g.no h)
  exact ⟨⟨fun k => Classical.byContradiction fun h => exclude k (no h),yes⟩,
    ⟨fun k h => exclude (yes h) k,no⟩⟩

theorem equality (hx : Lookup e i x) (hy : Lookup e j y) :
    (Positive D W (atom 0 i j) e ↔ x = y) ∧
    (Negative D W (atom 0 i j) e ↔ x ≠ y) :=
  realized (BoolSigns.eqRealized hx hy)

theorem membership (hx : Lookup e i x) (hy : Lookup e j y) :
    (Positive D W (atom 1 i j) e ↔ Names.mem x y) ∧
    (Negative D W (atom 1 i j) e ↔ ¬ Names.mem x y) :=
  realized (BoolSigns.memRealized hx hy)

def answersF (w : Form 4) (h c e : Term n) (p : Form n) : Form n :=
  .and (.iff (positiveF w h c e) p) (.iff (negF w h c e) (.neg p))

theorem equalityPA (w : Form 4) (h e i j x y : Term n) :
    Proof [] (.imp (lookupF e i x) (.imp (lookupF e j y)
      (answersF w h (atomT 0 i j) e (.eq x y)))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [answersF,sat,sat_lookup,sat_and,sat_iff,sat_positive,sat_neg,val_atom]
  exact fun hx hy => equality hx hy

theorem membershipPA (w : Form 4) (h e i j x y : Term n) :
    Proof [] (.imp (lookupF e i x) (.imp (lookupF e j y)
      (answersF w h (atomT 1 i j) e (Names.Code.memF x y)))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [answersF,sat,sat_lookup,sat_and,sat_iff,sat_positive,sat_neg,
    val_atom,Names.Code.sat_mem]
  exact fun hx hy => membership hx hy

theorem reflPA (w : Form 4) (h i : Term n) :
    Proof [] (validF w h (atomT 0 i i)) :=
  (ofValidPA w h _).mp (Choice.reflPA w h i)

theorem diagonalPA (w : Form 4) (h : LaverReflection.T) :
    Proof [] ((F.Internal.skip (holds h w (LaverReflection.slot 6) 7)).inst
      (B.Internal.nodeT 0 [.var 0,.var 0])) := by
  apply I.consequence
  intro A _ _ ρ _
  rw [sat_inst]
  let σ := fun j : Fin 6 => ρ j.succ
  have e : ρ = ext (ρ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  let c := atom 0 (ρ 0) (ρ 0)
  have x := (holdsAt (ext c σ) h w (LaverReflection.slot 6)).mpr
    (ofValid (Choice.reflexive (ρ 0)))
  have k := (I.sat_skip σ (ρ 0) c (holds h w (LaverReflection.slot 6) 7)).mpr x
  rw [← e] at k
  exact k

def strictPair (w : Form 4) (h : Term n) : Form n :=
  .ex (.and (assignedF h.lift (.var 0))
    (.and (positiveF w h.lift (atomT 1 (.num 0) (.num 1)) (.var 0))
      (.and (.neg (positiveF w h.lift (atomT 1 (.num 1) (.num 0)) (.var 0)))
        (.neg (positiveF w h.lift (atomT 0 (.num 0) (.num 1)) (.var 0))))))

def strictSigned (w : Form 4) (h : Term n) : Form n :=
  .ex (.and (assignedF h.lift (.var 0))
    (.and (positiveF w h.lift (atomT 1 (.num 0) (.num 1)) (.var 0))
      (.and (negF w h.lift (atomT 1 (.num 1) (.num 0)) (.var 0))
        (negF w h.lift (atomT 0 (.num 0) (.num 1)) (.var 0)))))

theorem strictSignedPA (w : Form 4) (h : Term n) : Proof [] (strictSigned w h) := by
  apply I.consequence
  intro A _ _ ρ _
  let x := Names.ord (num 0 : A) (num 0)
  let y := Names.ord (num 0 : A) (num 1)
  let H := val ρ h
  have ne : (num 0 : A) ≠ num 1 := fun e => Nat.zero_ne_one (num_inj.mp e)
  obtain ⟨v,av,hx,hy⟩ := Assignment.two (D := fun z => Names.domain z H)
    (x := x) (y := y) (Assignment.defaultDomain H) ne
    (Names.finite_dom _ _) (Names.finite_dom _ _)
  simp only [strictSigned,sat_ex,sat_and,sat_assigned,sat_positive,sat_neg,val_atom,
    val_lift,val]
  refine ⟨v,av,?_,?_,?_⟩
  · exact (membership hx hy).1.mpr (Names.comparable.mpr (.inr ⟨rfl,zero_lt_one⟩))
  · apply (membership hy hx).2.mpr
    intro hit
    rcases Names.comparable.mp hit with d|⟨_,d⟩
    · exact lt_irrefl _ d
    · exact not_lt_zero _ d
  · exact (equality hx hy).2.mpr (fun e => ne (Names.ord_inj e).2)

theorem strictPairPA (w : Form 4) (h : Term n) : Proof [] (strictPair w h) := by
  apply I.consequence
  intro A _ _ ρ ctx
  have g := soundCtx (strictSignedPA w h) ρ ctx
  simp only [strictPair,strictSigned,sat_ex,sat_and,sat,sat_positive,sat_neg] at g ⊢
  obtain ⟨v,d,forward,reverse,distinct⟩ := g
  exact ⟨v,d,forward,fun p => exclude p reverse,fun p => exclude p distinct⟩

theorem strictAtTop : Proof [] (strictPair Tower.selector I.Lines.Reading.height) :=
  strictPairPA _ _

#print axioms equalityPA
#print axioms membershipPA
#print axioms diagonalPA
#print axioms strictSignedPA
#print axioms strictAtTop
end LTF.H6.Free
