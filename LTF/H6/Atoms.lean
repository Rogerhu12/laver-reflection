import LTF.H6.Interpretation

/-! Actual atomic signs for the common-choice interpretation. The same
domain, assignment and selector occur on all sides of each sequent. -/
namespace LTF.H6.Choice
open Laver.Arith
open LTF.A.Model
open Diagonal (Lookup atom)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {D : M → Prop} {W : Choices M} {i j e : M}

private theorem decompose {t u : Nat} {x y : M}
    (h : atom t i j = atom u x y) : t = u ∧ i = x ∧ j = y := by
  have k := pair_inj h
  have q := pair_inj k.2
  exact ⟨num_inj.mp k.1,q.1,(pair_inj q.2).1⟩

private theorem positiveAtom {t : Nat} (ht : t < 2)
    (ctor : Constructor (atom t i j))
    (cmp : ∀ x y, Lookup e i x → Lookup e j y →
      (t = 0 → x = y) ∧ (t = 1 → Names.mem x y)) :
    Positive D W (atom t i j) e := by
  obtain ⟨s,mask⟩ := Diagonal.singleton (atom t i j) e
  have yes := (mask (atom t i j) e).mpr ⟨rfl,rfl⟩
  intro b
  refine ⟨s,s,yes,yes,?_⟩
  intro c v h
  obtain ⟨rfl,rfl⟩ := (mask c v).mp h
  refine ⟨ctor,?_,?_,?_⟩
  · intro a d x y hx hy
    constructor
    · intro eq
      obtain ⟨hz,rfl,rfl⟩ := decompose eq
      exact ⟨fun _ => (cmp x y hx hy).1 hz,fun _ => yes⟩
    · intro eq
      obtain ⟨hz,rfl,rfl⟩ := decompose eq
      exact ⟨fun _ => (cmp x y hx hy).2 hz,fun _ => yes⟩
  · intro x
    constructor
    · intro eq
      have z : t = 2 := num_inj.mp (pair_inj eq).1
      omega
    · intro y eq
      have z := (decompose eq).1
      omega
  · intro x y eq
    have z := (decompose eq).1
    omega

theorem positiveEq :
    Positive D W (atom 0 i j) e ↔ ∀ x y, Lookup e i x → Lookup e j y → x = y := by
  constructor
  · intro h x y hx hy
    obtain ⟨_,_,seen,yes,f⟩ := h (num 0)
    exact ((((f _ _ seen).2.1 i j x y hx hy).1 rfl).mp yes)
  · intro h
    exact positiveAtom (by decide) (.eq i j)
      (fun x y hx hy => ⟨fun _ => h x y hx hy,fun bad => (Nat.zero_ne_one bad).elim⟩)

theorem positiveMem :
    Positive D W (atom 1 i j) e ↔
      ∀ x y, Lookup e i x → Lookup e j y → Names.mem x y := by
  constructor
  · intro h x y hx hy
    obtain ⟨_,_,seen,yes,f⟩ := h (num 0)
    exact ((((f _ _ seen).2.1 i j x y hx hy).2 rfl).mp yes)
  · intro h
    exact positiveAtom (by decide) (.mem i j)
      (fun x y hx hy => ⟨fun bad => (Nat.zero_ne_one bad.symm).elim,fun _ => h x y hx hy⟩)

theorem reflexive (i : M) : Valid D W (atom 0 i i) := by
  intro v _
  exact positiveEq.mpr (fun _ _ a b => Diagonal.unique a b)

theorem reflPA (w : Form 4) (h i : Term n) :
    Proof [] (validF w h (B.Internal.nodeT 0 [i,i])) := by
  apply I.consequence
  intro A o a ρ _
  rw [sat_valid]
  exact reflexive (val ρ i)

theorem diagonalPA (w : Form 4) (h : LaverReflection.T) :
    Proof [] ((F.Internal.skip (holds h w (LaverReflection.slot 6) 7)).inst
      (B.Internal.nodeT 0 [.var 0,.var 0])) := by
  apply I.consequence
  intro A o a ρ _
  rw [sat_inst]
  let σ := fun j : Fin 6 => ρ j.succ
  have e : ρ = ext (ρ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  let c := atom 0 (ρ 0) (ρ 0)
  have p := (holdsAt (ext c σ) h w (LaverReflection.slot 6)).mpr (reflexive (ρ 0))
  have k := (I.sat_skip σ (ρ 0) c (holds h w (LaverReflection.slot 6) 7)).mpr p
  rw [← e] at k
  exact k

/-- Concrete regression without a free assignment. In this one
valuation the member edge has a positive diagram for every challenge.
The converse and the equality cannot have such diagrams. -/
def strictPair (w : Form 4) (h : Term n) : Form n :=
  .ex (.and (assignedF h.lift (.var 0))
    (.and (positiveF w h.lift (atomT 1 (.num 0) (.num 1)) (.var 0))
      (.and (.neg (positiveF w h.lift (atomT 1 (.num 1) (.num 0)) (.var 0)))
        (.neg (positiveF w h.lift (atomT 0 (.num 0) (.num 1)) (.var 0))))))

theorem strictPairPA (w : Form 4) (h : Term n) : Proof [] (strictPair w h) := by
  apply I.consequence
  intro A o a ρ _
  let x : A := Names.ord (num 0) (num 0)
  let y : A := Names.ord (num 0) (num 1)
  let H := val ρ h
  have ne : (num 0 : A) ≠ num 1 := fun e => Nat.zero_ne_one (num_inj.mp e)
  obtain ⟨v,av,hx,hy⟩ := Assignment.two (D := fun z => Names.domain z H)
    (x := x) (y := y) (Assignment.defaultDomain H) ne
    (Names.ord_dom (zero_lt_succ _)) (Names.ord_dom (zero_lt_succ _))
  simp only [strictPair,sat_ex,sat_and,sat,sat_assigned,sat_positive,val_atom,
    val_lift,positiveMem,positiveEq]
  refine ⟨v,av,?_,?_,?_⟩
  · intro u z hu hz
    rw [Diagonal.unique hu hx,Diagonal.unique hz hy]
    exact Names.comparable.mpr (.inr ⟨rfl,zero_lt_one⟩)
  · intro g
    rcases Names.comparable.mp (g y x hy hx) with l|⟨_,l⟩
    · exact lt_irrefl _ l
    · exact not_lt_zero _ l
  · intro g
    exact ne (Names.ord_inj (g x y hx hy)).2

theorem nextPA (e i x : Term n) : Proof [] (.ex (nextF e.lift i.lift x.lift (.var 0))) := by
  apply I.consequence
  intro A o a ρ _
  simp only [sat_ex,sat_next,val_lift]
  exact nextExists (val ρ e) (val ρ i) (val ρ x)

#print axioms positiveEq
#print axioms positiveMem
#print axioms diagonalPA
#print axioms strictPairPA
#print axioms nextPA
end LTF.H6.Choice
