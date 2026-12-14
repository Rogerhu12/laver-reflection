import LTF.TOP2.BranchLoaded
import LTF.TOP2.BranchChecked

/-!
# Nonconstant atomic assignments on actual failed trials

Slot j of the raw assignment is the ordinal (η 21,j). Both coordinates
are smaller than each column head for all slots j below the reserve.
These are the inequalities needed by Names.ordDepth. The decision at
an address with operands a,b uses slots name a and name b.

This supplies the atomic subfamily only. In particular the choices of
values for the designated universal witnesses have not been made here.
-/
namespace LTF.TOP2.Branch.Cells
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.H6.Names (ord mem comparable before ord_inj)
open LTF.D.Internal.Supply (slots)
open LTF.E.Coded.PAQuery (HeadM pack input)
open Raw (name nameInj components)
open Demand (depth amount family)
variable {M : Type} [Ops M]

def seed (a : M) :=
  (∃ i, a = atom 0 i i) ∨ ∃ i j, a = atom 1 i j ∧ lt (name i) (name j)

def value (η : Fin 33 → M) (i : M) := ord (η 21) (name i)

def atomic : Form 12 := (Form.and Compile.eqF Compile.asymmF).lift.lift

variable [IsPA M]

theorem valueEq (η : Fin 33 → M) (i j : M) :
    value η i = value η j ↔ i = j :=
  ⟨fun h => nameInj (ord_inj h).2,fun e => congrArg (value η) e⟩

private theorem seedEq (η : Fin 33 → M) (i j : M) :
    seed (atom 0 i j) ↔ value η i = value η j := by
  rw [valueEq]
  constructor
  · rintro (⟨x,e⟩|⟨x,y,e,_⟩)
    · obtain ⟨_,p,q⟩ := components.mp e
      exact p.trans q.symm
    · have h := (components.mp e).1
      contradiction
  · rintro rfl
    exact .inl ⟨i,rfl⟩

private theorem seedMem (η : Fin 33 → M) (i j : M) :
    seed (atom 1 i j) ↔ mem (value η i) (value η j) := by
  rw [value,value,comparable,before]
  constructor
  · rintro (⟨x,e⟩|⟨x,y,e,l⟩)
    · have h := (components.mp e).1
      contradiction
    · obtain ⟨_,rfl,rfl⟩ := components.mp e
      exact .inr ⟨rfl,l⟩
  · rintro (l|⟨_,l⟩)
    · exact (lt_irrefl _ l).elim
    · exact .inr ⟨i,j,rfl,l⟩

theorem seedAt (η : Fin 33 → M) (k : M) :
    ∃ u, lt u (pow (num 2) k) ∧ Equalities k (bit u) ∧ AcyclicPair k (bit u) ∧
      (∀ i j, lt (atom 0 i j) k → (bit u (atom 0 i j) ↔ value η i = value η j)) ∧
      ∀ i j, lt (atom 1 i j) k → (bit u (atom 1 i j) ↔ mem (value η i) (value η j)) := by
  have d : Definable (seed (M := M)) := by
    unfold Definable seed atom name pair S
    definable
  obtain ⟨u,b,bits⟩ := comprehension d k
  have eqAt (i j : M) (h : lt (atom 0 i j) k) :=
    (bits _ h).trans (seedEq η i j)
  have memAt (i j : M) (h : lt (atom 1 i j) k) :=
    (bits _ h).trans (seedMem η i j)
  have t := checkAt (k := k) (value η)
    (fun i _ => .inl ⟨η 21,name i,rfl⟩) eqAt memAt
  exact ⟨u,b,t.1,t.2,eqAt,memAt⟩

variable (ps : List Fm) (ρ : Fin 8 → M)

theorem actual (bad : SatCtx (base ρ) I.Schedule.bad) (k : M) :
    ∃ η : Fin 33 → M, ∃ u, sat η slots.checked ∧
      Good Trial.cover ρ (η 32) (pack (input η)) ∧ lt (amount ps ρ k k) (η 32) ∧
      (∀ i, le i (S (η 32)) → ∃ t, HeadM (η 26) (η 27) (η 29) i t ∧
        lt t (η 26) ∧ lt (η 21) t ∧ lt (depth ps ρ k) t ∧
        ∀ j, lt j k → lt (name j) t) ∧
      lt u (pow (num 2) k) ∧ check (family ps atomic) ρ k u ∧
      (∀ i j, lt (atom 0 i j) k → (bit u (atom 0 i j) ↔ value η i = value η j)) ∧
      ∀ i j, lt (atom 1 i j) k → (bit u (atom 1 i j) ↔ mem (value η i) (value η j)) := by
  obtain ⟨η,ok,g,_,large,high,low,_⟩ := Demand.checked ps ρ bad k k
  obtain ⟨u,small,e,a,eqAt,memAt⟩ := seedAt η k
  refine ⟨η,u,ok,g,large,?_,small,?_,eqAt,memAt⟩
  · intro i hi
    obtain ⟨t,head,gap,b⟩ := Demand.highHead η ok i hi
    have l : lt (depth ps ρ k) (η 32) := lt_of_le_of_lt (le_add_right _ _) large
    have r := lt_trans (lt_trans l high) (lt_of_le_of_lt low gap)
    refine ⟨t,head,b,gap,r,fun j hj => ?_⟩
    exact lt_trans (lt_of_lt_of_le (Raw.slotName (ext k ρ) (.var 0) hj)
      (Raw.belowReserve (ext k ρ) (.var 0) ps)) r
  · apply (Demand.atFamily ps atomic ρ k u).mpr
    refine ⟨η 32,pack (input η),large,g,?_⟩
    rw [Demand.point,atomic,sat_lift,sat_lift,sat_and,Compile.atEq,Compile.atAsymm]
    exact ⟨e,a⟩

theorem lateAtomic (bad : SatCtx (base ρ) I.Schedule.bad) :
    Late (check (family ps atomic) ρ) := by
  intro b
  obtain ⟨η,u,_,_,_,_,_,paid,_⟩ := actual ps ρ bad (S b)
  exact ⟨S b,u,lt_succ_self _,paid⟩

#print axioms actual
#print axioms lateAtomic
end LTF.TOP2.Branch.Cells
