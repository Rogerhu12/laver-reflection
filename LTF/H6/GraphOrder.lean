import LTF.H6.LiftPairs
import LTF.I.Consequence

/-! Unconditional PA regression for all pairs of source objects.
The old shift on bare labels is also tested to distinguish it from
the recursively lifted action. -/
namespace LTF.H6.Names
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {h x y u v : M}

theorem graph_mem (a : G.Reads mem (graph h) x u) (b : G.Reads mem (graph h) y v) :
    mem x y ↔ mem u v :=
  target_mem (graph_eq.mp a).1 (graph_eq.mp b).1 (graph_eq.mp a).2 (graph_eq.mp b).2

theorem bare_failure (m : M) :
    ∃ x y u, domain x (S m) ∧ domain y (S m) ∧
      bare x u ∧ bare y y ∧
      mem x y ∧ ¬ mem u y := by
  let x := ord (S (S (num 0 : M))) (num 0)
  let z := ord (num 0 : M) (num 0)
  let u := ord (S (S (S (num 0 : M)))) (num 0)
  have dx : domain x (S m) := ord_dom (succ_lt_succ (succ_lt_succ (zero_lt_succ m)))
  obtain ⟨y,dy,hy⟩ := doubleton dx dx
  have xy : mem x y := (hy _).mpr (.inl rfl)
  have ne : z ≠ x := by
    intro e
    have p : lt (num 0 : M) (S (S (num 0))) := zero_lt_succ _
    rw [(ord_inj e).1.symm] at p
    exact lt_irrefl _ p
  have fixed : bare y y := by
    refine .inr ⟨?_,rfl⟩
    rintro ⟨a,b,e⟩
    have nz : ¬ mem z y := fun t => ((hy _).mp t).elim ne ne
    rw [e] at nz xy
    exact nz (ordinalHasZero xy)
  refine ⟨x,y,u,dx,dy,target_ord (shift _ _),fixed,xy,?_⟩
  intro uy
  have eq : u = x := ((hy _).mp uy).elim id id
  have p : lt (S (S (num 0 : M))) (S (S (S (num 0)))) := lt_succ_self _
  rw [(ord_inj eq).1] at p
  exact lt_irrefl _ p

namespace Code
variable {n : Nat}

def inGraph (j x u : Term n) : Form n := .and (domF x j) (targetF x u)

theorem sat_inGraph (ρ : Fin n → M) (j x u : Term n) :
    sat ρ (inGraph j x u) ↔ G.Reads mem (graph (val ρ j)) (val ρ x) (val ρ u) := by
  rw [inGraph,sat_and,sat_dom,sat_target,graph_eq]

def binaryF (j : Term n) : Form n :=
  .all (.all (.all (.all
    (.imp (inGraph j.lift.lift.lift.lift (.var 3) (.var 1))
      (.imp (inGraph j.lift.lift.lift.lift (.var 2) (.var 0))
        (.and (.iff (.eq (.var 3) (.var 2)) (.eq (.var 1) (.var 0)))
          (.iff (memF (.var 3) (.var 2)) (memF (.var 1) (.var 0)))))))))

theorem binaryPA (j : Term n) : Proof [] (binaryF j) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [binaryF,sat_and,sat_iff,sat_inGraph,sat_mem,sat,val,val_lift]
  intro x y u v a b
  exact ⟨graph_equality a b,graph_mem a b⟩

#print axioms binaryPA
#print axioms bare_failure
end Code
end LTF.H6.Names
