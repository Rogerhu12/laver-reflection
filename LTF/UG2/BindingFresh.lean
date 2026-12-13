import LTF.UG2.Bindings

namespace LTF.UG2.Bindings
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Alphabet (key names conditions)
open Sat (legal eval ports unused)
open Relativize (rel)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {p : Formula} {b s t v r i x : Nat}

theorem valuesFree (p : Formula) (h : 500 ≤ b) (u : x < 500) (k : x ≠ v) :
    (rel v (render b p)).occurs x = false := by
  induction p with
  | eq i j | mem i j =>
    simp [render,rel,occurs,show x ≠ b+i by omega,show x ≠ b+j by omega]
  | neg p ih => exact ih
  | imp p q ih jh => simp [render,rel,occurs,ih,jh]
  | all i p ih => simp [render,rel,occurs,ih,k,show x ≠ b+i by omega]

private theorem packed (u : unused x) (sne : x ≠ s) (is : List Nat)
    (f : ∀ j, j ∈ is → j ∈ names ∧ x ≠ b+j) :
    (pack b s is).occurs x = false := by
  induction is with
  | nil => simp [pack,occurs,show x ≠ 6 by have h := u.1; omega]
  | cons i is ih =>
    have a := f i List.mem_cons_self
    have c := Sat.queryFree u.1 sne (Sat.apart a.1 u) a.2
    have d := ih (fun j h => f j (List.mem_cons_of_mem i h))
    simp [pack,env,occurs,conj,c,d]

private theorem freeEnv (u : unused x) (sne : x ≠ s) (vne : x ≠ v)
    (alpha : conditions.occurs x = false)
    (f : ∀ j, p.occurs j = true → x ≠ b+j) : (needs p b s v).occurs x = false := by
  have a := Sat.mapFree u.1 sne vne
  have d := packed (b := b) u sne (support p) (fun j k =>
    ⟨(List.mem_filter.mp k).1,f j (List.mem_filter.mp k).2⟩)
  simp [needs,conj,occurs,a,alpha,d]

theorem tupleFresh (p : Formula) (k : ports s t) (h : 500 ≤ b) (u : v = 3 ∨ v = 4) :
    (needs p b s v).occurs t = false := by
  unfold ports at k
  have z : unused t := by unfold unused; omega
  have a : conditions.occurs t = false := by
    have c : t = 210 ∨ t = 211 := by omega
    rcases c with rfl | rfl <;> decide +kernel
  exact freeEnv z (by omega) (by omega) a (fun j _ => by omega)

theorem highUnused (h : 500 ≤ x) : unused x := by unfold unused; omega

theorem argumentFresh (p : Formula) (i : Nat) (k : ports s t) (h : 500 ≤ b)
    (u : v = 3 ∨ v = 4) : (needs (all i p) b s v).occurs (b+i) = false := by
  unfold ports at k
  have a : conditions.occurs (b+i) = false :=
    conditions.above (Nat.le_trans (show conditions.bound ≤ 500 by decide +kernel) (by omega))
  apply freeEnv (highUnused (by omega)) (by omega) (by omega) a
  intro j e neq
  have same : i = j := by omega
  simp [occurs,same] at e

theorem evalFresh (p : Formula) (k : ports s t) (h : 500 ≤ x)
    (u : v = 3 ∨ v = 4) (l : legal p) : (eval p s t v r).occurs x = false := by
  unfold ports at k
  exact Sat.quiet (highUnused h) p l (by omega) (by omega)

theorem reversePorts (k : ports s t) : ports t s := by
  unfold ports at *
  omega

end LTF.UG2.Bindings
