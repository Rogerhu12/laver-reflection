import LTF.UG2.Alphabet
import LTF.UG2.CodeRecord

/-! Formula evaluation using a set assignment. Two tuple names alternate
at quantifiers. The internal variable i corresponds to the element named
by key i in the selected alphabet. -/
namespace LTF.UG2.Sat
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Alphabet (key names)
open CodeRecord (View atom record)
open AtomicClause (maps)
open EntryCanon (query)

def legal : Formula → Prop
  | .eq i j | .mem i j => i ∈ names ∧ j ∈ names
  | .neg p => legal p
  | .imp p q => legal p ∧ legal q
  | .all i p => i ∈ names ∧ legal p

def eval : Formula → View
  | .eq i j => atom eq (key i) (key j)
  | .mem i j => atom mem (key i) (key j)
  | .neg p => fun s t v r => neg (eval p s t v r)
  | .imp p q => fun s t v r => imp (eval p s t v r) (eval q s t v r)
  | .all i p => fun s t v r => CodeLaws.matrix (key i) s t v (eval p t s v r)

def unused (x : Nat) := 201 < x ∧ x ≠ 220 ∧ x ≠ 221 ∧ (x < 300 ∨ 500 ≤ x)
def ports (s t : Nat) := (s = 210 ∧ t = 211) ∨ (s = 211 ∧ t = 210)

theorem limit {i : Nat} (h : i ∈ names) : key i < 500 := by
  have f : names.all (fun j => decide (key j < 500)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp f i h)

theorem keyLow {i : Nat} : 300 ≤ key i := by unfold key; omega

theorem apart {i x : Nat} (h : i ∈ names) (u : unused x) : x ≠ key i := by
  have a := limit h
  have b := keyLow (i := i)
  unfold unused at u
  omega

theorem queryFree {x s i j : Nat} (u : 201 < x) (sne : x ≠ s) (ine : x ≠ i)
    (jne : x ≠ j) : (query s i j).occurs x = false := by
  simp [query,Restriction.unordered,ex,conj,iff,occurs,sne,ine,jne]
  <;> omega

theorem mapFree {x s v : Nat} (u : 201 < x) (sne : x ≠ s) (vne : x ≠ v) :
    (maps s 6 v).occurs x = false := by
  have a := queryFree u sne (show x ≠ 36 by omega) (show x ≠ 37 by omega)
  have b := queryFree u sne (show x ≠ 36 by omega) (show x ≠ 38 by omega)
  simp [maps,Coordinate.total,Ordered.op,Restriction.unordered,ex,conj,iff,occurs,sne,vne,a,b]
  <;> omega

theorem offFree {x s t i : Nat} (u : 201 < x) (sne : x ≠ s) (tne : x ≠ t) (ine : x ≠ i) :
    (Assignment.off i s t).occurs x = false := by
  have a := queryFree u sne (show x ≠ 200 by omega) (show x ≠ 201 by omega)
  have b := queryFree u tne (show x ≠ 200 by omega) (show x ≠ 201 by omega)
  simp [Assignment.off,conj,occurs,ine,a,b]
  <;> omega

theorem quiet {x : Nat} (u : unused x) (p : Formula) (h : legal p)
    {s t v r : Nat} (hs : x ≠ s) (hv : x ≠ v) : (eval p s t v r).occurs x = false := by
  induction p generalizing s t with
  | eq i j | mem i j =>
    have a := queryFree u.1 hs (apart h.1 u) u.2.1
    have b := queryFree u.1 hs (apart h.2 u) u.2.2.1
    simp [eval,atom,TupleAtom.atom,ex,conj,occurs,a,b,u.2.1,u.2.2.1]
  | neg p ih => exact ih h hs
  | imp p q ih jh => simp [eval,occurs,ih h.1 hs,jh h.2 hs]
  | all i p ih =>
    by_cases ht : x = t
    · simp [eval,CodeLaws.matrix,occurs,ht]
    have a := mapFree u.1 ht hv
    have b := offFree u.1 hs ht (apart h.1 u)
    simp [eval,CodeLaws.matrix,occurs,conj,a,b,ih h.2 ht]

def cert (p : Formula) (c : Nat) := record c (eval p)

theorem absent {x : Nat} (u : unused x) (p : Formula) (h : legal p)
    {c : Nat} (ne : x ≠ c) : (cert p c).occurs x = false := by
  have w := u.1
  have port {s t v r : Nat} (hv : v ≤ 4) (hr : r ≤ 9) :
      (CodeRecord.item s v r c (eval p s t v r)).occurs x = false := by
    by_cases e : x = s
    · simp [CodeRecord.item,occurs,e]
    have d := quiet u p h (t := t) (r := r) e (show x ≠ v by omega)
    have m := mapFree w e (show x ≠ v by omega)
    have k := queryFree w (show x ≠ r by omega) ne e
    simp [CodeRecord.item,occurs,iff,conj,m,k,d]
  have a := port (s := 210) (t := 211) (v := 3) (r := 8) (by decide +kernel) (by decide +kernel)
  have b := port (s := 211) (t := 210) (v := 3) (r := 8) (by decide +kernel) (by decide +kernel)
  have d := port (s := 210) (t := 211) (v := 4) (r := 9) (by decide +kernel) (by decide +kernel)
  have e := port (s := 211) (t := 210) (v := 4) (r := 9) (by decide +kernel) (by decide +kernel)
  simp [cert,record,occurs,conj,a,b,d,e,ne,show x ≠ 7 by omega]

end LTF.UG2.Sat
