import LTF.UG3.ThreeTruth

/-! The code constructors with fresh high names for their inputs and
    outputs. The variable-number tokens remain arbitrary set objects. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open SyntaxTags (label)
open Ordered (op)
open Three (tag)

theorem outside {p : Formula} {x : Nat} (h : p.bound ≤ x) : p.occurs x = false := by
  induction p with
  | eq a b | mem a b =>
    simp only [bound] at h
    have l : x ≠ a := by omega
    have r : x ≠ b := by omega
    simp [occurs,l,r]
  | neg p hp => exact hp h
  | imp p q hp hq =>
    simp only [bound] at h
    simp [occurs,hp (by omega),hq (by omega)]
  | all a p hp =>
    simp only [bound] at h
    simp [occurs,hp (by omega)]

theorem vacant {p : Formula} {i : Nat} (j : Nat) (h : p.occurs i = false) :
    p.change i j = p ∧ p.allowed i j = true := by
  induction p with
  | eq a b | mem a b =>
    have l : a ≠ i := by
      intro e
      subst a
      simp [occurs] at h
    have r : b ≠ i := by
      intro e
      subst b
      simp [occurs] at h
    simp [change,allowed,l,r]
  | neg p hp =>
    have u := hp h
    simp [allowed,change,u.1,u.2]
  | imp p q hp hq =>
    have a : p.occurs i = false := by
      cases e : p.occurs i with
      | false => rfl
      | true => simp [occurs,e] at h
    have b : q.occurs i = false := by simpa [occurs,a] using h
    have u := hp a
    have v := hq b
    simp [change,allowed,u.1,u.2,v.1,v.2]
  | all a p hp =>
    by_cases e : a = i
    · simp [change,allowed,e]
    · have d : p.occurs i = false := by simpa [occurs,Ne.symm e] using h
      have u := hp d
      simp [change,allowed,e,u.1,u.2,d]

def substAt (i j a : Nat) := if a = i then j else a

theorem labelFree (k i : Nat) (h : 20 ≤ i) : (label k).occurs i = false := by
  rw [label,OpenB.read,← occurs_toB,roundtrip]
  exact (B.ArithGraph.numeral k (15 : Fin 16)).bounded i (by omega)

theorem opChange (w a b x y : Nat) (h : 20 ≤ x) :
    (op w a b).change x y = op (substAt x y w) (substAt x y a) (substAt x y b) := by
  have p : 17 ≠ x := by omega
  have q : 18 ≠ x := by omega
  have r : 19 ≠ x := by omega
  simp [op,Restriction.unordered,ex,iff,conj,change,p,q,r,substAt]

theorem opAllowed (w a b x y : Nat) (h : 20 ≤ y) :
    (op w a b).allowed x y = true := by
  have p : 17 ≠ y := by omega
  have q : 18 ≠ y := by omega
  have r : 19 ≠ y := by omega
  simp [op,Restriction.unordered,ex,iff,conj,allowed,p,q,r]

def unaryTag (k c a : Nat) := ex 15 (conj (label k) (op c 15 a))

theorem unaryChange (k c a x y : Nat) (h : 20 ≤ x) :
    (unaryTag k c a).change x y =
      unaryTag k (substAt x y c) (substAt x y a) := by
  have e : 15 ≠ x := by omega
  have u := (vacant y (labelFree k x h)).1
  simp only [unaryTag,ex,conj,change,if_neg e,u,opChange c 15 a x y h]
  simp [substAt,e]

theorem tagChange (k c a b x y : Nat) (h : 20 ≤ x) :
    (tag k c a b).change x y =
      tag k (substAt x y c) (substAt x y a) (substAt x y b) := by
  have e : 14 ≠ x := by omega
  change (ex 14 (conj (op 14 a b) (unaryTag k c 14))).change x y =
    ex 14 (conj (op 14 (substAt x y a) (substAt x y b)) (unaryTag k (substAt x y c) 14))
  simp only [ex,conj,change,if_neg e,opChange 14 a b x y h,unaryChange k c 14 x y h]
  simp [substAt,e]

theorem unaryAllowed (k c a x y : Nat) (h : 20 ≤ x) (f : 20 ≤ y) :
    (unaryTag k c a).allowed x y = true := by
  have e : 15 ≠ y := by omega
  have u := (vacant y (labelFree k x h)).2
  simp [unaryTag,ex,conj,allowed,e,u,opAllowed c 15 a x y f]

theorem tagAllowed (k c a b x y : Nat) (h : 20 ≤ x) (f : 20 ≤ y) :
    (tag k c a b).allowed x y = true := by
  have e : 14 ≠ y := by omega
  change (ex 14 (conj (op 14 a b) (unaryTag k c 14))).allowed x y = true
  simp [ex,conj,allowed,e,opAllowed 14 a b x y f,unaryAllowed k c 14 x y h f]

def ceiling (Γ : List Formula) := Γ.foldr (fun p m => max p.bound m) 80

theorem above {Γ : List Formula} {i : Nat} (h : ceiling Γ ≤ i) : Fresh i Γ := by
  induction Γ with
  | nil => simp [Fresh]
  | cons p Γ ih =>
    change max p.bound (ceiling Γ) ≤ i at h
    exact (ih (by omega)).cons (outside (by omega))

def moveEx {p q : Formula} {Γ : List Formula} {i j : Nat}
    (d : Seq Γ (ex i p)) (f : Fresh i Γ) (r : q.occurs i = false)
    (s : q.allowed j i = true) (e : q.change j i = p) : Seq Γ (ex j q) := by
  have a : Seq (all j (neg q)::Γ) (all j (neg q)) := Seq.top
  have u : Seq (all j (neg q)::Γ) (neg (q.change j i)) := a.inst i s
  rw [e] at u
  exact Seq.deny (Seq.gen i u (f.cons (by simp [occurs,r]))) d.weak

end LTF.UG3.Arity
