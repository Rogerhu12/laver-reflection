import LTF.H6.Boolean

namespace LTF.H6.BoolSigns
open LTF.A.Model
open Choice (Choices Positive Negative negCode)
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M] {D : M → Prop} {W : Choices M}
  {a b e : M} {P Q R : Prop}

def conjCode (a b : M) := negCode (atom 3 a (negCode b))
def disjCode (a b : M) := atom 3 (negCode a) b
def iffCode (a b : M) := conjCode (atom 3 a b) (atom 3 b a)
def existsCode (i y : M) := negCode (atom 4 i (negCode y))

omit [IsPA M] in
theorem Realizes.map (h : Realizes D W e a P) (k : P ↔ Q) :
    Realizes D W e a Q := by
  intro c
  obtain ⟨p,s,f,g,t⟩ := h c
  exact ⟨p,s,f,g.trans k,t⟩

theorem Realizes.conj (p : Realizes D W e a P) (q : Realizes D W e b Q) :
    Realizes D W e (conjCode a b) (P ∧ Q) := by
  apply (p.imp q.neg).neg.map
  constructor
  · intro h
    exact ⟨Classical.byContradiction (fun f => h (fun x _ => f x)),
      Classical.byContradiction (fun f => h (fun _ => f))⟩
  · exact fun h f => f h.1 h.2

theorem Realizes.disj (p : Realizes D W e a P) (q : Realizes D W e b Q) :
    Realizes D W e (disjCode a b) (P ∨ Q) :=
  (p.neg.imp q).map Classical.or_iff_not_imp_left.symm

theorem Realizes.iff (p : Realizes D W e a P) (q : Realizes D W e b Q) :
    Realizes D W e (iffCode a b) (P ↔ Q) :=
  ((p.imp q).conj (q.imp p)).map iff_iff_implies_and_implies.symm

theorem witness {i x v : M} (d : D x) (w : W i (negCode a) e x)
    (k : Choice.Next e i x v) (p : Positive D W a v) :
    Positive D W (existsCode i a) e :=
  Choice.negate (Choice.negativeAll d w k (Choice.negativeNeg p))

end LTF.H6.BoolSigns
