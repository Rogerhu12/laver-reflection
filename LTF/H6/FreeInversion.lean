import LTF.H6.FreePersistent
import LTF.H6.ToFree

/-! The common completion must extend a given partial truth table.
A fresh, unrelated completion would not suffice to invert a forced
negation or a forced conjunction. -/
namespace LTF.H6.Free
open LTF.A.Model
open Choice (Choices negCode Next chart)
open Diagonal (atom Lookup)
variable {M : Type} [Ops M] [IsPA M] {D : M → Prop} {W : Choices M}
  {b p s c e i j x y : M}

theorem negativeOfNeg (h : Positive D W (negCode c) e) : Negative D W c e := by
  intro b
  obtain ⟨p,s,m,t⟩ := h b
  refine ⟨p,s,m,fun u a => ?_⟩
  obtain ⟨v,d,eq⟩ := extend m a (S (negCode c))
  exact iff_of_false (fun z => (d.neg (lt_succ_self _)).mp ((t _ d).mpr trivial)
    ((eq c (lt_succ_self _)).mp z)) id

theorem positiveOfNeg (h : Negative D W (negCode c) e) : Positive D W c e := by
  intro b
  obtain ⟨p,s,m,t⟩ := h b
  refine ⟨p,s,m,fun u a => iff_true_intro ?_⟩
  obtain ⟨v,d,eq⟩ := extend m a (S (negCode c))
  apply (eq c (lt_succ_self _)).mpr
  exact Classical.byContradiction fun z =>
    (t _ d).mp ((d.neg (lt_succ_self _)).mpr z)

theorem sides (h : Negative D W (atom 3 x y) e) :
    Positive D W x e ∧ Negative D W y e := by
  constructor
  · intro b
    obtain ⟨p,s,m,t⟩ := h b
    refine ⟨p,s,m,fun u a => iff_true_intro ?_⟩
    obtain ⟨v,d,eq⟩ := extend m a (S (atom 3 x y))
    apply (eq x (lt_succ_self _)).mpr
    exact Classical.byContradiction fun z =>
      (t _ d).mp ((d.imp (lt_succ_self _)).mpr fun k => (z k).elim)
  · intro b
    obtain ⟨p,s,m,t⟩ := h b
    refine ⟨p,s,m,fun u a => iff_of_false ?_ id⟩
    obtain ⟨v,d,eq⟩ := extend m a (S (atom 3 x y))
    exact fun z => (t _ d).mp
      ((d.imp (lt_succ_self _)).mpr fun _ => (eq y (lt_succ_self _)).mp z)

theorem splitConj (h : Positive D W (negCode (atom 3 x (negCode y))) e) :
    Positive D W x e ∧ Positive D W y e :=
  let q := sides (negativeOfNeg h)
  ⟨q.1,positiveOfNeg q.2⟩

theorem readEq (h : Positive D W (atom 0 i j) e)
    (a : Lookup e i x) (b : Lookup e j y) : x = y := by
  obtain ⟨p,s,m,t⟩ := h (num 0)
  have hit := forcePos m ⟨i,j,.inl rfl⟩ t
  exact (((m _ _ (.inl hit)).2.1 i j x y a b).1 rfl).1 hit

theorem readMem (h : Positive D W (atom 1 i j) e)
    (a : Lookup e i x) (b : Lookup e j y) : Names.mem x y := by
  obtain ⟨p,s,m,t⟩ := h (num 0)
  have hit := forcePos m ⟨i,j,.inr (.inl rfl)⟩ t
  exact (((m _ _ (.inl hit)).2.1 i j x y a b).2 rfl).1 hit

theorem openEx {h : M}
    (a : Positive (Tower.names h) (chart Tower.selector)
      (negCode (atom 4 i (negCode c))) e) :
    ∃ x, Tower.names h x ∧ ∃ v, Next e i x v ∧
      Positive (Tower.names h) (chart Tower.selector) c v := by
  obtain ⟨x,dx,_,v,n,p⟩ := selectorCounter (negativeOfNeg a)
  exact ⟨x,dx,v,n,positiveOfNeg p⟩

#print axioms splitConj
#print axioms openEx
end LTF.H6.Free
