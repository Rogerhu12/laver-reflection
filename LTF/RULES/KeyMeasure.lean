import LTF.RULES.KeyRelease
import LTF.RULES.NormShape

/-! A structural bound independent of actual free values. At the empty
assignment every name has the same default value, so normalization
forgets free spellings while retaining protected binder names. -/
namespace LTF.RULES.Key
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Aliases (First)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {u v e f a b d p q i j k r : M}

private theorem succLE {x y : M} (h : le x y) : le (S x) (S y) := by
  rcases h with h | rfl
  · exact .inl (succ_lt_succ h)
  · exact le_refl _

private theorem pairLE {x y a b : M} (hx : le x a) (hy : le y b) :
    le (pair x y) (pair a b) := by
  unfold pair
  exact le_trans (mul_le_mul_right (pow_le_pow_two hx) _)
    (mul_le_mul_left (succLE (mul_le_mul_left hy _)) _)

private theorem atomLE (tag : Nat) {i j k l : M} (left : le i k) (right : le j l) :
    le (atom tag i j) (atom tag k l) :=
  pairLE (le_refl _) (pairLE left (pairLE right (le_refl _)))

/-- The old least-name normalization never increases a well-formed
source code. This is a bound on arithmetic codes, not on semantics. -/
theorem normNonincrease (wf : WF a) (graph : Norm.Graph u e a d) : le d a := by
  let P := fun a => ∀ u d, WF a → Norm.Graph u e a d → le d a
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply app₁ NormImages.wfDefined <;> apply dt_var
    apply dp_imp
    · apply app₄ Norm.defGraph <;> first | apply dt_var | apply dt_const
    unfold le
    apply dp_or
    · apply dp_lt <;> apply dt_var
    · apply dp_eq <;> apply dt_var
  suffices P a from this u d wf graph
  apply strong_induction_on a dp
  intro a ih u d wf graph
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with rfl | rfl | ⟨rfl,wi⟩ | ⟨rfl,wi,wj⟩ | ⟨rfl,wj⟩
  · obtain ⟨_,_,rfl,xi,xj⟩ := graph.eq
    exact atomLE 0 (Aliases.smaller xi) (Aliases.smaller xj)
  · obtain ⟨_,_,rfl,xi,xj⟩ := graph.mem
    exact atomLE 1 (Aliases.smaller xi) (Aliases.smaller xj)
  · obtain ⟨_,rfl,xi⟩ := graph.neg
    exact pairLE (le_refl _) (pairLE
      (ih i (Choice.negSmall i) u _ wi xi) (le_refl _))
  · obtain ⟨_,_,rfl,xi,xj⟩ := graph.imp
    exact atomLE 3 (ih i (Choice.leftSmall 3 i j) u _ wi xi)
      (ih j (Choice.rightSmall 3 i j) u _ wj xj)
  · obtain ⟨v,_,rfl,_,xj⟩ := graph.all
    exact atomLE 4 (le_refl i) (ih j (Choice.rightSmall 4 i j) v _ wj xj)

theorem Index.measure (left : Index u e i k) (right : Index u f j k)
    (first : First u (num 0) i p) (second : First u (num 0) j q) : p = q := by
  rcases left with ⟨hidden,rfl⟩ | ⟨visible,z,read,rfl⟩
  · have same : j = i := right.boundName
    subst j
    exact Aliases.unique first second
  · rcases right with ⟨_,eq⟩ | ⟨visible',_,_,_⟩
    · exact (disjoint j z eq.symm).elim
    · exact Aliases.coincide (.inr ⟨visible,visible',num 1,
        Assignment.nilValue i,Assignment.nilValue j⟩) first second

private theorem normScope (scope : Norm.EqualScope u v)
    (g : Norm.Graph u (num 0) a d) : Norm.Graph v (num 0) a d := by
  obtain ⟨q,hq⟩ := Norm.total (num 0) a v
  have eq := Norm.uniform scope g hq
  rwa [← eq] at hq

/-- Two sources with the same value key have exactly the same
structural measure, even at different assignments. -/
theorem measureCoincide (wf : WF a)
    (left : Graph u e a d) (right : Graph u f b d)
    (first : Norm.Graph u (num 0) a p) (second : Norm.Graph u (num 0) b q) :
    p = q := by
  let P := fun a => ∀ b u d p q, WF a →
    Graph u e a d → Graph u f b d →
    Norm.Graph u (num 0) a p → Norm.Graph u (num 0) b q → p = q
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply app₁ NormImages.wfDefined <;> apply dt_var
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ Norm.defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ Norm.defGraph <;> first | apply dt_var | apply dt_const
    apply dp_eq <;> apply dt_var
  suffices P a from this b u d p q wf left right first second
  apply strong_induction_on a dp
  intro a ih b u d p q wf left right first second
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with rfl | rfl | ⟨rfl,wi⟩ | ⟨rfl,wi,wj⟩ | ⟨rfl,wj⟩
  · obtain ⟨_,_,rfl,xi,xj⟩ := left.eq
    obtain ⟨m,n,rfl,yi,yj⟩ := right.outputEq
    obtain ⟨_,_,rfl,xi',xj'⟩ := first.eq
    obtain ⟨_,_,rfl,yi',yj'⟩ := second.eq
    rw [xi.measure yi xi' yi',xj.measure yj xj' yj']
  · obtain ⟨_,_,rfl,xi,xj⟩ := left.mem
    obtain ⟨m,n,rfl,yi,yj⟩ := right.outputMem
    obtain ⟨_,_,rfl,xi',xj'⟩ := first.mem
    obtain ⟨_,_,rfl,yi',yj'⟩ := second.mem
    rw [xi.measure yi xi' yi',xj.measure yj xj' yj']
  · obtain ⟨_,rfl,xi⟩ := left.neg
    obtain ⟨m,rfl,yi⟩ := right.outputNeg
    obtain ⟨_,rfl,xi'⟩ := first.neg
    obtain ⟨_,rfl,yi'⟩ := second.neg
    rw [ih i (Choice.negSmall i) m u _ _ _ wi xi yi xi' yi']
  · obtain ⟨_,_,rfl,xi,xj⟩ := left.imp
    obtain ⟨m,n,rfl,yi,yj⟩ := right.outputImp
    obtain ⟨_,_,rfl,xi',xj'⟩ := first.imp
    obtain ⟨_,_,rfl,yi',yj'⟩ := second.imp
    rw [ih i (Choice.leftSmall 3 i j) m u _ _ _ wi xi yi xi' yi',
      ih j (Choice.rightSmall 3 i j) n u _ _ _ wj xj yj xj' yj']
  · obtain ⟨u',_,rfl,au,xj⟩ := left.all
    obtain ⟨n,u'',rfl,au',yj⟩ := right.outputAll
    obtain ⟨v,_,rfl,av,xj'⟩ := first.all
    obtain ⟨v',_,rfl,av',yj'⟩ := second.all
    have oldMoved := yj.changeScope (fun t => (au' t).trans (au t).symm)
    have firstMoved := normScope (fun t => (av t).trans (au t).symm) xj'
    have secondMoved := normScope (fun t => (av' t).trans (au t).symm) yj'
    rw [ih j (Choice.rightSmall 4 i j) n u' _ _ _ wj xj oldMoved
      firstMoved secondMoved]

/-- Dropping the current binder strictly lowers the structural
measure, even though the new value key can be arithmetically larger. -/
theorem bodySmaller (wf : WF a)
    (outer : Norm.Graph u (num 0) (atom 4 i a) r)
    (inner : Norm.Graph u (num 0) a p) : lt p r := by
  obtain ⟨v,d,rfl,adds,body⟩ := outer.all
  obtain ⟨q,hq⟩ := Norm.total (num 0) d u
  have update : Assignment.Change (num 0) i (num 1) (num 0) :=
    ⟨Assignment.nilValue i,fun _ _ _ h => h⟩
  have eq := NormTransport.underBinder wf adds update body inner hq
  have small := normNonincrease (NormImages.formed wf body) hq
  rw [← eq] at small
  exact lt_of_le_of_lt small (Choice.rightSmall 4 i d)

def Family (u r a : M) :=
  WF a ∧ ∃ d, Norm.Graph u (num 0) a d ∧ le d r

theorem familyDefined (u r : M) : Definable (Family u r) := by
  unfold Definable Family
  apply dp_and
  · apply app₁ NormImages.wfDefined <;> apply dt_var
  apply dp_ex
  apply dp_and
  · apply app₄ Norm.defGraph <;> first | apply dt_var | apply dt_const
  unfold le
  apply dp_or
  · apply dp_lt
    · apply dt_var
    · apply dt_const
  · apply dp_eq
    · apply dt_var
    · apply dt_const

theorem Family.neg (h : Family u r (Choice.negCode a)) : Family u r a := by
  obtain ⟨wf,d,g,small⟩ := h
  obtain ⟨c,rfl,child⟩ := g.neg
  exact ⟨NormImages.wfNeg wf,c,child,
    .inl (lt_of_lt_of_le (Choice.negSmall c) small)⟩

theorem Family.imp (h : Family u r (atom 3 a b)) :
    Family u r a ∧ Family u r b := by
  obtain ⟨wf,d,g,small⟩ := h
  obtain ⟨c,q,rfl,left,right⟩ := g.imp
  have children := NormImages.wfImp wf
  exact ⟨⟨children.1,c,left,.inl (lt_of_lt_of_le (Choice.leftSmall 3 c q) small)⟩,
    ⟨children.2,q,right,.inl (lt_of_lt_of_le (Choice.rightSmall 3 c q) small)⟩⟩

theorem Family.body (h : Family u r (atom 4 i a)) :
    ∃ p, Norm.Graph u (num 0) a p ∧ lt p r := by
  obtain ⟨wf,q,g,small⟩ := h
  obtain ⟨p,hp⟩ := Norm.total (num 0) a u
  exact ⟨p,hp,lt_of_lt_of_le (bodySmaller (NormImages.wfAll wf) g hp) small⟩

#print axioms normNonincrease
#print axioms measureCoincide
#print axioms bodySmaller
#print axioms Family.body
end LTF.RULES.Key
