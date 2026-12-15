import LTF.TOP3.PayBlock
import LTF.A.InstanceTotal

/-! T3-R. Retain the witnesses of an arbitrary true arithmetic payload
while removing the parameter suffix. The checked substitution graph
transports exactly the old truth bit to its actual closed instance. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.H6
open LTF.A.Model.Cutoff
variable {M : Type} [Ops M] [IsPA M] {a d e x y z : M}

theorem dropParameters (a d z : M) (h : Drops z d a) :
    ∃ e, Drops e d (num 0) ∧ Special.Aligned a d z e := by
  let P := fun j : M => ∀ t, Drops t j a →
    ∃ e, Drops e j (num 0) ∧ Special.Aligned a j t e
  have dp : Definable P := by
    unfold P Definable Special.Aligned Gets
    repeat' first
      | apply H.dp_drops
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply dt_add
      | apply dp_lt
      | apply dp_and
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
  have all : P d := by
    apply induction_on d dp
    · intro t ht
      rw [← drops_zero.mp ht]
      exact ⟨num 0,drops_start _,Special.root a⟩
    · intro j ih t ht
      obtain ⟨v,u,_,first⟩ := get_of_drop ht (zero_lt_succ j)
      have eq : pair v u = t := drops_zero.mp first
      rw [← eq] at ht ⊢
      obtain ⟨e,he,align⟩ := ih u (drops_cons_iff.mp ht)
      exact ⟨pair v e,drops_next v he,Special.cons align v⟩
  exact all z h

theorem sameForward (sync : Special.Same x z y e) (h : Holds x z) : Holds y e := by
  refine SUPPLY.Numeric.sameBackward ?_ h
  apply Large.map sync
  intro B s
  refine ⟨s.2.1,s.1,?_⟩
  intro u v cl
  have bit := s.2.2 u v cl
  exact ⟨bit.2.1,bit.1,bit.2.2.symm⟩

theorem trueInstance (cert : Inst.Cert a (num 2) x d y)
    (drop : Drops z d a) (h : Holds x z) :
    I.Translate.PrefixPA.Accept d y (num 0) := by
  obtain ⟨e,he,align⟩ := dropParameters a d z drop
  exact ⟨e,he,sameForward (Special.substitution cert align) h⟩

theorem ordinaryStart (K : Signs.Kernels M) (τ : Fin 3 → M)
    (shape : sat τ (A.Outer.shape (.var 2) (.var 1)))
    (yes : sat τ I.datum.truth) : Opens τ := by
  obtain ⟨l,len,formed⟩ := (sat_shape ..).mp shape
  obtain ⟨d,x,y,h,cert⟩ := Inst.internal_total len formed
  obtain ⟨z,d',x',head,drop,bit⟩ := (H.implementation_truth τ).mp yes
  have orig : τ 2 = pair d x := h
  have same := pair_inj (head.symm.trans orig)
  rw [same.1] at drop
  rw [same.2] at bit
  have closed := trueInstance cert drop bit
  obtain ⟨p,pr,f⟩ := Signs.realize K (Inst.closed_result cert) closed
  refine ⟨_,_,pair d y,y,p,orig,?_,rfl,pr,f⟩
  rw [Binders.InstanceAt,sat_instanceGraph]
  exact ⟨l,len,formed,d,x,y,orig,rfl,cert⟩

#print axioms trueInstance
#print axioms ordinaryStart
end LTF.TOP3.High
