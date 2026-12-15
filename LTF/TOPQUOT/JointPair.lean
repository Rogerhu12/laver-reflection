import LTF.TOPQUOT.JointDemand

/-! Arithmetic is allowed to read arbitrary simultaneous finite
approximations, while the chosen branches are both definable. The
finite approximations exported here are the actual bit predicates. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.DESCENT LTF.TOP3
open LTF.RULES.LongTrial (Counter)
variable {M : Type} [Ops M] [IsPA M] {b a D q bound : M}
  {Q : M → (M → Prop) → (M → Prop) → Prop}

def Together (V F : M → Prop) (Q : M → (M → Prop) → (M → Prop) → Prop) :=
  ∀ n, ∃ k U W, lt n k ∧ Q k U W ∧
    (∀ i, lt i n → (V i ↔ U i)) ∧ (∀ i, lt i n → (F i ↔ W i))

theorem Coupled.together {V F : M → Prop} (s : Coupled V F Q) : Together V F Q := by
  intro n
  obtain ⟨k,u,v,h,p,r,t⟩ := s n
  exact ⟨k,bit u,bit v,h,p,r,t⟩

theorem pairModel (dQ : Definable₄ (fun k v f (_ : M) => Q k (bit v) (bit f)))
    (atTable : Realizes D bound Q)
    (fail : sat (High.args b a D) I.datum.fails) (c : Counter b a D q) :
    ∃ (V F : M → Prop) (d : Definable V) (t : Trial.Truth V) (a : Trial.Atomic V)
      (L : Kit (ofTrial d t a).raw), Definable F ∧ TOPJOIN.Common D V ∧
      Together V F Q ∧ Ambient L.world ∧ PowerRows L.world.mem := by
  have defQ : RULES.Definable₃ (fun k v f : M => Q k (bit v) (bit f)) :=
    app₄ dQ (dt_var 0) (dt_var 1) (dt_var 2) (dt_var 0)
  obtain ⟨V,F,d,t,h,df,⟨L⟩,marks,s⟩ :=
    jointKit (Q := Q) defQ (fromCounter atTable fail c)
  exact ⟨V,F,d,t,h,L,df,marks,s.together,L.ambient,L.powerRows⟩

#print axioms pairModel
end LTF.TOPQUOT
