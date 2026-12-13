import LTF.A.SubUnique
import LTF.A.AssignmentAccess
import LTF.A.TapeRule

/-!
# From a substitution certificate to the four sequence instructions

The suffix instruction consumes one cell of the original assignment.
The three syntax instructions are treated by simultaneous strong induction
on the output code in the PA model. At a free variable the resulting
numeral consumes no output decrease, so its instruction is derived first.
-/
namespace LTF.A.Model.Sequence
open Inst (Has Cert NS TS BS Step)
variable {M : Type} [Ops M] {P : M → Prop}

private def Replay (P : M → Prop) (a s y : M) : Prop :=
  ∀ d x, (Has s (num 0) x d y → P (tag 1 [x,y])) ∧
    (Has s (num 1) x d y → P (tag 2 [a,d,x,y])) ∧
    (Has s (num 2) x d y → P (tag 3 [a,d,x,y]))

private theorem replay_def (hd : Definable P) (a s : M) : Definable (Replay P a s) := by
  unfold Definable Replay Has Inst.key tag
  simp only [List.foldr]
  repeat' first | apply dp_bit | apply dt_pair | apply dt_var | apply dt_const
                | apply dp_and | apply dp_imp | apply dp_all | apply app₁ hd

private def SuffixRow (P : M → Prop) (i : M) :=
  ∀ a b, Drops a i b → P (tag 0 [a,i,b])

private theorem suffixRow_def (hd : Definable P) : Definable (SuffixRow P) := by
  unfold Definable SuffixRow Drops DropClosed tag
  simp only [List.foldr]
  repeat' first | apply dp_mark | apply dt_pair | apply dt_var | apply dt_const
                | apply dt_add | apply dt_pow | apply dp_lt | apply dp_and
                | apply dp_imp | apply dp_all | apply app₁ hd

variable [IsPA M] {a b s x d y i : M}

/-- Shorten the original assignment when the index is a successor. -/
theorem of_drops (hd : Definable P) (emit : ∀ z, Rule P z → P z)
    (h : Drops a i b) : P (tag 0 [a,i,b]) := by
  suffices f : SuffixRow P i from f a b h
  apply induction_on i (suffixRow_def hd)
  · intro u v huv
    exact emit _ (.inl ⟨u,num 0,v,rfl,.inl ⟨rfl,(drops_zero.mp huv).symm⟩⟩)
  · intro j ih u v huv
    obtain ⟨k,t,_,he⟩ := get_of_drop huv (zero_lt_succ j)
    have e := (drops_zero.mp he).symm
    rw [e] at huv
    exact emit _ (.inl ⟨u,S j,v,rfl,.inr ⟨k,t,j,e,rfl,ih t v (drops_cons_iff.mp huv)⟩⟩)

private theorem replay_num (emit : ∀ z, Rule P z → P z)
    (v : Inst.Valid a s) (ih : ∀ z, lt z y → Replay P a s z)
    (h : Has s (num 0) x d y) : P (tag 1 [x,y]) := by
  have st : NS s x d y := by simpa [Step,num_inj] using v _ _ _ _ h
  apply emit
  refine .inr (.inl ⟨x,y,rfl,?_⟩)
  rcases st with g | ⟨w,u,hx,rfl,hu⟩
  · exact .inl g
  · exact .inr ⟨w,u,hx,rfl,(ih u (node_left ..) d w).1 hu⟩

private theorem replay_term (hd : Definable P) (emit : ∀ z, Rule P z → P z)
    (v : Inst.Valid a s) (ih : ∀ z, lt z y → Replay P a s z)
    (h : Has s (num 1) x d y) : P (tag 2 [a,d,x,y]) := by
  have st : TS a s x d y := by simpa [Step,num_inj] using v _ _ _ _ h
  apply emit
  refine .inr (.inr (.inl ⟨a,d,x,y,rfl,?_⟩))
  rcases st with ⟨k,hx,hk⟩ | g | ⟨u,w,hx,rfl,hw⟩ |
    ⟨u,w,l,r,hx,rfl,f,g⟩ | ⟨u,w,l,r,hx,rfl,f,g⟩ | ⟨u,w,l,r,hx,rfl,f,g⟩
  · refine .inl ⟨k,hx,?_⟩
    rcases hk with hk | ⟨j,z,hj,⟨t,_,ht⟩,m⟩
    · exact .inl hk
    · exact .inr ⟨j,z,hj,⟨t,of_drops hd emit ht⟩,replay_num emit v ih m⟩
  · exact .inr (.inl g)
  · exact .inr (.inr (.inl ⟨u,w,hx,rfl,(ih w (node_left ..) d u).2.1 hw⟩))
  all_goals
    rw [add_zero] at g
    refine .inr (.inr (.inr ⟨u,w,l,r,(ih l (node_left ..) d u).2.1 f,
      (ih r (node_right ..) d w).2.1 g,?_⟩))
  · exact .inl ⟨hx,rfl⟩
  · exact .inr (.inl ⟨hx,rfl⟩)
  · exact .inr (.inr ⟨hx,rfl⟩)

private theorem replay_bd (emit : ∀ z, Rule P z → P z)
    (v : Inst.Valid a s) (ih : ∀ z, lt z y → Replay P a s z)
    (h : Has s (num 2) x d y) : P (tag 3 [a,d,x,y]) := by
  have st : BS s x d y := by simpa [Step,num_inj] using v _ _ _ _ h
  apply emit
  refine .inr (.inr (.inr ⟨a,d,x,y,rfl,?_⟩))
  rcases st with g | ⟨u,w,l,r,hx,rfl,f,g⟩ | ⟨u,w,l,r,hx,rfl,f,g⟩ |
    ⟨u,w,l,r,hx,rfl,f,g⟩ | ⟨u,w,l,r,hx,rfl,f,g⟩ |
    ⟨u,w,l,r,hx,rfl,f,g⟩ | ⟨u,w,l,r,hx,rfl,f,g⟩
  · exact .inl g
  all_goals
    refine .inr ⟨u,w,l,r,?_⟩
    have il := ih l (node_left ..) d u
    have ir := ih r (node_right ..)
  · rw [add_zero] at g
    exact .inl ⟨.inl ⟨hx,rfl⟩,il.2.1 f,(ir d w).2.1 g⟩
  · rw [add_zero] at g
    exact .inl ⟨.inr ⟨hx,rfl⟩,il.2.1 f,(ir d w).2.1 g⟩
  · rw [add_zero] at g
    exact .inr (.inl ⟨.inl ⟨hx,rfl⟩,il.2.2 f,(ir d w).2.2 g⟩)
  · rw [add_zero] at g
    exact .inr (.inl ⟨.inr ⟨hx,rfl⟩,il.2.2 f,(ir d w).2.2 g⟩)
  · exact .inr (.inr ⟨.inl ⟨hx,rfl⟩,il.2.1 f,(ir (S d) w).2.2 g⟩)
  · exact .inr (.inr ⟨.inr ⟨hx,rfl⟩,il.2.1 f,(ir (S d) w).2.2 g⟩)

private theorem replay (hd : Definable P) (emit : ∀ z, Rule P z → P z)
    (v : Inst.Valid a s) (y : M) : Replay P a s y := by
  apply strong_induction_on y (replay_def hd a s)
  intro z ih j u
  exact ⟨replay_num emit v ih,replay_term hd emit v ih,replay_bd emit v ih⟩

/-- A definable predicate closed under the four instructions contains the
row of every internally certified bounded-formula substitution. -/
theorem of_cert (hd : Definable P) (emit : ∀ z, Rule P z → P z)
    {a x d y : M} (h : Inst.Cert a (num 2) x d y) : P (tag 3 [a,d,x,y]) := by
  obtain ⟨t,v,m⟩ := h
  exact (replay hd emit v y d x).2.2 m

end LTF.A.Model.Sequence
