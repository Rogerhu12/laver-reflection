import LTF.A.SubUnique
import LTF.H.Total

/-! Simultaneous interpretation of the term and numeral certificates
of the arithmetic substitution graph. Neither syntax nor environments
are bounded by a metatheoretic natural number. -/
namespace LTF.H6.Special
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.A.Model.Inst (Has key)
variable {M : Type} [Ops M] {a d s x y r e u v : M}

def Aligned (a d r e : M) :=
  (∀ i, lt i d → ∃ x, Gets r i x ∧ Gets e i x) ∧
  (∀ j x, Gets a j x → Gets r (add d j) x)

def Computes (x r v : M) := Large (fun B => TB B x r v)
def EqualTerms (x r y e : M) := ∃ v, Computes x r v ∧ Computes y e v

private def NatOK (s x : M) :=
  ∀ d y e, Has s (num 0) x d y → Computes y e x

private def TermOK (a s x : M) :=
  ∀ d y r e, Has s (num 1) x d y → Aligned a d r e → EqualTerms x r y e

private theorem natDef (s : M) : Definable (NatOK s) := by
  unfold Definable NatOK Has key Computes Large
  repeat' first
    | apply dp_bit | apply dp_tb | apply dt_pair | apply dt_const | apply dt_var
    | apply dp_imp | apply dp_all | apply dp_lt | apply dp_ex

private theorem termDef (a s : M) : Definable (TermOK a s) := by
  unfold Definable TermOK Has key Aligned Gets EqualTerms Computes Large
  repeat' first
    | apply H.dp_drops | apply dp_bit | apply dp_tb
    | apply dt_pair | apply dt_add | apply dt_pow | apply dt_mul | apply dt_const | apply dt_var
    | apply dp_imp | apply dp_all | apply dp_lt | apply dp_ex | apply dp_and

variable [IsPA M]

theorem cons (h : Aligned a d r e) (z : M) :
    Aligned a (S d) (pair z r) (pair z e) := by
  constructor
  · intro i hi
    rcases zero_or_succ i with rfl|⟨i,rfl⟩
    · exact ⟨z,gets_first _ _,gets_first _ _⟩
    have l : lt i d := by
      apply Classical.byContradiction
      intro bad
      exact not_lt_of_le (add_le_add_right (le_of_not_lt bad) (num 1)) hi
    obtain ⟨x,p,q⟩ := h.1 i l
    exact ⟨x,gets_next _ p,gets_next _ q⟩
  · intro j x g
    rw [succ_add]
    exact gets_next _ (h.2 j x g)

theorem root (a : M) : Aligned a (num 0) a (num 0) := by
  refine ⟨fun i d => (not_lt_zero i d).elim,?_⟩
  intro j x g
  rw [zero_add]
  exact g

private theorem leaf (t : M) (p : ∀ R, TStep R r x v t t t t) : Computes x r v := by
  apply (((Large.bound x).both (Large.bound v)).both (Large.bound t)).map
  rintro B ⟨⟨hx,hv⟩,ht⟩
  exact tb_step hx hv ht ht ht ht (p _)

private theorem zero (r : M) : Computes (node 1 (num 0) (num 0)) r (num 0) :=
  leaf (num 0) (fun _ => .inl ⟨rfl,rfl⟩)

private theorem variableAt {i : M} (g : Gets r i v) :
    Computes (node 0 i (num 0)) r v :=
  leaf i (fun _ => .inr (.inl ⟨rfl,g⟩))

private theorem step (h : Computes x r v) : Computes (node 2 x (num 0)) r (S v) := by
  apply (((Large.bound (node 2 x (num 0))).both (Large.bound (S v))).both h).map
  rintro B ⟨⟨hc,hv⟩,q⟩
  exact tb_step hc hv q.1 q.1 q.2.1 q.2.1 (.inr (.inr ⟨q,.inl ⟨rfl,rfl⟩⟩))

private theorem op {w : M} (k : Nat) (f : M → M → M)
    (p : ∀ z t, (k = 3 ∧ f z t = add z t) ∨ (k = 4 ∧ f z t = mul z t) ∨
      k = 5 ∧ f z t = pow z t)
    (c : Computes x r v) (b : Computes y r w) :
    Computes (node k x y) r (f v w) := by
  apply (((Large.bound (node k x y)).both (Large.bound (f v w))).both (c.both b)).map
  rintro B ⟨⟨hc,hv⟩,q,z⟩
  refine tb_step hc hv q.1 z.1 q.2.1 z.2.1 (.inr (.inr ⟨q,.inr ⟨z,?_⟩⟩))
  rcases p v w with ⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩
  · exact .inl ⟨rfl,g⟩
  · exact .inr (.inl ⟨rfl,g⟩)
  · exact .inr (.inr ⟨rfl,g⟩)

private theorem joinTerms {z t : M} (k : Nat) (f : M → M → M)
    (p : ∀ i j, (k = 3 ∧ f i j = add i j) ∨ (k = 4 ∧ f i j = mul i j) ∨
      k = 5 ∧ f i j = pow i j)
    (u : EqualTerms x r y e) (v : EqualTerms z r t e) :
    EqualTerms (node k x z) r (node k y t) e := by
  obtain ⟨i,hx,hy⟩ := u
  obtain ⟨j,hz,ht⟩ := v
  exact ⟨_,op k f p hx hz,op k f p hy ht⟩

private theorem numerals (valid : Inst.Valid a s) (x : M) : NatOK s x := by
  apply strong_induction_on x (natDef s)
  intro z ih d y e h
  have g := valid _ _ _ _ h
  simp [Inst.Step,num_inj] at g
  rcases g with ⟨rfl,rfl⟩|⟨i,t,rfl,rfl,k⟩
  · exact zero _
  · exact step (ih i (lt_succ_self _) d t e k)

private theorem terms (valid : Inst.Valid a s) (x : M) : TermOK a s x := by
  apply strong_induction_on x (termDef a s)
  intro z ih d y r e h align
  have g := valid _ _ _ _ h
  simp [Inst.Step,num_inj] at g
  rcases g with ⟨i,rfl,⟨l,rfl⟩|⟨j,t,rfl,u,b⟩⟩|⟨rfl,rfl⟩|⟨i,t,rfl,rfl,c⟩|
    ⟨i,j,l,m,rfl,rfl,c,b⟩|⟨i,j,l,m,rfl,rfl,c,b⟩|⟨i,j,l,m,rfl,rfl,c,b⟩
  · obtain ⟨v,p,q⟩ := align.1 _ l
    exact ⟨v,variableAt p,variableAt q⟩
  · exact ⟨t,variableAt (align.2 _ _ u),numerals valid t d y e b⟩
  · exact ⟨_,zero _,zero _⟩
  · obtain ⟨v,p,q⟩ := ih i (node_left ..) _ _ _ _ c align
    exact ⟨_,step p,step q⟩
  all_goals rw [add_zero] at b
  · exact joinTerms 3 add (fun _ _ => .inl ⟨rfl,rfl⟩)
      (ih i (node_left ..) _ _ _ _ c align) (ih j (node_right ..) _ _ _ _ b align)
  · exact joinTerms 4 mul (fun _ _ => .inr (.inl ⟨rfl,rfl⟩))
      (ih i (node_left ..) _ _ _ _ c align) (ih j (node_right ..) _ _ _ _ b align)
  · exact joinTerms 5 pow (fun _ _ => .inr (.inr ⟨rfl,rfl⟩))
      (ih i (node_left ..) _ _ _ _ c align) (ih j (node_right ..) _ _ _ _ b align)

theorem evalTerms (valid : Inst.Valid a s) (c : Has s (num 1) x d y)
    (g : Aligned a d r e) : EqualTerms x r y e :=
  terms valid x _ _ _ _ c g

#print axioms evalTerms
end LTF.H6.Special
