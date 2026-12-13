import LTF.H6.SubTerms

/-! Truth bits are compared at the very same cutoff in the very same
closed table, with no compositionality assumption for arbitrary codes. -/
namespace LTF.H6.Special
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.A.Model.Inst (Has key)
variable {M : Type} [Ops M] {a d s x y r e u v t z : M}

def Sync (x r y e B : M) :=
  (lt x B ∧ lt r B) ∧ (lt y B ∧ lt e B) ∧
  ∀ s u, Closed B s u → mark s x r ∧ mark s y e ∧ (mark u x r ↔ mark u y e)

def Same (x r y e : M) := Large (Sync x r y e)

private def Correct (a s x : M) :=
  ∀ d y r e, Has s (num 2) x d y → Aligned a d r e → Same x r y e

private theorem corrDef (a s : M) : Definable (Correct a s) := by
  unfold Definable Correct Has key Aligned Gets Same Large Sync
  repeat' first
    | apply dp_closed | apply H.dp_drops | apply dp_mark | apply dp_bit
    | apply dt_pair | apply dt_add | apply dt_pow | apply dt_mul | apply dt_const | apply dt_var
    | apply dp_imp | apply dp_all | apply dp_lt | apply dp_ex | apply dp_and | apply dp_iff

private theorem sons (x r y e : M) :
    Definable₂ (fun i => Sync x (pair i r) y (pair i e)) := by
  unfold Definable₂ Sync
  repeat' first
    | apply dp_closed | apply dp_mark | apply dt_pair | apply dt_const | apply dt_var
    | apply dp_imp | apply dp_all | apply dp_lt | apply dp_and | apply dp_iff

variable [IsPA M]

private theorem prepare (x r y e : M) :
    Large (fun B => (lt x B ∧ lt r B) ∧ (lt y B ∧ lt e B)) :=
  ((Large.bound _).both (Large.bound _)).both ((Large.bound _).both (Large.bound _))

private theorem absurdity (r e : M) :
    Same (node 10 (num 0) (num 0)) r (node 10 (num 0) (num 0)) e := by
  apply (prepare (node 10 (num 0) (num 0)) r (node 10 (num 0) (num 0)) e).map
  rintro B ⟨l,k⟩
  refine ⟨l,k,fun _ _ cl => ?_⟩
  obtain ⟨p,ep⟩ := (cl _ l.2).1 l.1
  obtain ⟨q,eq⟩ := (cl _ k.2).1 k.1
  exact ⟨p,q,ep.trans eq.symm⟩

private theorem atomic (k : Nat) (test : k = 6 ∨ k = 7)
    (f : EqualTerms x r y e) (g : EqualTerms t r z e) :
    Same (node k x t) r (node k y z) e := by
  obtain ⟨v,fx,fy⟩ := f
  obtain ⟨w,gt,gz⟩ := g
  apply ((prepare (node k x t) r (node k y z) e).both
    ((fx.both fy).both (gt.both gz))).map
  rintro B ⟨⟨l,m⟩,⟨p,q⟩,c,d⟩
  refine ⟨l,m,fun s u cl => ?_⟩
  have left := ((cl r l.2).2 x p.1 t c.1).1 v w p c
  have right := ((cl e m.2).2 y q.1 z d.1).1 v w q d
  rcases test with rfl|rfl
  · exact ⟨(left.1 l.1).1,(right.1 m.1).1,(left.1 l.1).2.trans (right.1 m.1).2.symm⟩
  · exact ⟨(left.2 l.1).1,(right.2 m.1).1,(left.2 l.1).2.trans (right.2 m.1).2.symm⟩

private theorem prop (k : Nat) (test : k = 8 ∨ k = 9)
    (f : Same x r y e) (g : Same t r z e) :
    Same (node k x t) r (node k y z) e := by
  apply ((prepare (node k x t) r (node k y z) e).both (Large.both f g)).map
  rintro B ⟨⟨l,m⟩,p,q⟩
  refine ⟨l,m,fun s u cl => ?_⟩
  obtain ⟨hx,hy,ef⟩ := p.2.2 s u cl
  obtain ⟨ht,hz,eg⟩ := q.2.2 s u cl
  have left := ((cl r l.2).2 x p.1.1 t q.1.1).2.1 hx ht
  have right := ((cl e m.2).2 y p.2.1.1 z q.2.1.1).2.1 hy hz
  rcases test with rfl|rfl
  · exact ⟨(left.1 l.1).1,(right.1 m.1).1,(left.1 l.1).2.trans
      ((imp_congr ef eg).trans (right.1 m.1).2.symm)⟩
  · exact ⟨(left.2 l.1).1,(right.2 m.1).1,(left.2 l.1).2.trans
      ((and_congr ef eg).trans (right.2 m.1).2.symm)⟩

private theorem bind (k : Nat) (test : k = 11 ∨ k = 12)
    (f : EqualTerms x r y e) (g : ∀ i, Same t (pair i r) z (pair i e)) :
    Same (node k x t) r (node k y z) e := by
  obtain ⟨v,fx,fy⟩ := f
  have parts := collect (S v) (fun i => Sync t (pair i r) z (pair i e)) (sons ..) g
  apply ((prepare (node k x t) r (node k y z) e).both ((fx.both fy).both parts)).map
  rintro B ⟨⟨l,m⟩,⟨p,q⟩,children⟩
  refine ⟨l,m,fun s u cl => ?_⟩
  have ready := children _ (zero_lt_succ v)
  have left := ((cl r l.2).2 x p.1 t ready.1.1).2.2 v p
    (fun i h => ⟨(children i h).1.2,((children i h).2.2 s u cl).1⟩)
  have right := ((cl e m.2).2 y q.1 z ready.2.1.1).2.2 v q
    (fun i h => ⟨(children i h).2.1.2,((children i h).2.2 s u cl).2.1⟩)
  have eq (i) (h : lt i v) :=
    ((children i (lt_succ.mpr (.inl h))).2.2 s u cl).2.2
  rcases test with rfl|rfl
  · exact ⟨(left.1 l.1).1,(right.1 m.1).1,(left.1 l.1).2.trans
      ((forall_congr' fun i => imp_congr_ctx Iff.rfl (eq i)).trans (right.1 m.1).2.symm)⟩
  · exact ⟨(left.2 l.1).1,(right.2 m.1).1,(left.2 l.1).2.trans
      ((exists_congr fun i => and_congr_right (eq i)).trans (right.2 m.1).2.symm)⟩

private theorem allCodes (valid : Inst.Valid a s) (x : M) : Correct a s x := by
  apply strong_induction_on x (corrDef a s)
  intro w ih d y r e h align
  have g := valid _ _ _ _ h
  simp [Inst.Step,num_inj] at g
  rcases g with ⟨rfl,rfl⟩|⟨i,j,l,m,rfl,rfl,c,b⟩|⟨i,j,l,m,rfl,rfl,c,b⟩|
    ⟨i,j,l,m,rfl,rfl,c,b⟩|⟨i,j,l,m,rfl,rfl,c,b⟩|
    ⟨i,j,l,m,rfl,rfl,c,b⟩|⟨i,j,l,m,rfl,rfl,c,b⟩
  · exact absurdity _ _
  · rw [add_zero] at b
    exact atomic 6 (.inl rfl) (evalTerms valid c align) (evalTerms valid b align)
  · rw [add_zero] at b
    exact atomic 7 (.inr rfl) (evalTerms valid c align) (evalTerms valid b align)
  · rw [add_zero] at b
    exact prop 8 (.inl rfl) (ih i (node_left ..) d l r e c align)
      (ih j (node_right ..) d m r e b align)
  · rw [add_zero] at b
    exact prop 9 (.inr rfl) (ih i (node_left ..) d l r e c align)
      (ih j (node_right ..) d m r e b align)
  · exact bind 11 (.inl rfl) (evalTerms valid c align)
      (fun z => ih j (node_right ..) _ m _ _ b (cons align z))
  · exact bind 12 (.inr rfl) (evalTerms valid c align)
      (fun z => ih j (node_right ..) _ m _ _ b (cons align z))

theorem substitution (cert : Inst.Cert a (num 2) x d y)
    (align : Aligned a d r e) : Same x r y e := by
  obtain ⟨s,valid,h⟩ := cert
  exact allCodes valid x d y r e h align

#print axioms substitution
end LTF.H6.Special
