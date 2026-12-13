import LTF.A.SubUnique
import LTF.A.FormationModel

/-!
# Scope of substitution results in every PA model

A certificate gives a well-scoped output at its recorded depth. The
induction variable is the output code. This keeps the scope bound stable
under descent to the right child of a quantifier. A free variable may
become a numeral with the same output code, so each induction step proves
the numeral case before using it in the term case.
-/
namespace LTF.A.Model.Inst
variable {M : Type} [Ops M] {a s t u B x d y : M}

private def Scoped (s t u B y : M) : Prop :=
  ∀ d, lt (add y d) B →
    (∀ x, Has s (num 0) x d y → mark t y d) ∧
    (∀ x, Has s (num 1) x d y → mark t y d) ∧
    (∀ x, Has s (num 2) x d y → mark u y d)

private theorem scoped_def (s t u B : M) : Definable (Scoped s t u B) := by
  unfold Definable Scoped Has key
  repeat' first | apply dp_mark | apply dp_bit | apply dt_pair | apply dt_var
                | apply dt_const | apply dt_add | apply dp_lt | apply dp_and
                | apply dp_imp | apply dp_all

variable [IsPA M]

private theorem close_node {k : Nat} {l r : M} (cl : Grammar.Closed B t u)
    (h : lt (add (node k l r) d) B) :
    (Grammar.TermStep t (node k l r) d l r → mark t (node k l r) d) ∧
    (Grammar.BdStep t u (node k l r) d l r → mark u (node k l r) d) :=
  cl _ (lt_of_le_of_lt (le_add_right _ _) h) _ (lt_of_le_of_lt (le_add_left _ _) h) h
    _ (node_left ..) _ (node_right ..)

private theorem below {z : M} (hz : lt z y) (h : lt (add y d) B) :
    lt (add z d) B :=
  lt_trans (add_lt_add_right hz _) h

private theorem below_binder {z : M} (hz : lt z y) (h : lt (add y d) B) :
    lt (add z (S d)) B := by
  rw [add_succ, ← succ_add]
  exact lt_of_le_of_lt (add_le_add_right (succ_le_of_lt hz) d) h

private theorem scope_num (v : Valid a s) (cl : Grammar.Closed B t u)
    (ih : ∀ z, lt z y → Scoped s t u B z)
    (h : lt (add y d) B) (m : Has s (num 0) x d y) : mark t y d := by
  have f : NS s x d y := by simpa [Step,num_inj] using v _ _ _ _ m
  rcases f with ⟨_,rfl⟩ | ⟨i,z,_,rfl,mz⟩
  · exact (close_node cl h).1 (.inl rfl)
  · have p := (ih _ (node_left ..) d (below (node_left ..) h)).1 i mz
    exact (close_node cl h).1 (.inr (.inr ⟨p,.inl rfl⟩))

private theorem scope_term (v : Valid a s) (cl : Grammar.Closed B t u)
    (ih : ∀ z, lt z y → Scoped s t u B z)
    (h : lt (add y d) B) (m : Has s (num 1) x d y) : mark t y d := by
  have f : TS a s x d y := by simpa [Step,num_inj] using v _ _ _ _ m
  rcases f with ⟨i,rfl,g⟩ | ⟨rfl,rfl⟩ | ⟨i,z,_,rfl,mz⟩ |
    ⟨i,j,l,r,_,rfl,f,g⟩ | ⟨i,j,l,r,_,rfl,f,g⟩ | ⟨i,j,l,r,_,rfl,f,g⟩
  · rcases g with ⟨hi,rfl⟩ | ⟨_,_,_,_,hm⟩
    · exact (close_node cl h).1 (.inr (.inl ⟨hi,rfl⟩))
    · exact scope_num v cl ih h hm
  · exact (close_node cl h).1 (.inl rfl)
  · have p := (ih _ (node_left ..) d (below (node_left ..) h)).2.1 i mz
    exact (close_node cl h).1 (.inr (.inr ⟨p,.inl rfl⟩))
  all_goals
    rw [add_zero] at g
    have pl := (ih _ (node_left ..) d (below (node_left ..) h)).2.1 i f
    have pr := (ih _ (node_right ..) d (below (node_right ..) h)).2.1 j g
    refine (close_node cl h).1 (.inr (.inr ⟨pl,.inr ⟨pr,?_⟩⟩))
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private theorem scope_bd (v : Valid a s) (cl : Grammar.Closed B t u)
    (ih : ∀ z, lt z y → Scoped s t u B z)
    (h : lt (add y d) B) (m : Has s (num 2) x d y) : mark u y d := by
  have f : BS s x d y := by simpa [Step,num_inj] using v _ _ _ _ m
  rcases f with ⟨rfl,rfl⟩ | ⟨i,j,l,r,_,rfl,f,g⟩ | ⟨i,j,l,r,_,rfl,f,g⟩ |
    ⟨i,j,l,r,_,rfl,f,g⟩ | ⟨i,j,l,r,_,rfl,f,g⟩ |
    ⟨i,j,l,r,_,rfl,f,g⟩ | ⟨i,j,l,r,_,rfl,f,g⟩
  · exact (close_node cl h).2 (.inl rfl)
  all_goals
    have left := ih _ (node_left ..) d (below (node_left ..) h)
    have right := ih _ (node_right ..)
    apply (close_node cl h).2
    apply Or.inr
  · rw [add_zero] at g
    exact .inl ⟨⟨left.2.1 i f,(right d (below (node_right ..) h)).2.1 j g⟩,.inl rfl⟩
  · rw [add_zero] at g
    exact .inl ⟨⟨left.2.1 i f,(right d (below (node_right ..) h)).2.1 j g⟩,.inr rfl⟩
  · rw [add_zero] at g
    exact .inr (.inl ⟨⟨left.2.2 i f,(right d (below (node_right ..) h)).2.2 j g⟩,.inl rfl⟩)
  · rw [add_zero] at g
    exact .inr (.inl ⟨⟨left.2.2 i f,(right d (below (node_right ..) h)).2.2 j g⟩,.inr rfl⟩)
  · have pr := (right (S d) (below_binder (node_right ..) h)).2.2 j g
    exact .inr (.inr ⟨⟨left.2.1 i f,pr⟩,.inl rfl⟩)
  · have pr := (right (S d) (below_binder (node_right ..) h)).2.2 j g
    exact .inr (.inr ⟨⟨left.2.1 i f,pr⟩,.inr rfl⟩)

private theorem scoped_all (v : Valid a s) (cl : Grammar.Closed B t u) (y : M) :
    Scoped s t u B y := by
  apply strong_induction_on y (scoped_def s t u B)
  intro z ih j hj
  exact ⟨fun _ => scope_num v cl ih hj, fun _ => scope_term v cl ih hj,
    fun _ => scope_bd v cl ih hj⟩

/-- The resulting numeral is a term at the given depth. -/
theorem numeral_scoped (h : Cert a (num 0) x d y) (hy : lt (add y d) B)
    (cl : Grammar.Closed B t u) : mark t y d := by
  obtain ⟨s,v,m⟩ := h
  exact (scoped_all v cl y d hy).1 x m

/-- The resulting term is in every closed judgment system at this depth. -/
theorem term_scoped (h : Cert a (num 1) x d y) (hy : lt (add y d) B)
    (cl : Grammar.Closed B t u) : mark t y d := by
  obtain ⟨s,v,m⟩ := h
  exact (scoped_all v cl y d hy).2.1 x m

/-- The resulting bounded formula is well scoped for d variable slots,
whether or not every slot occurs. -/
theorem cert_scoped (h : Cert a (num 2) x d y) (hy : lt (add y d) B) :
    Grammar.Recognized B y d := by
  obtain ⟨s,v,m⟩ := h
  intro t _ u _ cl
  exact (scoped_all v cl y d hy).2.2 x m

end LTF.A.Model.Inst
