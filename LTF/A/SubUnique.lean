import LTF.A.SubRelation
import LTF.A.TermUnique
import LTF.A.DefTerm

/-!
# Uniqueness of simultaneous instantiation in every model of PA

Two finite supports can use different auxiliary judgments. First compare
numeral expansions by induction on the number being represented. Then compare
the source trees by strong induction on the code, uniformly in the depth.
This separation allows a variable to be replaced by a numeral whose input is
larger than the entire source tree. Neither source codes nor the two supports
are required to be standard numbers.
-/
namespace LTF.A.Model.Inst
variable {M : Type} [Ops M] {a s t x d y y' : M}

private def NAgree (s t x : M) :=
  ∀ d y y', Has s (num 0) x d y → Has t (num 0) x d y' → y = y'

private def Agree (s t x : M) :=
  ∀ k d y y', Has s k x d y → Has t k x d y' → y = y'

private theorem ndef (s t : M) : Definable (NAgree s t) := by
  unfold Definable NAgree Has key
  repeat' first | apply dp_bit | apply dt_pair | apply dt_var | apply dt_const
                | apply dp_eq | apply dp_imp | apply dp_all

private theorem adef (s t : M) : Definable (Agree s t) := by
  unfold Definable Agree Has key
  repeat' first | apply dp_bit | apply dt_pair | apply dt_var | apply dt_const
                | apply dp_eq | apply dp_imp | apply dp_all

variable [IsPA M]

private theorem num_rule (h : Valid a s) (u : Has s (num 0) x d y) : NS s x d y := by
  have g := h _ _ _ _ u
  simp [Step,num_inj] at g
  exact g

private theorem term_rule (h : Valid a s) (u : Has s (num 1) x d y) : TS a s x d y := by
  have g := h _ _ _ _ u
  simp [Step,num_inj] at g
  exact g

private theorem bd_rule (h : Valid a s) (u : Has s (num 2) x d y) : BS s x d y := by
  have g := h _ _ _ _ u
  simp [Step,num_inj] at g
  exact g

private theorem nums (h : Valid a s) (g : Valid a t) (x : M) : NAgree s t x := by
  apply strong_induction_on x (ndef s t)
  intro i ih d y z u v
  have f := num_rule h u
  have j := num_rule g v
  rcases f with ⟨rfl,hz⟩ | ⟨k,w,rfl,hz,hw⟩
  · rcases j with ⟨_,e⟩ | ⟨l,_,e,_⟩
    · exact hz.trans e.symm
    · exact False.elim (succ_ne_zero l e.symm)
  · rcases j with ⟨e,_⟩ | ⟨l,w',e,he,hw'⟩
    · exact False.elim (succ_ne_zero _ e)
    · obtain rfl := succ_inj e
      rw [hz,he,ih _ (lt_succ_self _) d w w' hw hw']

private theorem two_node {i k l r j : Nat} {u v : M} :
    Two s k l r j (node i u v) d y ↔ i = k ∧ ∃ w z, y = node k w z ∧
    Has s (num l) u d w ∧ Has s (num r) v (add d (num j)) z := by
  constructor
  · rintro ⟨u',v',w,z,e,b⟩
    obtain ⟨rfl,rfl,rfl⟩ := node_eq.mp e
    exact ⟨rfl,w,z,b⟩
  · rintro ⟨rfl,w,z,b⟩
    exact ⟨u,v,w,z,rfl,b⟩

private theorem compare_term (h : Valid a s) (g : Valid a t)
    (ih : ∀ z, lt z x → Agree s t z)
    (u : TS a s x d y) (v : TS a t x d y') : y = y' := by
  rcases u with ⟨i,rfl,f⟩ | ⟨rfl,rfl⟩ | ⟨i,w,rfl,rfl,f⟩ |
    ⟨i,j,w,z,rfl,rfl,f,l⟩ | ⟨i,j,w,z,rfl,rfl,f,l⟩ | ⟨i,j,w,z,rfl,rfl,f,l⟩
  all_goals simp [TS,two_node,node_eq,-add_zero] at v
  · rcases f with ⟨fi,fy⟩ | ⟨j,z,fi,fz,fm⟩
    · rcases v with ⟨_,vy⟩ | ⟨j,vi,_⟩
      · exact fy.trans vy.symm
      · rw [vi] at fi
        exact False.elim (not_lt_of_le (le_add_right d j) fi)
    · rcases v with ⟨vi,_⟩ | ⟨j',vi,z',vz,vm⟩
      · rw [fi] at vi
        exact False.elim (not_lt_of_le (le_add_right d j) vi)
      · obtain rfl := add_left_cancel (fi.symm.trans vi)
        obtain rfl := gets_unique fz vz
        exact nums h g _ d y y' fm vm
  · exact v.symm
  · obtain ⟨w',rfl,h'⟩ := v
    rw [ih _ (node_left ..) _ _ _ _ f h']
  all_goals
    obtain ⟨w',z',rfl,f',l'⟩ := v
    rw [ih _ (node_left ..) _ _ _ _ f f',ih _ (node_right ..) _ _ _ _ l l']

private theorem compare_bd (ih : ∀ z, lt z x → Agree s t z)
    (u : BS s x d y) (v : BS t x d y') : y = y' := by
  rcases u with ⟨rfl,rfl⟩ | ⟨i,j,w,z,rfl,rfl,f,l⟩ | ⟨i,j,w,z,rfl,rfl,f,l⟩ |
    ⟨i,j,w,z,rfl,rfl,f,l⟩ | ⟨i,j,w,z,rfl,rfl,f,l⟩ | ⟨i,j,w,z,rfl,rfl,f,l⟩ |
    ⟨i,j,w,z,rfl,rfl,f,l⟩
  all_goals simp [BS,two_node,node_eq,-add_zero] at v
  · exact v.symm
  all_goals
    obtain ⟨w',z',rfl,f',l'⟩ := v
    rw [ih _ (node_left ..) _ _ _ _ f f',ih _ (node_right ..) _ _ _ _ l l']

private theorem agree_all (h : Valid a s) (g : Valid a t) (x : M) : Agree s t x := by
  apply strong_induction_on x (adef s t)
  intro z ih k d u v f l
  rcases h _ _ _ _ f with ⟨rfl,_⟩ | ⟨rfl,r⟩ | ⟨rfl,r⟩
  · exact nums h g z d u v f l
  · exact compare_term h g ih r (term_rule g l)
  · exact compare_bd ih r (bd_rule g l)

/-- Two certificates with the same input have equal outputs in all three sorts. -/
theorem cert_unique_all {k : M} (h : Cert a k x d y) (h' : Cert a k x d y') : y = y' := by
  obtain ⟨s,hs,f⟩ := h
  obtain ⟨t,ht,g⟩ := h'
  exact agree_all hs ht x k d y y' f g

/-- Uniqueness for bounded formulas, with arbitrary nonstandard depth. -/
theorem cert_unique (h : Cert a (num 2) x d y) (h' : Cert a (num 2) x d y') : y = y' :=
  cert_unique_all h h'

end LTF.A.Model.Inst
