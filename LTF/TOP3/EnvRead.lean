import LTF.TOP3.EnvFinite

/-! Internal assignments of width d. Equality is literal equality of
the least code of the graph on d × b. The bound on graph codes is
independent of the column and of the current row. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {d b e f i x : M}

def At (d b e i x : M) := lt i d ∧ lt x b ∧ mark e i x

def bound (d b : M) := pow (num 2) (pair (add d b) (add d b))

def Same (d b e f : M) := ∀ i x, At d b e i x ↔ At d b f i x

def Normal (d b e : M) := ∀ f, Same d b e f → le e f

omit [IsPA M] in
theorem dpAt {n : Nat} {e i x : (Fin n → M) → M}
    (he : DT e) (hi : DT i) (hx : DT x) :
    DP (fun a => At d b (e a) (i a) (x a)) :=
  dp_and (dp_lt hi (dt_const d)) (dp_and (dp_lt hx (dt_const b)) (dp_mark he hi hx))

omit [IsPA M] in
theorem normalDef (d b : M) : Definable (Normal d b) := by
  unfold Definable Normal Same le
  repeat' first
    | apply dpAt
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_var

theorem Normal.unique (a : Normal d b e) (g : Normal d b f) (s : Same d b e f) : e = f :=
  le_antisymm (a _ s) (g _ (fun i y => (s i y).symm))

private theorem least {P : M → Prop} (p : Definable P) (ne : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → le x y := by
  let A := fun t => (∃ x, lt x t ∧ P x) → ∃ x, P x ∧ ∀ y, P y → le x y
  have d : Definable A := by
    unfold Definable A le
    definable
  obtain ⟨x,hx⟩ := ne
  suffices A (S x) from this ⟨x,lt_succ_self _,hx⟩
  apply induction_on _ d
  · rintro ⟨u,small,_⟩
    exact (not_lt_zero _ small).elim
  · intro i ih any
    by_cases old : ∃ x, lt x i ∧ P x
    · exact ih old
    obtain ⟨u,small,hu⟩ := any
    have eq : u = i := (lt_succ.mp small).resolve_left (fun a => old ⟨u,a,hu⟩)
    subst u
    exact ⟨i,hu,fun z hz => le_of_not_lt (fun h => old ⟨z,h,hz⟩)⟩


theorem graph {Q : M → M → Prop} (q : Definable₂ Q) (d b : M) :
    ∃ e, Normal d b e ∧ lt e (bound d b) ∧
      ∀ i x, At d b e i x ↔ lt i d ∧ lt x b ∧ Q i x := by
  let F := fun e => ∀ i x, At d b e i x ↔ lt i d ∧ lt x b ∧ Q i x
  have dp : Definable F := by
    unfold Definable F
    repeat' first
      | apply dpAt
      | apply app₂ q
      | apply dp_all
      | apply dp_iff
      | apply dp_and
      | apply dp_lt
      | apply dt_var
      | apply dt_const
  obtain ⟨a,m,g⟩ := square q (add d b)
  have f : F a := by
    intro j y
    have k (hj : lt j d) (hy : lt y b) := g j y
      (lt_of_lt_of_le hj (le_add_right _ _)) (lt_of_lt_of_le hy (le_add_left _ _))
    exact ⟨fun p => ⟨p.1,p.2.1,(k p.1 p.2.1).mp p.2.2⟩,
      fun p => ⟨p.1,p.2.1,(k p.1 p.2.1).mpr p.2.2⟩⟩
  obtain ⟨e,r,l⟩ := least dp ⟨a,f⟩
  exact ⟨e,fun v s => l v (fun j z => (s j z).symm.trans (r j z)),
    lt_of_le_of_lt (l a f) m,r⟩

theorem Normal.small (a : Normal d b e) : lt e (bound d b) := by
  have p : Definable₂ (At d b e) := dpAt (dt_const _) (dt_var 0) (dt_var 1)
  obtain ⟨v,_,m,s⟩ := graph p d b
  refine lt_of_le_of_lt (a v ?_) m
  intro i x
  rw [s]
  exact ⟨fun h => ⟨h.1,h.2.1,h⟩,fun h => h.2.2⟩

#print axioms graph
#print axioms Normal.small
end LTF.TOP3.Command.Env
