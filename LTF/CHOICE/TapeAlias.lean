import LTF.CHOICE.TapeTheory

/-! Alias names outside any prescribed bound. A second fresh name for
the first member of a membership atom deals with its diagonal cases. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.RULES.Key (freeKey)
open LTF.LA2.Checker (Subst)
variable {s z : M}

def E (s x y : M) := V s (eqCode x y)
def R (s x y : M) := V s (memCode x y)

theorem eqDef (s : M) : Definable₂ (E s) := by
  unfold Definable₂ E eqCode A.Model.node
  apply app₁ (theoryDef s)
  repeat' first | apply dt_pair | apply dt_const | apply dt_var

theorem E.refl (hs : Consistent s) (x : M) : E s x x :=
  proof hs (Formed.equal x x) (builtRefl x)

theorem E.move (d : E s x y) (hs : Consistent s) (h : V s p) (w : Formed q)
    (f : Replaced p x y q) : V s q :=
  (V.byImplies d ⟨Formed.equal x y,h.form.arrow w,builtSubst h.form w f⟩).mp h hs w

theorem V.someName (hs : Consistent s) (w : WF p) (v : WF q)
    (hit : V s q) (instanceProof : Replaced p x y q) :
    ∃ z a, lt x (freeKey z) ∧ Subst x (freeKey z) p a ∧ V s a := by
  have no : ¬ V s (universal x (notCode p)) := fun h =>
    hit.exclude (h.instantiate (wfNegIntro w) (wfNegIntro v) instanceProof.not) hs
  obtain ⟨z,b,l,u,m⟩ := V.counterexample hs (wfNegIntro w) no
  obtain ⟨a,t,rfl⟩ := substNeg u
  exact ⟨z,a,lt_trans (left_lt 4 x (notCode p)) l,t,
    Classical.byContradiction (fun bad => m ((V.neg hs (substWF w t)).mpr bad))⟩

theorem neHigh (l : lt x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl _ l

private theorem changeHit {z : M} (d : NameChange x y x z) : z = y :=
  (d.resolve_right (fun h => h.1 rfl)).2

private theorem changeMiss (ne : i ≠ x) (d : NameChange x y i z) : z = i :=
  (d.resolve_left (fun h => ne h.1)).2

theorem highAlias (hs : Consistent s) (x b : M) : ∃ z, lt b (freeKey z) ∧ E s (freeKey z) x := by
  let i := S (add x b)
  have xi : x ≠ i := neHigh (lt_of_le_of_lt (le_add_right ..) (lt_succ_self _))
  have get : Replaced (eqCode i x) i x (eqCode x x) :=
    Replaced.atom 0 (.inl rfl) (.inl ⟨rfl,rfl⟩) (.inr ⟨xi,rfl⟩)
  obtain ⟨z,a,h,u,t⟩ := V.someName hs (wfEqIntro i x) (wfEqIntro x x) (E.refl hs x) get
  obtain ⟨c,d,l,r,rfl⟩ := substEq u
  rw [changeHit l,changeMiss xi r] at t
  exact ⟨z,lt_trans (lt_of_le_of_lt (le_add_left ..) (lt_succ_self _)) h,t⟩

theorem E.symm (d : E s x y) (hs : Consistent s) : E s y x := by
  obtain ⟨z,l,e⟩ := highAlias hs x (add x y)
  have ne := Ne.symm (neHigh (lt_of_le_of_lt (le_add_right ..) l))
  have k : E s (freeKey z) y := d.move hs e (Formed.equal _ _)
    (Replaced.atom 0 (.inl rfl) (.inr ⟨ne,rfl⟩) (.inl ⟨rfl,rfl⟩))
  exact k.move hs e (Formed.equal _ _)
    (Replaced.atom 0 (.inl rfl) (.inl ⟨rfl,rfl⟩) (.inr ⟨Ne.symm ne,rfl⟩))

theorem E.trans (d : E s x y) (g : E s y z) (hs : Consistent s) : E s x z := by
  by_cases e : x = y
  · subst x
    exact g
  exact g.move hs d (Formed.equal _ _)
    (Replaced.atom 0 (.inl rfl) (.inr ⟨e,rfl⟩) (.inl ⟨rfl,rfl⟩))

theorem E.respects (hs : Consistent s) (l : E s x a) (r : E s y b) :
    E s x y ↔ E s a b :=
  ⟨fun h => ((l.symm hs).trans h hs).trans r hs,
    fun h => (l.trans h hs).trans (r.symm hs) hs⟩

theorem V.conj (hs : Consistent s) (w : WF p) (v : WF q) :
    V s (andCode p q) ↔ V s p ∧ V s q := by
  unfold andCode
  have nq : WF (notCode q) := wfNegIntro v
  have pq : WF (arrow p (notCode q)) := wfImpIntro w nq
  rw [V.neg hs pq,V.imp hs w nq,V.neg hs v]
  exact ⟨fun f => ⟨Classical.byContradiction (fun n => f (fun h => (n h).elim)),
    Classical.byContradiction (fun n => f (fun _ => n))⟩,fun g h => h g.1 g.2⟩

private theorem splitFirst (hs : Consistent s) (h : R s x y) (b : M) :
    ∃ z, lt b (freeKey z) ∧ E s (freeKey z) x ∧ R s (freeKey z) y := by
  let i := S (add (add x y) b)
  have ub : lt (add x y) i := lt_of_le_of_lt (le_add_right ..) (lt_succ_self _)
  have xi := neHigh (lt_of_le_of_lt (le_add_right ..) ub)
  have yi := neHigh (lt_of_le_of_lt (le_add_left ..) ub)
  have get : Replaced (andCode (eqCode i x) (memCode i y)) i x
      (andCode (eqCode x x) (memCode x y)) :=
    ((Replaced.atom 0 (.inl rfl) (.inl ⟨rfl,rfl⟩) (.inr ⟨xi,rfl⟩)).arrow
      (Replaced.atom 1 (.inr rfl) (.inl ⟨rfl,rfl⟩) (.inr ⟨yi,rfl⟩)).not).not
  have hit := (V.conj hs (wfEqIntro x x) (wfMemIntro x y)).mpr ⟨E.refl hs x,h⟩
  obtain ⟨z,a,l,u,t⟩ := V.someName hs (wfAnd (wfEqIntro i x) (wfMemIntro i y))
    (wfAnd (wfEqIntro x x) (wfMemIntro x y)) hit get
  obtain ⟨c,sc,rfl⟩ := substNeg u
  obtain ⟨d,e,sd,se,rfl⟩ := substImp sc
  obtain ⟨f,sf,rfl⟩ := substNeg se
  obtain ⟨m,n,gm,gn,rfl⟩ := substEq sd
  obtain ⟨j,k,gj,gk,rfl⟩ := substMem sf
  rw [changeHit gm,changeMiss xi gn,changeHit gj,changeMiss yi gk] at t
  exact ⟨z,lt_trans (lt_of_le_of_lt (le_add_left ..) (lt_succ_self _)) l,
    (V.conj hs (wfEqIntro _ _) (wfMemIntro _ _)).mp t⟩

theorem R.transport (h : R s x y) (hs : Consistent s) (l : E s x a) (r : E s y b) :
    R s a b := by
  obtain ⟨z,d,eq,t⟩ := splitFirst hs h (add y b)
  have ne := Ne.symm (neHigh (lt_of_le_of_lt (le_add_right ..) d))
  have off := neHigh (lt_of_le_of_lt (le_add_left ..) d)
  have k : R s (freeKey z) b := r.move hs t (Formed.member _ _)
    (Replaced.atom 1 (.inr rfl) (.inr ⟨ne,rfl⟩) (.inl ⟨rfl,rfl⟩))
  exact (eq.trans l hs).move hs k (Formed.member _ _)
    (Replaced.atom 1 (.inr rfl) (.inl ⟨rfl,rfl⟩) (.inr ⟨off,rfl⟩))

theorem R.respects (hs : Consistent s) (l : E s x a) (r : E s y b) :
    R s x y ↔ R s a b :=
  ⟨fun h => h.transport hs l r,fun h => h.transport hs (l.symm hs) (r.symm hs)⟩

#print axioms highAlias
#print axioms E.respects
#print axioms R.respects
end LTF.CHOICE.Henkin
