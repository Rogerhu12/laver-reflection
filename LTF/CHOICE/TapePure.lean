import LTF.CHOICE.Scope
import LTF.CHOICE.TapeSchemas
import LTF.CHOICE.Collection

/-! Interpret pure formulas with finitely many parameters in the same
arithmetic assignment space as the Henkin world. Slots below n store the
free and bound variables, and all parameters lie in a disjoint interval. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.DESCENT LTF.DESCENT.Code
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
open LTF.CHOICE
variable {M X Γ : Type} [Scope X Γ] [Ops M] [IsPA M] {w : World M X}
variable {n k l : Nat} {t : Nat → X} {e : M}

def Fill (w : World M X) (n k : Nat) (t : Nat → X) (e : M) :=
  ∀ i : Nat, n ≤ i → i < k → w.value e (num i) = t i

theorem fill (w : World M X) (k : Nat) (t : Nat → X) : ∃ e, Fill w n k t e := by
  induction k with
  | zero => exact ⟨num 0,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨e,g⟩ := ih
    refine ⟨w.put e (num k) (t k),?_⟩
    intro i low high
    by_cases same : i = k
    · subst i
      exact w.here _ _ _
    rw [w.other _ _ (fun h => same (num_inj.mp h))]
    exact g i low (by omega)

theorem Fill.update (h : Fill w n k t e) (low : l < n) (x : X) :
    Fill w n k t (w.put e (num l) x) := by
  intro i a b
  have ne : (num i : M) ≠ num l := fun eq => (by omega : i ≠ l) (num_inj.mp eq)
  rw [w.other _ _ ne]
  exact h i a b

def Slots (w : World M X) (n : Nat) (L : Γ → M → Prop) :=
  ∀ f : Γ → X, SlotVar id f → (∃ x, ∀ z, f z = x) ∨
    ∃ i : Nat, i < n ∧ ∀ z e, L z e → w.value e (num i) = f z

def Bind (w : World M X) (n : Nat) (L : Γ → M → Prop) (z : X × Γ) (e : M) :=
  w.value e (num n) = z.1 ∧ L z.2 e

variable {L : Γ → M → Prop}

theorem Slots.bind (h : Slots w n L) : Slots w (n+1) (Bind w n L) := by
  intro f v
  cases SlotVar.extended v with
  | param x => exact .inl ⟨x,fun _ => rfl⟩
  | top => exact .inr ⟨n,Nat.lt_succ_self _,fun _ _ a => a.1⟩
  | wk u =>
    rcases h _ u with ⟨x,b⟩ | ⟨i,g,t⟩
    · exact .inl ⟨x,fun z => b z.2⟩
    exact .inr ⟨i,by omega,fun z e a => t z.2 e a.2⟩

def Stable (w : World M X) (n : Nat) (L : Γ → M → Prop) :=
  ∀ z e, L z e → ∀ i : Nat, n ≤ i → ∀ x, L z (w.put e (num i) x)

theorem Stable.bind (h : Stable w n L) : Stable w (n+1) (Bind w n L) := by
  intro z e a i hi x
  have ne : (num n : M) ≠ num i := fun e => (by omega : n ≠ i) (num_inj.mp e)
  exact ⟨(w.other _ _ ne).trans a.1,h _ _ a.2 i (by omega) x⟩

def Expresses (w : World M X) (n : Nat) (L : Γ → M → Prop) (P : Γ → Prop) :=
  ∀ m : Nat, n ≤ m → ∃ k : Nat, m ≤ k ∧ ∃ t : Nat → X, ∃ p, WF p ∧
    ∀ z e, L z e → Fill w m k t e → (w.holds p e ↔ P z)

private theorem position (h : Slots w n L) {a : Γ → X} (d : SlotVar id a) (m : Nat) :
    ∃ i : Nat, ∃ x, ∀ z e, L z e → w.value e (num m) = x → w.value e (num i) = a z := by
  rcases h _ d with ⟨x,k⟩ | ⟨i,_,g⟩
  · exact ⟨m,x,fun z _ _ u => u.trans (k z).symm⟩
  exact ⟨i,w.read (num 0),fun z e l _ => g z e l⟩

private theorem atomic (h : Slots w n L) {a b : Γ → X} (u : SlotVar id a) (v : SlotVar id b)
    (R : X → X → Prop) (make : M → M → M)
    (wf : ∀ i j, WF (make i j))
    (ok : ∀ i j e, w.holds (make i j) e ↔ R (w.value e i) (w.value e j)) :
    Expresses w n L (fun z => R (a z) (b z)) := by
  intro m _
  obtain ⟨i,x,g⟩ := position h u m
  obtain ⟨j,y,k⟩ := position h v (m+1)
  refine ⟨m+2,by omega,fun l => if l = m then x else y,_,wf (num i) (num j),?_⟩
  intro z e l f
  have hx : w.value e (num m) = x := by simpa using f m (by omega) (by omega)
  have hy : w.value e (num (m+1)) = y := by simpa using f (m+1) (by omega) (by omega)
  rw [ok,g z e l hx,k z e l hy]

variable {P Q : Γ → Prop}

theorem Expresses.neg (p : Expresses w n L P) : Expresses w n L (fun z => ¬ P z) := by
  intro m h
  obtain ⟨k,l,t,a,v,u⟩ := p m h
  exact ⟨k,l,t,_,wfNegIntro v,fun z e j f => (w.negAt a e).trans (not_congr (u z e j f))⟩

theorem Expresses.imp (p : Expresses w n L P) (q : Expresses w n L Q) :
    Expresses w n L (fun z => P z → Q z) := by
  intro m h
  obtain ⟨k,l,t,a,v,u⟩ := p m h
  obtain ⟨r,s,g,b,y,d⟩ := q k (Nat.le_trans h l)
  refine ⟨r,by omega,fun i => if i < k then t i else g i,_,wfImpIntro v y,?_⟩
  intro z e j f
  have left : Fill w m k t e := by
    intro i low high
    simpa only [if_pos high] using f i low (by omega)
  have right : Fill w k r g e := by
    intro i low high
    simpa only [if_neg (Nat.not_lt.mpr low)] using f i (by omega) high
  exact (w.impAt a b e).trans (imp_congr (u z e j left) (d z e j right))

theorem Expresses.congr (p : Expresses w n L P) (h : ∀ z, P z ↔ Q z) : Expresses w n L Q :=
  (show P = Q from funext (fun z => propext (h z))) ▸ p

theorem Expresses.both (p : Expresses w n L P) (q : Expresses w n L Q) :
    Expresses w n L (fun z => P z ∧ Q z) := by
  apply (p.imp q.neg).neg.congr
  intro z
  exact ⟨fun f => ⟨Classical.byContradiction (fun n => f (fun h => (n h).elim)),
    Classical.byContradiction (fun n => f (fun _ => n))⟩,fun g h => h g.1 g.2⟩

theorem Expresses.all {A : Γ → X → Prop} (h : Stable w n L)
    (p : Expresses w (n+1) (Bind w n L) (fun z => A z.2 z.1)) :
    Expresses w n L (fun z => ∀ x, A z x) := by
  intro m low
  obtain ⟨k,l,t,a,v,u⟩ := p (m+1) (by omega)
  refine ⟨k,by omega,t,_,wfAllIntro (num n) v,?_⟩
  intro z e j f
  have hi : Fill w (m+1) k t e := fun i q r => f i (by omega) r
  apply (w.allAt _ _ e).trans
  exact forall_congr' fun x => u (x,z) _ ⟨w.here _ _ _,h z e j n (Nat.le_refl _) x⟩
    (hi.update (by omega : n < m+1) x)

theorem express (d : TypedPure w.mem id P) (h : Slots w n L) (b : Stable w n L) :
    Expresses w n L P := by
  induction d generalizing n with
  | eq u v => exact atomic h u v Eq equal wfEqIntro w.eqAt
  | mem u v => exact atomic h u v w.mem member wfMemIntro w.memAt
  | neg _ ih => exact (ih h b).neg
  | both _ _ ih jh => exact (ih h b).both (jh h b)
  | imp _ _ ih jh => exact (ih h b).imp (jh h b)
  | either _ _ ih jh =>
    apply ((ih h b).neg.imp (jh h b)).congr
    exact fun z => ⟨fun f => (Classical.em _).imp id f,fun g n => g.resolve_left n⟩
  | iff' _ _ ih jh =>
    apply (((ih h b).imp (jh h b)).both ((jh h b).imp (ih h b))).congr
    exact fun _ => ⟨fun g => ⟨g.1,g.2⟩,fun g => ⟨g.mp,g.mpr⟩⟩
  | @all Δ _ A _ ih => exact Expresses.all (A := A) b (ih h.bind b.bind)
  | @ex Δ _ A _ ih =>
    apply (Expresses.all (A := fun z x => ¬ A z x) b (ih h.bind b.bind).neg).neg.congr
    exact fun _ => ⟨fun f => Classical.byContradiction (fun n => f (fun x k => n ⟨x,k⟩)),
      fun ⟨x,g⟩ k => k x g⟩

#print axioms express
end LTF.CHOICE.Henkin
