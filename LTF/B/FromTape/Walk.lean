import LTF.B.FromTape.GuardDescent

/-! An environment is a simultaneous history of openings, witnessed
by a bounded set of states. Internal induction on the depth supplies
the elimination rule, including at nonstandard depths. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal member negS impS allS andS exS orS iffS)
open Translate.Graph (natZ)
open Fresh (Shift)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {d f v C s u t r w k m j : M} {T : M → Prop}

private def cell (i D a b : M) := pair i (pair D (pair a b))
private def marked (k m i D a b : M) := lt (cell i D a b) k ∧ bit m (cell i D a b)

private def closed (f v k m : M) :=
  ∀ d C s u, marked k m d C s u →
    (d = num 0 ∧ C = initial ∧ s = f ∧ u = v) ∨
    ∃ i D a b t j, marked k m i D a b ∧ d = S i ∧ C = andS D (natZ t j) ∧
      lt D t ∧ lt (num 7) t ∧ lt i j ∧ lt (S (S (S j))) t ∧
      Shift i t a s ∧ Shift (add i (num 3)) t b u

def Run (d f v C s u : M) := ∃ k m, closed f v k m ∧ marked k m d C s u

/-- Tag one is reserved for the separately chosen value relation T. -/
def E (T : M → Prop) (n : M) :=
  (∃ d f v C s u, n = H.pack 0 [d,f,v,C,s,u] ∧ Run d f v C s u) ∨
  (∃ z, n = pair (num 1) z ∧ T n)

theorem dtNat {n : Nat} {x a : (Fin n → M) → M} (p : DT x) (q : DT a) :
    DT (fun e => natZ (x e) (a e)) := by
  change DT (fun e => Change.test (x e) (a e) (S (a e)) (S (S (a e))) (S (S (S (a e)))))
  have b := dt_add q (dt_const (num 1))
  have c := dt_add b (dt_const (num 1))
  have d := dt_add c (dt_const (num 1))
  unfold Change.test Change.guardBody Change.stepBody Change.startBody Change.endBody
    Change.succBody Change.emptyBody exS iffS orS andS allS impS negS member equal H.pack S
  simp only [List.foldr]
  repeat' first | assumption | apply dt_const | apply dt_pair

theorem defn (h : Definable T) : Definable (E T) := by
  unfold Definable E Run closed marked cell andS impS negS H.pack
  simp only [List.foldr]
  unfold S
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dtNat
    | apply dt_pair
    | apply dt_add
    | apply dp_bit
    | apply app₄ Fresh.shiftFour
    | apply app₁ h
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

variable [IsPA M]

private theorem pair_eq {i j a b : M} : pair i j = pair a b ↔ i = a ∧ j = b :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem term {z j y p : M} :
    E T (H.pack 1 [d,z,j,y,f,p]) ↔ T (H.pack 1 [d,z,j,y,f,p]) := by
  constructor
  · rintro (⟨_,_,_,_,_,_,e,_⟩|⟨_,_,h⟩)
    · exact False.elim ((by decide : (1 : Nat) ≠ 0) (num_inj.mp (pair_inj e).1))
    · exact h
  · intro h
    exact .inr ⟨_,rfl,h⟩

theorem env : Env (E T) d f v C s u ↔ Run d f v C s u := by
  constructor
  · rintro (⟨_,_,_,_,_,_,e,h⟩|⟨_,e,_⟩)
    · simp [H.pack,pair_eq] at e
      obtain ⟨hd,hf,hv,hC,hs,hu⟩ := e
      rw [hd,hf,hv,hC,hs,hu]
      exact h
    · exact False.elim ((by decide : (0 : Nat) ≠ 1) (num_inj.mp (pair_inj e).1))
  · intro h
    exact .inl ⟨_,_,_,_,_,_,rfl,h⟩

theorem run_def (f v : M) : Definable₄ (fun d C s u => Run d f v C s u) := by
  let T := fun a : M => a = a
  have dt : Definable T := by unfold T; definable
  have e : (fun d C s u => Run d f v C s u) = (fun d C s u => Env (E T) d f v C s u) := by
    funext d C s u
    exact propext env.symm
  rw [e]
  have de := defn dt
  unfold Definable₄ Env H.pack
  simp only [List.foldr]
  apply app₁ de
  repeat' first | apply dt_var | apply dt_const | apply dt_pair

theorem Run.start (f v : M) : Run (num 0) f v initial f v := by
  let z := cell (num 0) initial f v
  have dz : Definable (fun a => a = z) := by definable
  obtain ⟨n,_,hn⟩ := comprehension dz (S z)
  have small := lt_succ_self z
  refine ⟨S z,n,?_,small,(hn z small).mpr rfl⟩
  intro i D a b h
  have e : cell i D a b = cell (num 0) initial f v := (hn _ h.1).mp h.2
  exact .inl ((show cell i D a b = cell (num 0) initial f v ↔
    i = num 0 ∧ D = initial ∧ a = f ∧ b = v by simp only [cell,pair_eq]).mp e)

theorem Run.extend (h : Run d f v C s u) (fc : lt C t)
    (small : lt (num 7) t) (lo : lt d j) (bound : lt (S (S (S j))) t)
    (hs : Shift d t s r) (hu : Shift (add d (num 3)) t u w) :
    Run (S d) f v (andS C (natZ t j)) r w := by
  obtain ⟨k,m,ok,seen⟩ := h
  let z := cell (S d) (andS C (natZ t j)) r w
  let P := fun a => (lt a k ∧ bit m a) ∨ a = z
  have dp : Definable P := by
    unfold P bit S
    definable
  obtain ⟨n,_,hn⟩ := comprehension dp (pair k z)
  have lift {i D a b : M} (p : marked k m i D a b) : marked (pair k z) n i D a b := by
    have low := lt_trans p.1 (fst_lt_pair k z)
    exact ⟨low,(hn _ low).mpr (.inl p)⟩
  have smallZ := snd_lt_pair k z
  refine ⟨pair k z,n,?_,smallZ,(hn z smallZ).mpr (.inr rfl)⟩
  intro i D a b h
  rcases (hn _ h.1).mp h.2 with p|e
  · rcases ok i D a b p with base|⟨i',Q,x,y,t,j',hj,rest⟩
    · exact .inl base
    · exact .inr ⟨i',Q,x,y,t,j',lift hj,rest⟩
  · simp only [z,cell,pair_eq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    exact .inr ⟨d,C,s,u,t,j,lift seen,rfl,rfl,fc,small,lo,bound,hs,hu⟩

theorem Run.fold {P : M → M → M → M → Prop} (dp : Definable₄ P)
    (base : P (num 0) initial f v)
    (move : ∀ i D a b t j r w, P i D a b → lt D t →
      lt (num 7) t → lt i j → lt (S (S (S j))) t → Shift i t a r →
      Shift (add i (num 3)) t b w → P (S i) (andS D (natZ t j)) r w)
    (h : Run d f v C s u) : P d C s u := by
  obtain ⟨k,m,ok,seen⟩ := h
  let Q := fun i => ∀ D a b, marked k m i D a b → P i D a b
  have dq : Definable Q := by
    unfold Definable Q marked cell
    repeat' first
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply dp_bit
      | apply app₄ dp
      | apply dp_lt
      | apply dp_and
      | apply dp_imp
      | apply dp_all
  suffices g : Q d from g C s u seen
  apply strong_induction_on d dq
  intro i ih D a b p
  rcases ok _ _ _ _ p with ⟨rfl,rfl,rfl,rfl⟩|⟨i',B,g,q,t,j,hj,rfl,rfl,fc,small,lo,bound,r,w⟩
  · exact base
  exact move _ _ _ _ _ _ _ _ (ih i' (lt_succ_self _) B g q hj) fc small lo bound r w

theorem Run.context (h : Run d f v C s u) : Formed C := by
  have dp : Definable₄ (fun (_ D _ _ : M) => Formed D) := by
    have df := Syntax.formed_def (M := M)
    unfold Definable₄
    exact app₁ df (dt_var 1)
  refine h.fold dp (Syntax.all _ (Syntax.eqF _ _)) ?_
  intro i D a b t j r w p _ small _ bound _ _
  exact Syntax.conj p (Change.compareGuard small bound).1.1

#check Run.fold
#print axioms Run.fold
end LTF.B.FromTape.Witness.Walk
