import LTF.B.FromTape.Translate
import LTF.B.FromTape.SourceRows
import LTF.B.FromTape.Dispatch

/-! A closed instance with a genuine translation on both sides.
The witness block ∃ x, ⊥ starts its binders at different names.
The distinction between codes leaves logical equivalence open. -/
namespace LTF.B.FromTape.Difference
open LTF.A.Model hiding slot
open LaverReflection hiding node
variable {M : Type} [Ops M]

def matrixCode : M := A.Model.node 10 (num 0) (num 0)
def instanceCode : M := pair (S (num 0)) matrixCode

private def f : M :=
  Source.negS (Source.allS (S (num 0)) (Source.equal (S (num 0)) (S (num 0))))

def independentOutput : M :=
  let guard := val (Fin.elim0 : Fin 0 → M) (natZ (N 0) (inc (N 0)) 0)
  Source.exS (num 0) (Source.andS guard f)

private def firstRow : M := H.pack 1 [S (num 0),matrixCode,f]
private def secondRow : M := H.pack 2 [S (num 0),pair (num 0) matrixCode,f]
private def lastRow : M := H.pack 2 [num 0,instanceCode,independentOutput]

variable {n : Nat}

private def V (e : Fin n → M) (t : T) := val e (t n)
private def Meets (e : Fin n → M) (p : F) := sat e (p n)
private theorem m_eq (e : Fin n → M) (x y : T) :
    Meets e (eqn x y) ↔ V e x = V e y := Iff.rfl
private theorem m_lt (e : Fin n → M) (x y : T) :
    Meets e (less x y) ↔ lt (V e x) (V e y) := Iff.rfl
private theorem m_and (e : Fin n → M) (p q : F) :
    Meets e (both p q) ↔ Meets e p ∧ Meets e q := sat_and ..
private theorem m_or (e : Fin n → M) (p q : F) :
    Meets e (eitherF p q) ↔ Meets e p ∨ Meets e q := by
  change (¬ Meets e p → Meets e q) ↔ _
  exact ⟨fun f => (Classical.em (Meets e p)).imp id f,
    fun h hn => h.resolve_left hn⟩
private theorem m_ex (e : Fin n → M) (p : T → F) :
    Meets e (someF p) ↔ ∃ x, Meets (ext x e) (p (slot n)) := sat_ex ..
private theorem m_all (e : Fin n → M) (b : T) (p : T → F) :
    Meets e (everyLt b p) ↔
      ∀ x, lt x (V (ext x e) b) → Meets (ext x e) (p (slot n)) := by
  have h (x : M) : V (ext x e) (slot n) = x := by simp [V, slot, val]
  change (∀ x, lt (V (ext x e) (slot n)) (V (ext x e) b) → Meets (ext x e) (p (slot n))) ↔ _
  simp only [h]

private theorem v_inc (e : Fin n → M) (x : T) :
    V e (inc x) = S (V e x) := rfl
private theorem v_equal (e : Fin n → M) (x y : T) :
    V e (LaverReflection.equal x y) = Source.equal (V e x) (V e y) := rfl
private theorem v_member (e : Fin n → M) (x y : T) :
    V e (LaverReflection.member x y) = Source.member (V e x) (V e y) := rfl
private theorem v_neg (e : Fin n → M) (p : T) :
    V e (LaverReflection.negS p) = Source.negS (V e p) := rfl
private theorem v_imp (e : Fin n → M) (p q : T) :
    V e (LaverReflection.impS p q) = Source.impS (V e p) (V e q) := rfl
private theorem v_all (e : Fin n → M) (i p : T) :
    V e (LaverReflection.allS i p) = Source.allS (V e i) (V e p) := rfl
private theorem v_and (e : Fin n → M) (p q : T) :
    V e (LaverReflection.andS p q) = Source.andS (V e p) (V e q) := rfl
private theorem v_or (e : Fin n → M) (p q : T) :
    V e (LaverReflection.orS p q) = Source.orS (V e p) (V e q) := rfl
private theorem v_iff (e : Fin n → M) (p q : T) :
    V e (LaverReflection.iffS p q) = Source.iffS (V e p) (V e q) := rfl
private theorem v_ex (e : Fin n → M) (i p : T) :
    V e (LaverReflection.exS i p) = Source.exS (V e i) (V e p) := rfl

/-- Evaluate the natural-number guard by its constructors, keeping the
arbitrary model values at its parameter and initial binder symbolic. -/
private theorem v_natural (e : Fin n → M) (x i : T) :
    V e (natZ x i) = Translate.Graph.natZ (V e x) (V e i) := by
  simp only [LaverReflection.natZ, LaverReflection.inductiveSet,
    LaverReflection.onSet, LaverReflection.inSet, LaverReflection.emptyZ,
    LaverReflection.succZ, LaverReflection.allZ, LaverReflection.exZ,
    LaverReflection.joinZ, LaverReflection.notZ, LaverReflection.memZ, LaverReflection.eqZ,
    Translate.Graph.natZ, Translate.Graph.inductiveSet, Translate.Graph.onSet,
    Translate.Graph.inSet, Translate.Graph.emptyZ, Translate.Graph.succZ,
    Translate.Graph.allZ, Translate.Graph.exZ, Translate.Graph.joinZ,
    Translate.Graph.notZ, Translate.Graph.memZ, Translate.Graph.eqZ,
    v_inc, v_equal, v_member, v_neg, v_imp, v_all, v_and, v_or, v_iff, v_ex]

private theorem outputCode :
    (independentOutput : M) = Source.exS (num 0)
      (Source.andS (Translate.Graph.natZ (num 0) (S (num 0))) f) := by
  exact congrArg (fun g : M => Source.exS (num 0) (Source.andS g f))
    (v_natural (Fin.elim0 : Fin 0 → M) (N 0) (inc (N 0)))

private def refs : LaverReflection.Prior := fun k xs =>
  someLt (slot 9) fun j => digit (slot 6) (slot 8) j (tag k xs)

private theorem step₀ (e : Fin 10 → M) :
    Meets (ext firstRow e) (translationRule refs (slot 10)) := by
  rw [translationRule, m_or, m_or]
  refine Or.inr (Or.inl ?_)
  simp only [matrixRule, row₃, three, LaverReflection.two, m_ex, m_and, m_or, m_eq]
  exact ⟨S (num 0),matrixCode,f,rfl,Or.inl ⟨rfl,rfl⟩⟩

private theorem step₁ (e : Fin 10 → M)
    (h : H.Seen (V e (slot 6)) (V e (slot 8)) (V e (slot 9)) 1 [S (num 0),matrixCode,f]) :
    Meets (ext secondRow e) (translationRule refs (slot 10)) := by
  rw [translationRule, m_or, m_or]
  refine Or.inr (Or.inr ?_)
  simp only [row₃, three, LaverReflection.two, refs, someLt, digit, m_ex, m_and,
    m_or, m_eq, m_lt]
  exact ⟨S (num 0),pair (num 0) matrixCode,f,rfl,num 0,matrixCode,rfl,Or.inl ⟨rfl,h⟩⟩

private theorem step₂ (e : Fin 10 → M)
    (h : H.Seen (V e (slot 6)) (V e (slot 8)) (V e (slot 9)) 2
      [S (num 0),pair (num 0) matrixCode,f]) :
    Meets (ext lastRow e) (translationRule refs (slot 10)) := by
  rw [translationRule, m_or, m_or]
  refine Or.inr (Or.inr ?_)
  simp only [row₃, three, LaverReflection.two, refs, someLt, digit, m_ex, m_and,
    m_or, m_eq, m_lt]
  refine ⟨num 0,instanceCode,independentOutput,rfl,S (num 0),matrixCode,rfl,
    Or.inr ⟨num 0,f,rfl,h,?_⟩⟩
  conv =>
      rhs
      rw [v_ex, v_and, v_natural, v_inc]
  exact outputCode

variable [IsPA M]

private theorem threeDigits (a b c : M) :
    ∃ B d, lt (num 1) B ∧ lt d (pow B (S (S (S (num 0))))) ∧
      H.Digit B d (num 0) a ∧ H.Digit B d (S (num 0)) b ∧
      H.Digit B d (S (S (num 0))) c := by
  let B := pair (pair a b) (pair c (num 1))
  have ha : lt a B := lt_trans (fst_lt_pair _ _) (fst_lt_pair _ _)
  have hb : lt b B := lt_trans (snd_lt_pair _ _) (fst_lt_pair _ _)
  have hc : lt c B := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
  have h1 : lt (num 1) B := lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _)
  have pos := lt_trans zero_lt_one h1
  have bound {x y z : M} (hx : lt x B) (hy : lt y z) :
      lt (add x (mul B y)) (mul B z) := by
    rw [add_comm]
    have h := add_lt_add_left hx (mul B y)
    rw [← mul_succ] at h
    exact lt_of_lt_of_le h (mul_le_mul_left (succ_le_of_lt hy) B)
  let q := add b (mul B c)
  let d := add a (mul B q)
  have hq : le q d := le_trans (le_mul_of_pos_left pos q) (le_add_left _ _)
  have hcq : le c q := le_trans (le_mul_of_pos_left pos c) (le_add_left _ _)
  refine ⟨B,d,h1,?_,?_,?_,?_⟩
  · simp only [pow_succ, pow_zero, one_mul]
    rw [mul_comm (mul B B)]
    exact bound ha (bound hb hc)
  · refine ⟨ha,q,lt_succ.mpr hq,num 0,?_,?_⟩
    · rw [pow_zero]
      exact zero_lt_one
    · rw [pow_zero, one_mul, zero_add]
  · refine ⟨hb,c,lt_succ.mpr (le_trans hcq hq),a,?_,?_⟩
    · simpa only [pow_succ,pow_zero,one_mul] using ha
    · rw [pow_succ,pow_zero,one_mul]
  · refine ⟨hc,num 0,lt_succ.mpr (zero_le _),add a (mul B b),?_,?_⟩
    · simpa only [pow_succ,pow_zero,one_mul] using bound ha hb
    · simp only [d,q,pow_succ,pow_zero,one_mul,mul_zero,add_zero,mul_add,
        mul_assoc,add_assoc]

def environment : Fin 5 → M :=
  ext independentOutput (ext instanceCode (fun _ => num 0))

theorem independent :
    sat (environment (M := M)) I.Direct.independent.translate := by
  obtain ⟨B,d,h1,hbound,h₀,h₁,h₂⟩ := threeDigits (firstRow (M := M)) secondRow lastRow
  let l : M := S (S (S (num 0)))
  change Meets (environment (M := M)) (LaverReflection.translate (slot 3) (slot 4))
  simp only [LaverReflection.translate, trace, tape, three, LaverReflection.two,
    someLt, m_ex, m_and, m_lt, m_eq, m_all]
  refine ⟨pair B (pair l d),B,l,d,rfl,h1,hbound,
    ⟨S (S (num 0)),lt_succ_self _,rfl,?_⟩,?_⟩
  · simp only [digit,someLt,m_ex,m_and,m_lt,m_eq]
    exact h₂
  intro i hi
  change lt i (S (S (S (num 0)))) at hi
  rw [lt_succ,lt_succ,lt_succ] at hi
  rcases hi with ((bad|rfl)|rfl)|rfl
  · exact (not_lt_zero _ bad).elim
  · refine ⟨firstRow,h₀.1,?_,step₀ _⟩
    simp only [digit,someLt,m_ex,m_and,m_lt,m_eq]
    exact h₀
  · refine ⟨secondRow,h₁.1,?_,step₁ _ ⟨num 0,lt_succ_self _,h₀⟩⟩
    simp only [digit,someLt,m_ex,m_and,m_lt,m_eq]
    exact h₁
  · refine ⟨lastRow,h₂.1,?_,step₂ _ ⟨S (num 0),lt_succ_self _,h₁⟩⟩
    simp only [digit,someLt,m_ex,m_and,m_lt,m_eq]
    exact h₂

open LTF.B.Internal
open LTF.I.Translate (program)
open LTF.B.FromTape.Translate (Derives sat_prov)

private theorem unary (C : Clause) (h : C ∈ program) (v : Fin C.arity → M)
    (p : Derives (val v C.lhs)) (e : C.rhs = .num 0) : Derives (val v C.head) := by
  let Γ := [Horn.prov program C.lhs]
  have f' : Laver.Arith.Proof Γ (Horn.prov program C.head) := by
    have g := Horn.fire (Γ := Γ) h (ids C.arity)
    simp only [tId, e] at g
    exact g (.hyp (.head _)) (Horn.zero program)
  have s := sound (.intro f') v
  change sat v (Horn.prov program C.lhs) → sat v (Horn.prov program C.head) at s
  rw [sat_prov, sat_prov] at s
  exact s p

private theorem run (i : Nat) (hi : i < program.length)
    (σ : Fin program[i].arity → M)
    (l : Derives (val σ program[i].lhs)) (e : program[i].rhs = .num 0) :
    Derives (val σ program[i].head) :=
  unary _ (List.getElem_mem hi) σ l e

omit [IsPA M] in
private theorem output (σ : Fin 10 → M) (k t d z p : I.Program.T)
    (h : Derives (val σ (I.Translate.block k t d (I.Program.exF z p)))) :
    ∃ r, Derives (H.pack 5 [val σ k,val σ t,val σ d,Source.exS (val σ z) r]) :=
  ⟨val σ p,h⟩

private def assignment (a p k : M) : Fin 10 → M := fun i =>
  match i.val with
  | 0 => a
  | 3 => p
  | 5 => k
  | _ => num 0

/-- Keep the actual binder emitted by clause 14, then submit the result
to the implementation's final clause. -/
theorem implementation :
    ∃ r : M, Ordinary instanceCode (Source.exS (add (num 0) (num 3)) r) := by
  obtain ⟨k,t,p,eq,_,hp⟩ := Translate.nilBlock (Translate.botMatrix (S (num 0 : M)))
  obtain ⟨hk,ht⟩ := pair_inj eq
  subst k t
  let σ := assignment (matrixCode (M := M)) p (num 0)
  have h := run 14 (by decide) σ hp rfl
  have o := output σ _ _ _ _ _ h
  change ∃ r : M, Derives (H.pack 5 [S (num 0),matrixCode,num 0,
      Source.exS (add (num 0) (num 3)) r]) at o
  obtain ⟨r,hr⟩ := o
  let τ := assignment matrixCode (Source.exS (add (num 0) (num 3)) r) (S (num 0))
  refine ⟨r,?_⟩
  unfold Ordinary I.Translate.ordinary I.Program.atom
  apply (sat_prov _ _).mpr
  exact run 15 (by decide) τ hr rfl

private theorem binder {i j a b : M} (h : Source.exS i a = Source.exS j b) : i = j := by
  have eq : Source.allS i (Source.negS a) = Source.allS j (Source.negS b) :=
    (pair_inj (pair_inj h).2).1
  exact (pair_inj (pair_inj eq).2).1

/-- The very same input has a checked translation on either side,
and the two explicitly constructed outputs are distinct. -/
theorem different :
    sat (environment (M := M)) I.Direct.independent.translate ∧
    ∃ v : M, Ordinary (environment 1) v ∧ environment 0 ≠ v := by
  obtain ⟨r,h⟩ := implementation (M := M)
  refine ⟨independent,_,h,?_⟩
  intro e
  have bad : (num 0 : M) = add (num 0) (num 3) := binder e
  rw [zero_add] at bad
  exact (by decide : (0 : Nat) ≠ 3) (num_inj.mp bad)

#print axioms independent
#print axioms implementation
#print axioms different

end LTF.B.FromTape.Difference
