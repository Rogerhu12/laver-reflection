import LTF.B.Ar
import LTF.B.TraceEval

/-! Compile numerical programs to the actual finite-slot arithmetic syntax.
A recursion graph is membership in every finite table closed up to the
specified time. In the converse direction the table of the exact run suffices. -/
namespace LTF.B.Raw
open Laver.Arith Internal

variable {n m : Nat}

def unionF (a b : Form n) : Form n := .imp (.neg a) b

theorem unionF_eval (ρ : Env n) (a b : Form n) :
    (unionF a b).eval ρ ↔ a.eval ρ ∨ b.eval ρ := by
  simp only [unionF, Form.eval]
  by_cases h : a.eval ρ <;> simp [h]

def proj (fst : Bool) (u y : Term n) : Form n :=
  unionF (.and (.eq u (.num 0)) (.eq y (.num 0)))
    (.ex (.eq u.lift (if fst then pairT y.lift (.var 0) else pairT (.var 0) y.lift)))

theorem proj_eval (ρ : Env n) (fst : Bool) (u y : Term n) :
    (proj fst u y).eval ρ ↔ y.eval ρ = (if fst then hd else tl) (u.eval ρ) := by
  cases fst <;> simp only [proj,unionF_eval,Form.eval_and,Form.eval_ex,Form.eval,
    Bool.false_eq_true,↓reduceIte,eval_pairT,Term.eval_lift,Term.eval, push,Fin.cases_zero]
  all_goals
    generalize u.eval ρ = a
    generalize y.eval ρ = b
    constructor
    · rintro (⟨rfl,rfl⟩|⟨v,rfl⟩) <;> simp
    · rintro rfl
      by_cases h : a = 0
      · simp [h]
      exact .inr ⟨_,(cons_hd_tl h).symm⟩

def minus (a b y : Term n) : Form n :=
  unionF (.eq (.add y b) a) (.and (.eq y (.num 0)) (Order.le a b))

theorem minus_eval (ρ : Env n) (a b y : Term n) :
    (minus a b y).eval ρ ↔ y.eval ρ = a.eval ρ - b.eval ρ := by
  simp only [minus,unionF_eval,Form.eval,Form.eval_and,Term.eval,le_eval]
  omega

def mark (s i z : Term n) := bit s (pairT i z)

def stepArg (x i z : Term n) := pairT x (pairT i z)

def advance (g : {k : Nat} → Term k → Term k → Form k)
    (s x i z w : Term n) : Form n :=
  .imp (mark s i z) (.imp (g (stepArg x i z) w) (mark s (next i) w))

def rule (g : {k : Nat} → Term k → Term k → Form k) (s x i : Term n) : Form n :=
  .all (.all (advance g s.lift.lift x.lift.lift i.lift.lift (.var 1) (.var 0)))

def closed (g : {k : Nat} → Term k → Term k → Form k) (s x b k : Term n) : Form n :=
  .and (mark s (.num 0) b)
    (.all (.imp (Order.le (.var 0) k.lift) (rule g s.lift x.lift (.var 0))))

def recGraph (g : {k : Nat} → Term k → Term k → Form k) (x b k y : Term n) : Form n :=
  .all (.imp (closed g (.var 0) x.lift b.lift k.lift) (mark (.var 0) k.lift y.lift))

def Closed (f : Nat → Nat) (s x b k : Nat) : Prop :=
  s.testBit (cons 0 b) = true ∧ ∀ i, i ≤ k → ∀ z w,
    s.testBit (cons i z) = true → w = f (cons x (cons i z)) →
    s.testBit (cons (i+1) w) = true

theorem recursion_spec (f : Nat → Nat) (x b k y : Nat) :
    (∀ s, Closed f s x b k → s.testBit (cons k y) = true) ↔ y = recursion f x b k := by
  constructor
  · intro h
    let s := encodeBits ((List.range (k+2)).map fun i => cons i (recursion f x b i))
    have test (i z : Nat) :
        s.testBit (cons i z) = true ↔ i ≤ k+1 ∧ z = recursion f x b i := by
      unfold s
      rw [encodeBits_spec,List.mem_map]
      simp only [List.mem_range,cons_inj]
      constructor
      · rintro ⟨j,hj,rfl,rfl⟩
        exact ⟨by omega,rfl⟩
      · rintro ⟨hi,rfl⟩
        exact ⟨i,by omega,rfl,rfl⟩
    apply ((test k y).mp (h s ?_)).2
    refine ⟨(test 0 b).mpr ⟨Nat.zero_le _,rfl⟩,?_⟩
    rintro i hi z w hz rfl
    rw [((test i z).mp hz).2]
    exact (test _ _).mpr ⟨Nat.succ_le_succ hi,rfl⟩
  · rintro rfl s hs
    suffices ∀ i, i ≤ k → s.testBit (cons i (recursion f x b i)) = true from
      this k (Nat.le_refl _)
    intro i
    induction i with
    | zero => exact fun _ => hs.1
    | succ i ih =>
      intro hi
      have h := Nat.le_of_succ_le hi
      exact hs.2 i h _ _ (ih h) rfl

def Specifies (f : Nat → Nat) (g : {k : Nat} → Term k → Term k → Form k) :=
  ∀ {k : Nat} (ρ : Env k) (x y : Term k), (g x y).eval ρ ↔ y.eval ρ = f (x.eval ρ)

theorem recGraph_eval {f : Nat → Nat} {g : {k : Nat} → Term k → Term k → Form k}
    (hg : Specifies f g) (ρ : Env n) (x b k y : Term n) :
    (recGraph g x b k y).eval ρ ↔
      y.eval ρ = recursion f (x.eval ρ) (b.eval ρ) (k.eval ρ) := by
  unfold Specifies at hg
  simp only [recGraph,closed,rule,advance,Form.eval,Form.eval_and,mark,bit_eval,
    le_eval,hg,stepArg,eval_pairT,next,Term.eval,Term.eval_lift]
  exact recursion_spec _ _ _ _ _

def branch (a b : Term n) (p q : Form n) : Form n :=
  unionF (.and (.eq a b) p) (.and (.neg (.eq a b)) q)

def bindOne (g : {k : Nat} → Term k → Term k → Form k)
    (x : Term n) (body : Form (n+1)) : Form n :=
  .ex (.and (g x.lift (.var 0)) body)

def bindTwo (g h : {k : Nat} → Term k → Term k → Form k)
    (x : Term n) (body : Form (n+2)) : Form n :=
  bindOne g x (bindOne h x.lift body)

theorem bindOne_eval {f : Nat → Nat} {g : {k : Nat} → Term k → Term k → Form k}
    (hg : Specifies f g) (ρ : Env n) (x : Term n) (p : Form (n+1)) :
    (bindOne g x p).eval ρ ↔ p.eval (push (f (x.eval ρ)) ρ) := by
  unfold Specifies at hg
  simp only [bindOne,Form.eval_ex,Form.eval_and,hg,Term.eval,Term.eval_lift]
  change (∃ a, a = f (x.eval ρ) ∧ _) ↔ _
  simp

theorem bindTwo_eval {f f' : Nat → Nat} {g h : {k : Nat} → Term k → Term k → Form k}
    (hg : Specifies f g) (hh : Specifies f' h) (ρ : Env n) (x : Term n) (p : Form (n+2)) :
    (bindTwo g h x p).eval ρ ↔ p.eval (push (f' (x.eval ρ)) (push (f (x.eval ρ)) ρ)) := by
  rw [bindTwo,bindOne_eval hg,bindOne_eval hh,Term.eval_lift]

def A.graph : A → {k : Nat} → Term k → Term k → Form k
  | .id, _, x,y => .eq y x
  | .lit i, _, _,y => .eq y (.num i)
  | .hd a, _,x,y => bindOne a.graph x (proj true (.var 0) y.lift)
  | .tl a, _,x,y => bindOne a.graph x (proj false (.var 0) y.lift)
  | .pair a b, _,x,y =>
    bindTwo a.graph b.graph x (.eq y.lift.lift (pairT (.var 1) (.var 0)))
  | .add a b, _,x,y =>
    bindTwo a.graph b.graph x (.eq y.lift.lift (.add (.var 1) (.var 0)))
  | .sub a b, _,x,y =>
    bindTwo a.graph b.graph x (minus (.var 1) (.var 0) y.lift.lift)
  | .ite a b c d, _,x,y =>
    bindTwo a.graph b.graph x (branch (.var 1) (.var 0)
      (c.graph x.lift.lift y.lift.lift) (d.graph x.lift.lift y.lift.lift))
  | .comp f g, _,x,y => bindOne g.graph x (f.graph (.var 0) y.lift)
  | .prim a b f, _,x,y =>
    bindTwo a.graph b.graph x (recGraph f.graph x.lift.lift (.var 1) (.var 0) y.lift.lift)

theorem A.spec (a : A) : Specifies a.run a.graph := by
  induction a with
  | id | lit => intro n ρ x y; exact Iff.rfl
  | hd a h | tl a h =>
    intro n ρ x y
    simp only [A.graph]
    rw [bindOne_eval h,proj_eval,Term.eval_lift]
    rfl
  | comp f g hf hg =>
    intro n ρ x y
    simp only [A.graph]
    rw [bindOne_eval hg,hf,Term.eval_lift]
    rfl
  | pair a b ha hb | add a b ha hb | sub a b ha hb =>
    intro n ρ x y
    simp only [A.graph]
    rw [bindTwo_eval ha hb]
    simp only [minus_eval,Form.eval,eval_pairT,Term.eval,Term.eval_lift]
    rfl
  | ite a b c d ha hb hc hd =>
    intro n ρ x y
    simp only [A.graph]
    rw [bindTwo_eval ha hb,branch,unionF_eval,Form.eval_and,Form.eval_and,
      hc,hd,run_ite]
    simp only [Form.eval,Term.eval,Term.eval_lift]
    change (_ = _ ∧ _ ∨ ¬ _ = _ ∧ _) ↔ _
    by_cases e : a.run (x.eval ρ) = b.run (x.eval ρ)
    · rw [ite_eq_left e]
      exact ⟨by rintro (⟨_,h⟩|⟨ne,_⟩); exact h; exact False.elim (ne e),
        fun h => .inl ⟨e,h⟩⟩
    · rw [ite_eq_right e]
      exact ⟨by rintro (⟨eq,_⟩|⟨_,h⟩); exact False.elim (e eq); exact h,
        fun h => .inr ⟨e,h⟩⟩
  | prim a b f ha hb hf =>
    intro n ρ x y
    simp only [A.graph]
    rw [bindTwo_eval ha hb,recGraph_eval hf,Term.eval_lift,Term.eval_lift,
      Term.eval_lift,Term.eval_lift]
    rfl

def A.binary (a : A) : Form 2 := a.graph (pairT (.var 0) (.var 1)) (.num 1)

theorem A.binary_spec (a : A) (ρ : Env 2) :
    a.binary.eval ρ ↔ a.run (cons (ρ 0) (ρ 1)) = 1 :=
  (a.spec ρ _ _).trans eq_comm

end LTF.B.Raw
