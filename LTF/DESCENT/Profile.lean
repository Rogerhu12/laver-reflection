import LTF.DESCENT.Head
import LTF.LD.Last

/-! The ordinary arithmetic translator emits only implications and
negations at the root. This syntactic invariant runs over the actual
Horn program, including its zero-length block rule. -/
namespace LTF.DESCENT.Translate
open Laver.Arith LTF.A.Model LTF.B.HeadCheck
open LTF.B.Internal (Clause nodeT pairT)
open LTF.DESCENT.Scan (universal)
variable {M : Type} [Ops M]

def matrix (x d c : M) := pair (num 4) (pair x (pair d (pair c (num 0))))
def block (k x d c : M) := pair (num 5) (pair k (pair x (pair d (pair c (num 0)))))
def result (x c : M) := pair (num 6) (pair x (pair c (num 0)))

def Shape (x : M) : Prop := (∃ t, x = pair (num 2) t) ∨ (∃ t, x = pair (num 3) t)

def correct (t : M) :=
  (∀ x d c, t = matrix x d c → Shape c) ∧
  (∀ k x d c, t = block k x d c → Shape c) ∧
  (∀ x c, t = result x c → Shape c)

theorem correctDef : Definable (correct (M := M)) := by
  unfold correct matrix block result Shape pair S
  definable

variable [IsPA M]

theorem Shape.notAll {q : M} (h : Shape q) : ¬ universal q := by
  rintro ⟨t,e⟩
  rcases h with ⟨v,h⟩|⟨v,h⟩
  · exact (by decide : (2 : Nat) ≠ 4) (num_inj.mp (pair_inj (h.symm.trans e)).1)
  · exact (by decide : (3 : Nat) ≠ 4) (num_inj.mp (pair_inj (h.symm.trans e)).1)

private theorem different {i j : Nat} {x y : M} (ne : i ≠ j)
    (e : pair (num i) x = pair (num j) y) : False :=
  ne (num_inj.mp (pair_inj e).1)

private theorem start : correct (num 0 : M) :=
  ⟨fun _ _ _ e => (nonzero _ _ e.symm).elim,fun _ _ _ _ e => (nonzero _ _ e.symm).elim,
   fun _ _ e => (nonzero _ _ e.symm).elim⟩

private theorem termOK (t : M) : correct (pair (num 3) t) :=
  ⟨fun _ _ _ e => (different (by decide) e).elim,
   fun _ _ _ _ e => (different (by decide) e).elim,
   fun _ _ e => (different (by decide) e).elim⟩

private theorem matrixOK (x d q : M) (hq : Shape q) : correct (matrix x d q) := by
  refine ⟨?_,fun _ _ _ _ e => (different (by decide) e).elim,
    fun _ _ e => (different (by decide) e).elim⟩
  intro _ _ _ eq
  have e := (pair_inj (pair_inj (pair_inj (pair_inj eq).2).2).2).1
  exact e ▸ hq

private theorem blockOK (k x d q : M) (hq : Shape q) : correct (block k x d q) := by
  refine ⟨fun _ _ _ e => (different (by decide) e).elim,?_,
    fun _ _ e => (different (by decide) e).elim⟩
  intro _ _ _ _ eq
  have e := (pair_inj (pair_inj (pair_inj (pair_inj (pair_inj eq).2).2).2).2).1
  exact e ▸ hq

private theorem resultOK (x q : M) (hq : Shape q) : correct (result x q) := by
  refine ⟨fun _ _ _ e => (different (by decide) e).elim,
    fun _ _ _ _ e => (different (by decide) e).elim,?_⟩
  intro _ _ eq
  have e := (pair_inj (pair_inj (pair_inj eq).2).2).1
  exact e ▸ hq

private inductive Layout {n : Nat} : Term n → Term n → Prop where
  | term (l t : Term n) : Layout l (pairT (.num 3) t)
  | neg (l x d t : Term n) : Layout l (nodeT 4 [x,d,pairT (.num 2) t])
  | imp (l x d t : Term n) : Layout l (nodeT 4 [x,d,pairT (.num 3) t])
  | base (x d q : Term n) : Layout (nodeT 4 [x,d,q]) (nodeT 5 [.num 0,x,d,q])
  | successor (l j x d t : Term n) : Layout l (nodeT 5 [j,x,d,pairT (.num 2) t])
  | final (k x q : Term n) : Layout (nodeT 5 [k,x,.num 0,q]) (nodeT 6 [pairT k x,q])

private theorem layout (c : Clause) (hc : c ∈ I.Translate.program) : Layout c.lhs c.head := by
  rw [I.Translate.program,List.mem_append] at hc
  rcases hc with h|h
  · simp only [I.Translate.terms,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact .term _ _
  · simp only [I.Translate.formulas,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .neg _ _ _ _
    · exact .neg _ _ _ _
    · exact .imp _ _ _ _
    · exact .neg _ _ _ _
    · exact .neg _ _ _ _
    · exact .neg _ _ _ _
    · exact .neg _ _ _ _
    · exact .base _ _ _
    · exact .successor _ _ _ _ _
    · exact .final _ _ _

private theorem closed {n : Nat} {l r : Term n} (v : Layout l r)
    (γ : Fin n → M) (hl : correct (val γ l)) : correct (val γ r) := by
  cases v with
  | term l t => exact termOK (val γ t)
  | neg l x d t => exact matrixOK (val γ x) (val γ d) _ (.inl ⟨val γ t,rfl⟩)
  | imp l x d t => exact matrixOK (val γ x) (val γ d) _ (.inr ⟨val γ t,rfl⟩)
  | base x d q =>
    exact blockOK (num 0) (val γ x) (val γ d) (val γ q) (hl.1 _ _ _ rfl)
  | successor l k x d t =>
    exact blockOK (val γ k) (val γ x) (val γ d) _ (.inl ⟨val γ t,rfl⟩)
  | final k x q =>
    exact resultOK (pair (val γ k) (val γ x)) (val γ q) (hl.2.1 _ _ _ _ rfl)

theorem ordinary {x q : M} (h : sat (ext x (ext q Fin.elim0)) I.Translate.ordinary) :
    Shape q := by
  have ok : correct (result x q) :=
    LD.forceInvariant correctDef start (cs := I.Translate.program)
      (fun c hc γ left _ => closed (layout c hc) γ left)
      (ext x (ext q Fin.elim0)) (nodeT 6 [.var 0,.var 1]) h
  exact ok.2.2 x q rfl

end LTF.DESCENT.Translate
