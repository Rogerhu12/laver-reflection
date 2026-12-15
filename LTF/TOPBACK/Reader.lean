import LTF.TOPBACK.Path
import LTF.TOPBACK.Run

/-! Read a formula from the actual instance generator. Only the two
moving slots need an arithmetical equality test for names. The standard
comparison is used for the fixed empty and successor templates, and
for the one fixed body of the embedding assertion. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]

open LTF.B.Fm (Holds setAt)
open LTF.B.HeadCheck (Runs)
open LTF.LA2.Checker (arrow quant opposite)

structure Reader (A : Presentation M X) where
  holds : M → M → Prop
  env : M → Nat → X
  put : M → Nat → X → M
  defined : Definable₂ holds
  named : ∀ i, Definable₂ (fun e a => env e i = A.read a)
  edit : ∀ e i x, env (put e i x) = setAt (env e) i x
  standard : ∀ (f : B.Fm) e, holds (num f.code) e ↔ Holds A.mem (env e) f
  neg : ∀ a e, holds (opposite a) e ↔ ¬ holds a e
  imp : ∀ a b e, holds (arrow a b) e ↔ (holds a e → holds b e)
  all : ∀ i a e, holds (quant (num i) a) e ↔ ∀ x, holds a (put e i x)

namespace Reader
variable {A : Presentation M X} (R : Reader A) {t m u k q a : M} {i j : Nat}

theorem pack (i : Nat) (q a e : M) :
    R.holds (bind (num i) q a) e ↔
      ∃ x, R.holds q (R.put e i x) ∧ R.holds a (R.put e i x) := by
  rw [bind,R.neg,R.all,Classical.not_forall]
  apply exists_congr
  intro x
  rw [R.imp,R.neg,Classical.not_imp,Classical.not_not]

def Reads (t m : M) (i : Nat) (k q : M) := le k m →
  ∀ a e, Gets t k a → R.env e i = A.read a → R.holds q e

theorem readsDef (t m : M) (i : Nat) : Definable₂ (R.Reads t m i) := by
  have g := gets_def t
  have n := R.named i
  have d := R.defined
  unfold Reads le
  definable
  exact app₂ n (dt_var 0) (dt_var 1)

variable [IsPA M] (p : A.Path t m)
include p

theorem first (i : Nat) : R.Reads t m i (num 0) (num (B.nm 0 i).code) := by
  intro _ a e h n
  rw [R.standard,B.holds_nm,n]
  exact p.readZero h

theorem next (different : j ≠ i) (ih : R.Reads t m i k q) :
    R.Reads t m j (S k) (advance i j q) := by
  intro small a e h n
  have low := lt_of_lt_of_le (lt_succ_self k) small
  obtain ⟨b,g⟩ := p.total (le_of_lt low)
  unfold advance
  apply (R.pack i _ _ _).mpr
  refine ⟨A.read b,ih (le_of_lt low) b _ g ?_,?_⟩
  · simp [R.edit,setAt]
  rw [R.standard,B.holds_succAt,R.edit]
  simp [setAt,different,n]
  exact p.readSucc small g h

theorem driver : Driver (R.Reads t m 0) (R.Reads t m 1) where
  first := R.readsDef _ _ _
  second := R.readsDef _ _ _
  zero₀ := R.first p 0
  zero₁ := R.first p 1
  step₀ := fun _ _ => R.next p (by decide : (0 : Nat) ≠ 1)
  step₁ := fun _ _ => R.next p (by decide : (1 : Nat) ≠ 0)

theorem emitted (issued : Runs (B.Raw.instanceCode B.embedding) m u) (cell : Gets t m a) :
    ∃ q, u = goal q ∧ ∀ e, R.env e 0 = A.read a → R.holds q e := by
  obtain ⟨q,e,h⟩ := (R.driver p).original issued
  exact ⟨q,e,fun f r => h (le_refl _) a f cell r⟩

theorem accepts (issued : Runs (B.Raw.instanceCode B.embedding) m u) (cell : Gets t m a)
    (body : ∀ θ : Nat → X, θ 0 = A.read a → Holds A.mem θ B.embedding.body) :
    ∀ e, R.holds u e := by
  obtain ⟨q,rfl,numAt⟩ := R.emitted p issued cell
  intro e
  apply (R.pack 0 _ _ _).mpr
  have at0 : R.env (R.put e 0 (A.read a)) 0 = A.read a := by simp [R.edit,setAt]
  exact ⟨A.read a,numAt _ at0,(R.standard _ _).mpr (body _ at0)⟩

end Reader

#print axioms Reader.emitted
#print axioms Reader.accepts
end LTF.TOPBACK
