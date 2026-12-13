import LTF.C.Named
import LTF.C.Upper
import LTF.C.Interpret

/-! Fixed expressions for the set-theoretic implication. Variable 0 holds
the threshold. Variables 1 and 2 are successive ordinals. Inner binders
in the embedding and arithmetic formulas are numbered starting at 3. -/
namespace LTF.C
open Laver Hilbert Hilbert.Formula
namespace World
open Uniform

def arithmetic {n : Nat} (p : Arith.Form n) :
    {q : Sat.Form n // ∀ (U : Type) (W : World U) (ρ : Arith.Env n),
      Sat.eval W.mem (fun _ => True) q (W.num ∘ ρ) ↔ p.eval ρ} := by
  let c : Env (Σ U : Type, World U × Arith.Env n) := {
    U := fun i => i.1
    w := fun i => i.2.1
    n := n
    env := fun i => i.2.1.num ∘ i.2.2
  }
  let s : Args c n := ⟨fun j i => c.env i j,fun j => ⟨j,fun _ => rfl⟩⟩
  let r := Env.formD p s
  refine ⟨r.val,fun U W ρ => ?_⟩
  have h := r.property ⟨U,W,ρ⟩
  have e : s.read ⟨U,W,ρ⟩ = ρ := funext fun j => W.index_num (ρ j)
  change _ ↔ p.eval (s.read ⟨U,W,ρ⟩) at h
  rw [e] at h
  exact h

def natural :
    {q : Sat.Form 1 // ∀ (U : Type) (W : World U) (x : U),
      Sat.eval W.mem (fun _ => True) q (fun _ => x) ↔ W.mem x W.omega} := by
  let c : Env (Σ U : Type, World U × U) := {
    U := fun i => i.1
    w := fun i => i.2.1
    n := 1
    env := fun i _ => i.2.2
  }
  let v : c.Var (fun i => i.2.2) := ⟨(0 : Fin 1),fun _ => rfl⟩
  let r := Env.natD v
  exact ⟨r.val,fun U W x => r.property ⟨U,W,x⟩⟩
end World

namespace Statement
def atSlot (p : Sat.Form 1) (x : Nat) : Formula := Sat.name p (fun _ => x) 3
def guard : Formula := atSlot World.natural.val 0
def embedding : Formula := atSlot World.graphFormula.val 0
def sigma : Formula := atSlot (World.arithmetic Arith.sigma).val 0

def successor (x y : Nat) :=
  all 7 (Formula.iff (mem 7 y) (imp (neg (mem 7 x)) (eq 7 x)))

def body (N E S : Formula) :=
  all 0 (imp N (all 1 (imp (successor 0 1)
    (all 2 (imp (successor 1 2) (imp (E.change 0 2) S))))))

def uniform : Formula := body guard embedding sigma

theorem slot_free (p : Sat.Form 1) (x y : Nat) (h : y ≠ x) :
    (atSlot p x).occurs y = false := Sat.name_free p _ _ _ (fun _ => h)

theorem guard_free (y : Nat) (h : y ≠ 0) : guard.occurs y = false := slot_free _ _ _ h
theorem embedding_free (y : Nat) (h : y ≠ 0) : embedding.occurs y = false := slot_free _ _ _ h
theorem sigma_free (y : Nat) (h : y ≠ 0) : sigma.occurs y = false := slot_free _ _ _ h

theorem safe {n : Nat} (p : Sat.Form n) (v : Fin n → Nat) (d : Nat) (hd : 2 < d) :
    (Sat.name p v d).allowed 0 2 = true := by
  induction p generalizing d with
  | eq | mem => rfl
  | neg _ ih => exact ih _ _ hd
  | and _ _ ih jh => simp [Sat.name,conj,allowed,ih _ _ hd,jh _ _ hd]
  | ex _ ih =>
    simp [Sat.name,ex,allowed,show d ≠ 2 by omega,ih _ (d+1) (by omega)]

theorem rename {n : Nat} (p : Sat.Form n) (v : Fin n → Nat) (d : Nat) (hd : 2 < d) :
    (Sat.name p v d).change 0 2 = Sat.name p (fun i => if v i = 0 then 2 else v i) d := by
  induction p generalizing d with
  | eq | mem => rfl
  | neg _ ih => simp [Sat.name,change,ih _ _ hd]
  | and _ _ ih jh => simp [Sat.name,conj,change,ih _ _ hd,jh _ _ hd]
  | ex _ ih =>
    have e : (fun i => if Sat.push d v i = 0 then 2 else Sat.push d v i) =
        Sat.push d (fun i => if v i = 0 then 2 else v i) := by
      funext j
      cases j using Fin.cases with
      | zero => simp [show d ≠ 0 by omega]
      | succ j => simp
    simp only [Sat.name,ex,change,ite_eq_right (show d ≠ 0 by omega),ih _ (d+1) (by omega),e]

theorem safe_embedding : embedding.allowed 0 2 = true := safe _ _ _ (by decide)
theorem shift_embedding : embedding.change 0 2 = atSlot World.graphFormula.val 2 :=
  rename World.graphFormula.val (fun _ => 0) 3 (by decide)

theorem closed (i : Nat) : uniform.occurs i = false := by
  rw [uniform,body,shift_embedding]
  by_cases h : i = 0
  · simp [occurs,h]
  have a := guard_free _ h
  have b := sigma_free _ h
  by_cases k : i = 1
  · simp [occurs,k,guard_free]
  by_cases j : i = 2
  · simp [occurs,successor,Formula.iff,conj,j,guard_free]
  simp [occurs,successor,Formula.iff,conj,h,k,j,a,b,slot_free _ _ _ j]

variable {U : Type} (W : World U) (ρ : Nat → U)
theorem succ_eval (x y : Nat) (hx : x ≠ 7) (hy : y ≠ 7) :
    holds W.mem ρ (successor x y) ↔ ρ y = W.succ (ρ x) := by
  simp only [successor,holds,Formula.iff,holds_conj,Formula.set,hx,hy,↓reduceIte]
  constructor
  · intro h
    apply W.ext
    intro z
    rw [W.mem_succ]
    have a := h z
    grind
  · intro h z
    rw [h,W.mem_succ]
    grind

theorem slot_eval (p : Sat.Form 1) (x : Nat) (h : x < 3) :
    holds W.mem ρ (atSlot p x) ↔ Sat.eval W.mem (fun _ => True) p (fun _ => ρ x) :=
  Sat.name_eval _ p (fun _ => x) 3 (fun _ => h) ρ

theorem guard_eval : holds W.mem ρ guard ↔ W.mem (ρ 0) W.omega :=
  (slot_eval W ρ _ _ (by decide)).trans (World.natural.property U W _)

theorem embedding_eval (x m : Nat) (h : x < 3) (e : ρ x = W.num m) :
    holds W.mem ρ (atSlot World.graphFormula.val x) ↔ W.EGraph m := by
  rw [slot_eval W ρ _ x h,e]
  exact World.graphFormula.property U W m

theorem sigma_eval (k : Nat) (e : ρ 0 = W.num k) :
    holds W.mem ρ sigma ↔ Arith.sigma.eval (Arith.push k Arith.empty) := by
  rw [sigma,slot_eval W ρ _ 0 (by decide),e]
  have t : (fun _ : Fin 1 => W.num k) = W.num ∘ Arith.push k Arith.empty := by
    funext i
    have h : i = 0 := Fin.ext (by omega)
    rw [h]
    rfl
  rw [t]
  exact (World.arithmetic Arith.sigma).property U W _

/-- Validation in a full well-founded external universe. -/
theorem model : holds W.mem ρ uniform := by
  rw [uniform,body,shift_embedding,holds]
  intro x
  rw [holds,guard_eval]
  change W.mem x W.omega → _
  intro hx
  obtain ⟨k,rfl⟩ := (W.mem_omega _).mp hx
  rw [holds]
  intro y
  rw [holds,succ_eval _ _ _ _ (by decide) (by decide)]
  change y = W.num (k+1) → _
  intro hy
  subst y
  rw [holds]
  intro z
  rw [holds,succ_eval _ _ _ _ (by decide) (by decide)]
  change z = W.num (k+2) → _
  intro hz
  subst z
  let t := Formula.set (Formula.set (Formula.set ρ 0 (W.num k)) 1 (W.num (k+1))) 2 (W.num (k+2))
  rw [holds,embedding_eval W t 2 (k+2) (by decide) rfl,sigma_eval W t k rfl]
  exact W.upper_sigma_eval k

end Statement
end LTF.C
