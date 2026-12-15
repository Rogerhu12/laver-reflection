import LTF.DESCENT.TrialLogicDef
import LTF.RULES.Definable3

/-! Select the two readings on the same certificates. First freeze the
set-theoretic bits, then choose arithmetic bits from certificates agreeing
with the entire initial segment already requested. The second index is a
lower bound on the original cutoff, not a new cutoff for the obligations. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.TOP2.Branch LTF.RULES
variable {M : Type} [Ops M] [IsPA M]
  {Q R : M → (M → Prop) → (M → Prop) → Prop} {V F : M → Prop}

def Coupled (V F : M → Prop) (Q : M → (M → Prop) → (M → Prop) → Prop) :=
  ∀ n, ∃ k u v, lt n k ∧ Q k (bit u) (bit v) ∧
    (∀ i, lt i n → (V i ↔ bit u i)) ∧ (∀ i, lt i n → (F i ↔ bit v i))

namespace Coupled

theorem map (t : Coupled V F Q) (f : ∀ k U W, Q k U W → R k U W) :
    Coupled V F R := by
  intro n
  obtain ⟨k,u,v,h,q,s,a⟩ := t n
  exact ⟨k,u,v,h,f _ _ _ q,s,a⟩

theorem left {P : M → (M → Prop) → Prop} (t : Coupled V F Q)
    (f : ∀ k U W, Q k U W → P k U) : Traced V P := by
  intro n
  obtain ⟨k,u,v,h,q,s,_⟩ := t n
  exact ⟨k,bit u,h,f _ _ _ q,s⟩

theorem right {P : M → (M → Prop) → Prop} (t : Coupled V F Q)
    (f : ∀ k U W, Q k U W → P k W) : Traced F P := by
  intro n
  obtain ⟨k,u,v,h,q,_,a⟩ := t n
  exact ⟨k,bit v,h,f _ _ _ q,a⟩

theorem square (t : Coupled V F Q) (n : M) :
    ∃ k u v, lt n k ∧ Q k (bit u) (bit v) ∧
      (∀ i, lt i n → (V i ↔ bit u i)) ∧
      (∀ i j, lt i n → lt j n → (F (pair i j) ↔ bit v (pair i j))) := by
  obtain ⟨k,u,v,h,q,s,a⟩ := t (pair n n)
  have high := fst_lt_pair n n
  exact ⟨k,u,v,lt_trans high h,q,fun i l => s i (lt_trans l high),
    fun i j l r => a _ (pair_lt_pair l r)⟩

def projected (Q : M → (M → Prop) → (M → Prop) → Prop) (k u : M) :=
  ∃ v, Q k (bit u) (bit v)

def restricted (V : M → Prop) (Q : M → (M → Prop) → (M → Prop) → Prop) (b v : M) :=
  ∃ k u, lt b k ∧ Q k (bit u) (bit v) ∧ ∀ i, lt i b → (V i ↔ bit u i)

variable (d : Definable₃ (fun k u v : M => Q k (bit u) (bit v)))
include d

theorem projectedDef : Definable₂ (projected Q) := by
  unfold Definable₂ projected
  apply dp_ex
  exact app₃ d (dt_var (Fin.succ 0)) (dt_var (Fin.succ 1)) (dt_var 0)

theorem restrictedDef (e : Definable V) : Definable₂ (restricted V Q) := by
  unfold Definable₂ restricted
  repeat' first
    | apply app₃ d
    | apply app₁ e
    | apply dp_bit
    | apply dp_ex
    | apply dp_and
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dt_var

theorem choose (cofinal : ∀ b, ∃ k u v, lt b k ∧ Q k (bit u) (bit v)) :
    ∃ V F, Definable V ∧ Definable F ∧ Coupled V F Q := by
  have first : Late (projected Q) := by
    intro b
    obtain ⟨k,u,v,h,p⟩ := cofinal b
    exact ⟨k,u,h,v,p⟩
  have dp := projectedDef d
  let V := Read (projected Q)
  have dv : Definable V := DESCENT.Trial.readDef dp
  have second : Late (restricted V Q) := by
    intro b
    obtain ⟨k,u,h,⟨v,p⟩,s⟩ := first.matchAt dp (S b) (S b)
    exact ⟨S b,v,lt_succ_self _,k,u,h,p,s⟩
  have dr := restrictedDef d dv
  refine ⟨V,Read (restricted V Q),dv,DESCENT.Trial.readDef dr,?_⟩
  intro n
  obtain ⟨b,v,high,⟨k,u,h,p,s⟩,a⟩ := second.matchAt dr n n
  exact ⟨k,u,v,lt_trans high h,p,fun i l => s i (lt_trans l high),a⟩

#print axioms choose
end Coupled
end LTF.TOPQUOT
