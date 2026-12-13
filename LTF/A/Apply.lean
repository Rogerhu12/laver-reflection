import LTF.A.Compile
import LTF.A.Complete
import LTF.A.Truth
import LTF.A.SubGraph
namespace LTF.A.Outer
open Laver.Arith (Term Form BForm Context Proof PA empty)
abbrev Args := Laver.Arith.Sub
variable {n m : Nat}

def two (x y : Term n) : Args 2 n := fun i => Fin.cases x (fun _ => y) i
def three (x y z : Term n) : Args 3 n := fun i => Fin.cases x (two y z) i
def bin (p : Form 2) (x y : Term n) := p.sub (two x y)
def tri (p : Form 3) (x y z : Term n) := p.sub (three x y z)

@[simp] theorem bin_sub (p : Form 2) (x y : Term n) (s : Args n m) :
    (bin p x y).sub s = bin p (x.sub s) (y.sub s) := by
  unfold bin
  rw [form_comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl
@[simp] theorem tri_sub (p : Form 3) (x y z : Term n) (s : Args n m) :
    (tri p x y z).sub s = tri p (x.sub s) (y.sub s) (z.sub s) := by
  unfold tri
  rw [form_comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j <;> rfl

def syntaxTest : BForm 2 := (formG (.var 0) (.var 1)).out
def formed (b l : Term n) := bin syntaxTest.toForm b l
def instanceGraph (b a q : Term n) :=
  tri (substG (.var 0) (.var 1) (.var 2)).out b a q
def payload (b a z : Term n) :=
  tri (payloadG (.var 0) (.var 1) (.var 2)).out b a z
def truth (b a : Term n) := Form.ex (payload b.lift a.lift (.var 0))

theorem formed_spec (ρ : Env n) (b l : Term n) :
    (formed b l).eval ρ ↔ formSigma1 (b.eval ρ) (l.eval ρ) = true := by
  rw [formed,bin,Form.eval_sub,BForm.toForm_correct,syntaxTest,Bd.eval_out,
    formG_spec,formSigma1_iff]
  change (∃ t, ∃ p : Bd (l.eval ρ + t), b.eval ρ = Code.cons t p.code) ↔ _
  constructor
  · rintro ⟨t,p,h⟩
    exact ⟨⟨t,p⟩,h.symm⟩
  · rintro ⟨⟨t,p⟩,h⟩
    exact ⟨t,p,h.symm⟩

theorem instance_spec (ρ : Env n) (b a q : Term n) :
    (instanceGraph b a q).eval ρ ↔
      formSigma1 (b.eval ρ) (Code.length (a.eval ρ)) = true ∧
      substCode (b.eval ρ) (a.eval ρ) = q.eval ρ := by
  rw [instanceGraph,tri,Form.eval_sub,Fm.eval_out,substG_spec]
  rfl

def Witness (b a z : Nat) : Prop := ∃ p : Block (Code.length a), p.code = b ∧
    ∃ u : Env p.arity, (u.append (readEnv a)).code = z ∧ p.body.eval (u.append (readEnv a))

theorem payload_spec (ρ : Env n) (b a z : Term n) :
    (payload b a z).eval ρ ↔ Witness (b.eval ρ) (a.eval ρ) (z.eval ρ) := by
  rw [payload,tri,Form.eval_sub,Fm.eval_out,payloadG_spec]
  rfl

theorem truth_spec (ρ : Env n) (b a : Term n) :
    (truth b a).eval ρ ↔ trSigma1 (b.eval ρ) (a.eval ρ) := by
  simp only [truth,Form.eval_ex,payload_spec,Term.eval_lift,Term.eval]
  constructor
  · rintro ⟨_,p,hp,u,_,he⟩
    exact ⟨p,hp,u,he⟩
  · rintro ⟨p,hp,u,he⟩
    exact ⟨(u.append (readEnv (a.eval ρ))).code,p,hp,u,rfl,he⟩

@[simp] theorem formed_sub (b l : Term n) (s : Args n m) :
    (formed b l).sub s = formed (b.sub s) (l.sub s) := bin_sub ..
@[simp] theorem instance_sub (b a q : Term n) (s : Args n m) :
    (instanceGraph b a q).sub s = instanceGraph (b.sub s) (a.sub s) (q.sub s) := tri_sub ..
@[simp] theorem payload_sub (b a z : Term n) (s : Args n m) :
    (payload b a z).sub s = payload (b.sub s) (a.sub s) (z.sub s) := tri_sub ..
@[simp] theorem truth_sub (b a : Term n) (s : Args n m) :
    (truth b a).sub s = truth (b.sub s) (a.sub s) := by
  change Form.ex ((payload b.lift a.lift (.var 0)).sub s.up) = _
  rw [payload_sub,lift_sub,lift_sub]
  rfl

theorem form_code (j : Nat) (p : Block j) {Γ : Context n} :
    Proof Γ (formed (.num p.code) (.num j)) := by
  have h : PA (formed (.num p.code) (.num j)) := by
    have e := (formed_spec empty (.num p.code) (.num j)).mpr (formSigma1_code p)
    exact (verify syntaxTest (two (.num p.code) (.num j))).1 e
  have a := proof_sub h (m := n) Fin.elim0
  rw [formed_sub, Term.sub, Term.sub] at a
  exact a.closed

theorem payload_intro {Γ : Context n} {b a z : Term n} (h : Proof Γ (payload b a z)) :
    Proof Γ (truth b a) := by
  apply Proof.exI z
  rw [Form.inst,payload_sub,lift_plug,lift_plug]
  exact h

end LTF.A.Outer
