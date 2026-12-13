import LTF.C.Arithmetic
import LT.LTForm

/-! A compiler from arithmetic to pure membership, uniform over the
external universes. Computation of the syntax uses no choice of a formula. -/
namespace LTF.C.World.Uniform
open Laver
variable {I : Type 1} {c : Env I} {n : Nat}

structure Args (c : Env I) (n : Nat) where
  val : Fin n → ∀ i, c.U i
  isVar : ∀ j, c.Var (val j)

namespace Args
noncomputable def read (s : Args c n) (i : I) : Arith.Env n := fun j => (c.w i).indexOf (s.val j i)

def lift (s : Args c n) : Args c.up n :=
  ⟨fun j i => s.val j i.1,fun j => (s.isVar j).old⟩

def pack (s : Args c n) (j : Fin (n+1)) : Σ x : ∀ i, c.up.U i, c.up.Var x :=
  Fin.cases ⟨_,Env.new c⟩ (fun j => ⟨_,s.lift.isVar j⟩) j

def bind (s : Args c n) : Args c.up (n+1) where
  val j := (s.pack j).1
  isVar j := (s.pack j).2

theorem read_bind (s : Args c n) (i : I) (x : c.U i) :
    s.bind.read ⟨i,x⟩ = Arith.push ((c.w i).indexOf x) (s.read i) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simp [read,bind,pack,lift,Arith.push,Env.up]
end Args

namespace Env
variable {x z : ∀ i, c.U i}

def indexD (vx : c.Var x) (vz : c.Var z) :
    c.D (fun i => z i = (c.w i).num ((c.w i).indexOf (x i))) := by
  have h := ((natD vx).conj (eq vz vx)).disj ((natD vx).neg.conj (numD 0 vz))
  apply h.congr
  intro i
  by_cases hx : (c.w i).mem (x i) (c.w i).omega
  · obtain ⟨a,ha⟩ := ((c.w i).mem_omega _).mp hx
    simp only [ha,(c.w i).num_omega,(c.w i).index_num,true_and,not_true,false_and,or_false]
  · have he := mt ((c.w i).mem_omega _).mpr hx
    simp [hx,indexOf,he]

def Writes (s : Args c n) (t : Arith.Term n) (z : ∀ i, c.U i) :=
  c.D (fun i => z i = (c.w i).num (t.eval (s.read i)))

def bin {s : Args c n} {t u : Arith.Term n} (op : Nat → Nat → Nat)
    (hd : ∀ {a b z : ∀ i, c.up.up.U i}, c.up.up.Var a → c.up.up.Var b →
      c.up.up.Var z → c.up.up.D (fun i => (c.up.up.w i).NumGraph op (a i) (b i) (z i)))
    (vz : c.Var z) (dt : Writes s.lift.lift t (fun i => i.1.2))
    (du : Writes s.lift.lift u (fun i => i.2)) :
    c.D (fun i => z i = (c.w i).num (op (t.eval (s.read i)) (u.eval (s.read i)))) := by
  have h : c.D (fun i => ∃ a b,
      a = (c.w i).num (t.eval (s.read i)) ∧ b = (c.w i).num (u.eval (s.read i)) ∧
      (c.w i).NumGraph op a b (z i)) := by
    apply ex
    apply ex
    exact D.conj dt (D.conj du (hd (new c).old (new _) vz.old.old))
  apply h.congr
  intro i
  have k := (c.w i).numGraph_iff op (t.eval (s.read i)) (u.eval (s.read i)) (z i)
  exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => k.mp h,fun h => ⟨_,_,rfl,rfl,k.mpr h⟩⟩

def termD {I : Type 1} {c : Env I} {n : Nat} {z : ∀ i, c.U i} (t : Arith.Term n) (s : Args c n) (vz : c.Var z) : Writes s t z := by
  cases t with
  | var j => exact indexD (s.isVar j) vz
  | num a => exact numD a vz
  | add t u =>
    exact bin (s := s) (t := t) (u := u) Nat.add (fun a b d => addD a b d) vz
      (termD t s.lift.lift (new c).old) (termD u s.lift.lift (new _))
  | mul t u =>
    exact bin (s := s) (t := t) (u := u) Nat.mul (fun a b d => mulD a b d) vz
      (termD t s.lift.lift (new c).old) (termD u s.lift.lift (new _))
  | pow t u =>
    exact bin (s := s) (t := t) (u := u) Nat.pow (fun a b d => powD a b d) vz
      (termD t s.lift.lift (new c).old) (termD u s.lift.lift (new _))

def atom (s : Args c n) (t u : Arith.Term n) (P : ∀ i, c.U i → c.U i → Prop)
    (h : c.up.up.D (fun i => P i.1.1 i.1.2 i.2)) :
    c.D (fun i => P i ((c.w i).num (t.eval (s.read i))) ((c.w i).num (u.eval (s.read i)))) := by
  have d : c.D (fun i => ∃ a b, a = (c.w i).num (t.eval (s.read i)) ∧
      b = (c.w i).num (u.eval (s.read i)) ∧ P i a b) := by
    apply ex
    apply ex
    exact D.conj (termD t s.lift.lift (new c).old)
      (D.conj (termD u s.lift.lift (new _)) h)
  exact d.congr fun _ => by simp

def formD {I : Type 1} {c : Env I} {n : Nat} (p : Arith.Form n) (s : Args c n) : c.D (fun i => p.eval (s.read i)) := by
  cases p with
  | eq t u =>
    apply (atom s t u (fun _ => Eq) (eq (new c).old (new _))).congr
    exact fun i => ⟨(c.w i).num_eq,congrArg (c.w i).num⟩
  | lt t u =>
    apply (atom s t u (fun i => (c.w i).mem) (mem (new c).old (new _))).congr
    intro i
    rw [(c.w i).mem_num,Arith.Form.eval]
    exact ⟨fun ⟨_,h,e⟩ => ((c.w i).num_eq e).symm ▸ h,fun h => ⟨_,h,rfl⟩⟩
  | neg p => exact (formD p s).neg
  | imp p q => exact (formD p s).imp (formD q s)
  | all p =>
    have d : c.D (fun i => ∀ x, (c.w i).mem x (c.w i).omega →
        p.eval (s.bind.read ⟨i,x⟩)) := by
      apply all
      exact (natD (new c)).imp (formD p s.bind)
    apply d.congr
    intro i
    constructor
    · intro r k
      have a := r _ ((c.w i).num_omega k)
      rwa [Args.read_bind,(c.w i).index_num] at a
    · intro r x _
      rw [Args.read_bind]
      exact r _

end Env
end LTF.C.World.Uniform
