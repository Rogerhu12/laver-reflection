import LTF.TOP2.BranchSlots

/-!
# From original command numbers to renamed closed commands

Every quantifier in the original formula binds its numerical slot.
In Raw.run it binds a slot with a separate tag. A free variable of
a subformula must therefore be compared at two potentially different
indices. Under a binder, retain only pairs of untouched indices, and
add the pair of newly bound indices. This handles repeated binders.

The two update lemmas below concern one fixed column. They use the
same allowed value on both sides and cost no time step.
-/
namespace LTF.TOP2.Branch.Alpha
open LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.LA2.Checker (equal opposite arrow quant)
open Raw (name binder compile run separate)

def under {M : Type} (q : M → M → Prop) (x y i j : M) : Prop :=
  (i = x ∧ j = y) ∨ (i ≠ x ∧ j ≠ y ∧ q i j)

inductive Match {M : Type} [Ops M] : (M → M → Prop) → M → M → Prop where
  | eq {q : M → M → Prop} {i j m n : M} (a : q i m) (b : q j n) :
      Match q (equal i j) (equal m n)
  | mem {q : M → M → Prop} {i j m n : M} (a : q i m) (b : q j n) :
      Match q (LTF.H.pack 1 [i,j]) (LTF.H.pack 1 [m,n])
  | neg {q : M → M → Prop} {a b : M} (sub : Match q a b) :
      Match q (opposite a) (opposite b)
  | imp {q : M → M → Prop} {a b c e : M} (l : Match q a c) (r : Match q b e) :
      Match q (arrow a b) (arrow c e)
  | all {q : M → M → Prop} {x y a b : M} (body : Match (under q x y) a b) :
      Match q (quant x a) (quant y b)

section Syntax
variable {M : Type} [Ops M] [IsPA M]

def Fresh (φ : Nat → M) := ∀ i j, j ≠ i → φ j ≠ binder i

theorem Fresh.bind {φ : Nat → M} (fresh : Fresh φ) (x : Nat) :
    Fresh (setAt φ x (binder x)) := by
  intro i j ne
  by_cases e : j = x
  · rw [setAt,if_pos e]
    intro h
    exact ne (e.trans (num_inj.mp (pair_inj h).2))
  rw [setAt,if_neg e]
  exact fresh i j ne

theorem align (p : Fm) :
    ∀ (q : M → M → Prop) (φ : Nat → M), Fresh φ →
      (∀ i, p.free i = true → q (num i) (φ i)) →
      Match q (num p.code) (compile p φ) := by
  induction p with
  | eq i j =>
    intro q φ _ agree
    have code : (num (Fm.eq i j).code : M) = equal (num i) (num j) := by
      simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl
    rw [code,compile]
    exact .eq (agree i (by simp [Fm.free])) (agree j (by simp [Fm.free]))
  | mem i j =>
    intro q φ _ agree
    have code : (num (Fm.mem i j).code : M) = LTF.H.pack 1 [num i,num j] := by
      simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl
    rw [code,compile]
    exact .mem (agree i (by simp [Fm.free])) (agree j (by simp [Fm.free]))
  | neg p ih =>
    intro q φ fresh agree
    have code : (num (Fm.neg p).code : M) = opposite (num p.code) := by
      simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl
    rw [code,compile]
    exact .neg (ih q φ fresh agree)
  | imp p r ih jh =>
    intro q φ fresh agree
    have code : (num (Fm.imp p r).code : M) = arrow (num p.code) (num r.code) := by
      simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl
    rw [code,compile]
    exact .imp (ih q φ fresh (fun i h => agree i (by simp [Fm.free,h])))
      (jh q φ fresh (fun i h => agree i (by simp [Fm.free,h])))
  | all i p ih =>
    intro q φ fresh agree
    have code : (num (Fm.all i p).code : M) = quant (num i) (num p.code) := by
      simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl
    rw [code,compile]
    apply Match.all
    apply ih _ _ (fresh.bind i)
    intro j h
    by_cases e : j = i
    · rw [setAt,if_pos e,e]
      exact .inl ⟨rfl,rfl⟩
    rw [setAt,if_neg e]
    exact .inr ⟨fun a => e (num_inj.mp a),fresh i j e,agree j (by simp [Fm.free,e,h])⟩

theorem closed (p : Fm) (θ : Nat → M) (quiet : ∀ i, p.free i = false) :
    Match (fun _ _ => False) (num p.code) (run p θ) := by
  apply align p _ (name ∘ θ)
  · exact fun i j _ => (Raw.separate i (θ j)).symm
  intro i hi
  rw [quiet i] at hi
  contradiction

end Syntax

variable {M W : Type} [Ops M] (R : Slots.Layout M W)
    {q : M → M → Prop} {u x y e f g : M}

def Aligned (q : M → M → Prop) (e f : M) :=
  ∀ i j, q i j → ∀ z, R.read e i z ↔ R.read f j z

def Away (x e g : M) := ∀ i, i ≠ x → ∀ z, R.read e i z ↔ R.read g i z

theorem left (a : Aligned R q e f) (hx : lt x R.width) (hy : lt y R.width)
    (fv : R.valid u f) (gv : R.valid u g) (change : Away R x e g) :
    ∃ v, R.valid u v ∧ Away R y f v ∧ Aligned R (under q x y) g v := by
  obtain ⟨z,hit⟩ := R.get gv hx
  obtain ⟨v,ok,off,other⟩ := R.put fv hy (R.legal gv hit)
  refine ⟨v,ok,off,?_⟩
  intro i j rel t
  rcases rel with ⟨rfl,rfl⟩|⟨hi,hj,h⟩
  · exact ⟨fun k => by rw [R.single gv k hit]; exact other,
      fun k => by rw [R.single ok k other]; exact hit⟩
  exact (change i hi t).symm.trans ((a i j h t).trans (off j hj t))

theorem right (a : Aligned R q e f) (hx : lt x R.width) (hy : lt y R.width)
    (ev : R.valid u e) (gv : R.valid u g) (change : Away R y f g) :
    ∃ v, R.valid u v ∧ Away R x e v ∧ Aligned R (under q x y) v g := by
  have rev : Aligned R (fun j i => q i j) f e :=
    fun j i h z => (a i j h z).symm
  obtain ⟨v,ok,off,swap⟩ := left R rev hy hx ev gv change
  refine ⟨v,ok,off,?_⟩
  intro i j h z
  refine (swap j i ?_ z).symm
  rcases h with ⟨a,b⟩|⟨a,b,c⟩
  · exact .inl ⟨b,a⟩
  exact .inr ⟨b,a,c⟩

#print axioms align
#print axioms closed
#print axioms left
#print axioms right
end LTF.TOP2.Branch.Alpha
