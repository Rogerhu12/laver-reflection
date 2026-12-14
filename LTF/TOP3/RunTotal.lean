import LTF.TOP3.RunLoop

/-! All ten constructors of the original arithmetic graph terminate.
The structural induction is on the fixed program. The induction on
the iteration count in RunLoop ranges over the entire model. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B
variable {M : Type} [Ops M] {n : Nat}
  {a b c f : Raw.A} {x d i j k p q y z : M}

open Laver.Arith (Term)

private theorem leWitness (ρ : Fin n → M) (x y : Term n) :
    sat ρ (B.Order.le x y) ↔ ∃ t, val ρ y = add (val ρ x) t := by
  simp only [B.Order.le,sat_ex,sat,val_lift,val]
  rfl

variable [IsPA M]

private theorem subTotal (x y : M) :
    ∃ z, add z y = x ∨ z = num 0 ∧ ∃ t, y = add x t := by
  rcases lt_trichotomy x y with less|same|more
  · obtain ⟨t,e⟩ := lt_iff_add.mp less
    exact ⟨_,.inr ⟨rfl,_,e⟩⟩
  · exact ⟨num 0,.inl ((zero_add _).trans same.symm)⟩
  · obtain ⟨t,e⟩ := lt_iff_add.mp more
    exact ⟨S t,.inl ((add_comm ..).trans e.symm)⟩

theorem total (a : Raw.A) : ∀ x : M, ∃ y, Runs a x y := by
  induction a with
  | id => exact fun x => ⟨x,rfl⟩
  | lit i => exact fun _ => ⟨num i,rfl⟩
  | hd a ih =>
    intro x
    obtain ⟨u,h⟩ := ih x
    unfold Runs
    simp only [Raw.A.graph,Raw.bindOne,Raw.proj,↓reduceIte,satUnion,sat_ex,sat_and,
      satGraph,sat,valPair,val_lift,val]
    rcases H.zero_or_pair u with rfl|⟨p,q,rfl⟩
    · exact ⟨num 0,_,h,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨p,_,h,.inr ⟨q,rfl⟩⟩
  | tl a ih =>
    intro x
    obtain ⟨u,h⟩ := ih x
    unfold Runs
    simp only [Raw.A.graph,Raw.bindOne,Raw.proj,Bool.false_eq_true,↓reduceIte,satUnion,
      sat_ex,sat_and,satGraph,sat,valPair,val_lift,val]
    rcases H.zero_or_pair u with rfl|⟨p,q,rfl⟩
    · exact ⟨num 0,_,h,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨q,_,h,.inr ⟨p,rfl⟩⟩
  | comp f a u v =>
    intro x
    obtain ⟨z,h⟩ := v x
    obtain ⟨y,g⟩ := u z
    refine ⟨y,?_⟩
    unfold Runs
    rw [Raw.A.graph]
    simp only [Raw.bindOne,sat_ex,sat_and,satGraph,val_lift,val]
    exact ⟨z,h,g⟩
  | pair a b u v =>
    intro x
    obtain ⟨p,h⟩ := u x
    obtain ⟨q,g⟩ := v x
    refine ⟨pair p q,?_⟩
    unfold Runs
    rw [Raw.A.graph]
    simp only [Raw.bindTwo,Raw.bindOne,sat_ex,sat_and,satGraph,sat,valPair,val_lift,val]
    exact ⟨p,h,q,g,rfl⟩
  | add a b u v =>
    intro x
    obtain ⟨p,h⟩ := u x
    obtain ⟨q,g⟩ := v x
    refine ⟨add p q,?_⟩
    unfold Runs
    rw [Raw.A.graph]
    simp only [Raw.bindTwo,Raw.bindOne,sat_ex,sat_and,satGraph,sat,val_lift,val]
    exact ⟨p,h,q,g,rfl⟩
  | sub a b u v =>
    intro x
    obtain ⟨p,h⟩ := u x
    obtain ⟨q,g⟩ := v x
    obtain ⟨z,r⟩ := subTotal p q
    refine ⟨z,?_⟩
    unfold Runs
    rw [Raw.A.graph]
    simp only [Raw.bindTwo,Raw.bindOne,Raw.minus,leWitness,sat_ex,sat_and,satGraph,
      sat,satUnion,val_lift,val]
    exact ⟨p,h,q,g,r⟩
  | ite a b c f u v w t =>
    intro x
    obtain ⟨p,h⟩ := u x
    obtain ⟨q,g⟩ := v x
    unfold Runs
    simp only [Raw.A.graph,Raw.bindTwo,Raw.bindOne,Raw.branch,sat_ex,sat_and,satGraph,
      satUnion,sat,val_lift,val]
    by_cases e : p = q
    · obtain ⟨z,r⟩ := w x
      exact ⟨z,p,h,q,g,.inl ⟨e,r⟩⟩
    · obtain ⟨z,r⟩ := t x
      exact ⟨z,p,h,q,g,.inr ⟨e,r⟩⟩
  | prim a b f u v w =>
    intro x
    obtain ⟨d,h⟩ := u x
    obtain ⟨k,g⟩ := v x
    obtain ⟨z,r⟩ := loopTotal w x d k
    exact ⟨z,fromLoop h g r⟩

noncomputable def eval (a : Raw.A) (x : M) := Classical.choose (total a x)

theorem run (a : Raw.A) (x : M) : Runs a x (eval a x) := Classical.choose_spec (total a x)

theorem value (r : Runs a x y) : eval a x = y := runsUnique (run a x) r

theorem result (a : Raw.A) (x y : M) : Runs a x y ↔ eval a x = y :=
  ⟨value,fun e => e ▸ run a x⟩

theorem evalDef (a : Raw.A) : Definable₂ (fun x y : M => eval a x = y) := by
  have e : (fun x y : M => eval a x = y) = Runs a := by
    funext x y
    exact propext (result ..).symm
  rw [e]
  exact runsDef a

#print axioms total
#print axioms evalDef
end LTF.TOP3.Run
