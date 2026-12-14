import LTF.TOP3.StackFold

/-! The guards form a list ordered from its oldest (countdown)
end to its newest end. Validity of a new guard requires its full
interval in the preceding order. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

def First (a : M) := ∃ n x y, a = pair n (pair x y) ∧ x = add n y

def Pass (_ : M) (i : M) (_ : M) (a : M) :=
  ∃ n x y g h t, a = pair n (pair (pair x g) (pair y h)) ∧ i = pair t (pair x y) ∧
    h = add g t ∧ S h = mul (S g) (pow (num 2) n)

def Walk (i n x y : M) := Fold First Pass i (pair n (pair x y))

def Lower (a : M) := ∃ x y, a = pair x y ∧ le y x

def Extend (_ : M) (i : M) (_ : M) (a : M) :=
  ∃ x y g h, a = pair (pair x g) (pair y h) ∧ i = pair x y ∧ le g h

def Push (i x y : M) := Fold Lower Extend i (pair x y)

def Admit (i x y a : M) := ∃ g, a = pair x g ∧ Walk i g x y

def Live (K : M) := Fold (fun x => le x K) Admit

theorem walkDef : Definable₄ (Walk (M := M)) := by
  have b : Definable (First (M := M)) := by unfold First pair; definable
  have e : Definable₄ (Pass (M := M)) := by
    unfold Definable₄ Pass pair S
    definable
  unfold Definable₄ Walk
  exact app₂ (foldDef b e) (dt_var 0) (dt_pair (dt_var 1) (dt_pair (dt_var 2) (dt_var 3)))

theorem pushDef : Definable₄ (fun i x y (_ : M) => Push i x y) := by
  have b : Definable (Lower (M := M)) := by unfold Lower pair le; definable
  have e : Definable₄ (Extend (M := M)) := by
    unfold Definable₄ Extend pair le
    definable
  unfold Definable₄ Push
  exact app₂ (foldDef b e) (dt_var 0) (dt_pair (dt_var 1) (dt_var 2))

theorem liveDef (K : M) : Definable₂ (Live K) := by
  apply foldDef
  · unfold le
    definable
  unfold Definable₄ Admit
  apply dp_ex
  exact dp_and (dp_eq (dt_var 4) (dt_pair (dt_var 2) (dt_var 0)))
    (app₄ walkDef (dt_var 1) (dt_var 0) (dt_var 2) (dt_var 3))

theorem walkZero : Walk (num 0) n x y ↔ x = add n y := by
  unfold Walk
  rw [base]
  constructor
  · rintro ⟨k,u,v,e,t⟩
    obtain ⟨rfl,g⟩ := pair_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj g
    exact t
  exact fun t => ⟨_,_,_,rfl,t⟩

theorem pushZero : Push (num 0) x y ↔ le y x := by
  unfold Push
  rw [base]
  constructor
  · rintro ⟨u,v,e,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact t
  exact fun t => ⟨_,_,rfl,t⟩

theorem liveZero : Live K (num 0) x ↔ le x K := base

theorem liveStep : Live K (S i) a ↔
    ∃ x g y, a = pair x g ∧ Live K i x ∧ Live K i y ∧ Walk i g x y := by
  unfold Live
  rw [more]
  constructor
  · rintro ⟨x,y,f,q,g,rfl,t⟩
    exact ⟨x,g,y,rfl,f,q,t⟩
  rintro ⟨x,g,y,rfl,f,q,t⟩
  exact ⟨x,y,f,q,g,rfl,t⟩

#print axioms liveDef
#print axioms liveStep
end LTF.TOP3.Command.Age.Stack
