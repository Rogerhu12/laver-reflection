import LTF.TOP3.ExpiryRows

/-! Greatest relations on a fixed internal cube. A certificate is a
single PA bit mask closed under the prescribed checks. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
abbrev Tri (M : Type) := M → M → M → Prop
variable {A B : Tri M} {F : Tri M → Tri M}

def box (l u x y : M) := lt u l ∧ lt x l ∧ lt y l
def read (l c u x y : M) := box l u x y ∧ mark c (pair u x) y

def arithmetic (l : M) (F : Tri M → Tri M) :=
  Definable₄ (fun c u x y => F (read l c) u x y)

def monotone (F : Tri M → Tri M) :=
  ∀ A B : Tri M, (∀ u x y, A u x y → B u x y) →
    ∀ u x y, F A u x y → F B u x y

def closed (F : Tri M → Tri M) (A : Tri M) :=
  ∀ u x y, A u x y → F A u x y

def largest (l : M) (F : Tri M → Tri M) (u x y : M) :=
  ∃ c, closed F (read l c) ∧ read l c u x y

def expressed (A : Tri M) :=
  Definable₄ (fun u x y (_ : M) => A u x y)

theorem expressed.dp (f : expressed A) {n : Nat} {p q r : (Fin n → M) → M}
    (a : DT p) (b : DT q) (c : DT r) :
    DP (fun v => A (p v) (q v) (r v)) :=
  app₄ (R := fun u x y (_ : M) => A u x y) f a b c c

theorem readDef (l : M) : Definable₄ (read l) := by
  unfold Definable₄ read box
  repeat' first
    | apply dp_and
    | apply dp_lt
    | apply dp_mark
    | apply dt_pair
    | apply dt_const
    | apply dt_var

theorem largestDef (f : arithmetic l F) : expressed (largest l F) := by
  unfold expressed Definable₄ largest closed
  repeat' first
    | apply app₄ (R := fun c u x y => F (read l c) u x y) f
    | apply app₄ (readDef l)
    | apply dp_and
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dt_var

theorem present (a : expressed A) (small : ∀ u x y, A u x y → box l u x y) :
    ∃ c, read l c = A := by
  let Q := fun i y => ∃ u x, i = pair u x ∧ A u x y
  have g : Definable₂ Q := by
    unfold Definable₂ Q
    repeat' first
      | apply a.dp
      | apply dp_and
      | apply dp_ex
      | apply dp_eq
      | apply dt_pair
      | apply dt_var
  obtain ⟨c,_,f⟩ := square g (add (pair l l) l)
  refine ⟨c,?_⟩
  funext u x y
  have eq (e : box l u x y) : mark c (pair u x) y ↔ A u x y := by
    rw [f _ _ (lt_of_lt_of_le (pair_bound e.1 e.2.1) (le_add_right ..))
      (lt_of_lt_of_le e.2.2 (le_add_left ..))]
    constructor
    · rintro ⟨i,j,z,b⟩
      obtain ⟨rfl,rfl⟩ := pair_inj z
      exact b
    exact fun b => ⟨_,_,rfl,b⟩
  exact propext ⟨fun t => (eq t.1).mp t.2,fun t => ⟨small u x y t,(eq (small u x y t)).mpr t⟩⟩

theorem post (m : monotone F) (l : M) : closed F (largest l F) := by
  rintro u x y ⟨c,g,t⟩
  exact m _ _ (fun _ _ _ v => ⟨c,g,v⟩) u x y (g _ _ _ t)

theorem introduce (f : arithmetic l F) (m : monotone F)
    (sm : box l u x y) (h : F (largest l F) u x y) : largest l F u x y := by
  let G := fun a b c => largest l F a b c ∨ (a = u ∧ b = x ∧ c = y)
  have d : expressed G := by
    unfold expressed Definable₄ G
    repeat' first
      | apply (largestDef f).dp
      | apply dp_or
      | apply dp_and
      | apply dp_eq
      | apply dt_var
      | apply dt_const
  have b : ∀ i j k, G i j k → box l i j k := by
    rintro i j k (⟨_,_,w⟩|⟨rfl,rfl,rfl⟩)
    · exact w.1
    exact sm
  obtain ⟨c,eq⟩ := present d b
  refine ⟨c,?_⟩
  rw [eq]
  refine ⟨?_,.inr ⟨rfl,rfl,rfl⟩⟩
  intro i j k g
  apply m (largest l F) G (fun _ _ _ w => .inl w) i j k
  rcases g with t|⟨rfl,rfl,rfl⟩
  · exact post m l _ _ _ t
  exact h

#print axioms introduce
end LTF.TOP3.Command.Heredity.Expiry
