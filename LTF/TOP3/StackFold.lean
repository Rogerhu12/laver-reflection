import LTF.TOP3.NameCert
import LTF.TOP3.AgeCodes

/-! A certificate of a fixed internal height. A node can consult
two certified predecessor nodes, which can coincide. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

variable {B : M → Prop} {R : M → M → M → M → Prop}

def Cell (B : M → Prop) (R : M → M → M → M → Prop) (c i x : M) :=
  (i = num 0 ∧ B x) ∨
    ∃ j y z, i = S j ∧ mark c j y ∧ mark c j z ∧ R j y z x

def Sound (B : M → Prop) (R : M → M → M → M → Prop) (c : M) :=
  ∀ i x, mark c i x → Cell B R c i x

def Fold (B : M → Prop) (R : M → M → M → M → Prop) (i x : M) :=
  ∃ c, Sound B R c ∧ mark c i x

theorem foldDef (b : Definable B) (r : Definable₄ R) : Definable₂ (Fold B R) := by
  unfold Definable₂ Fold Sound Cell S
  repeat' first
    | apply dp_mark
    | apply app₁ b
    | apply app₄ r
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem liftCell (h : Names.Covers c d) (w : Cell B R c i x) : Cell B R d i x := by
  rcases w with w|⟨j,y,z,e,a,b,r⟩
  · exact .inl w
  exact .inr ⟨j,y,z,e,h _ _ a,h _ _ b,r⟩

theorem record (s : Sound B R c) (t : Cell B R c i x) : Fold B R i x := by
  obtain ⟨w,g⟩ := Names.insertMark c i x
  have inc : Names.Covers c w := fun _ _ p => (g _ _).mpr (.inl p)
  refine ⟨w,?_,(g _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro j y p
  rcases (g _ _).mp p with v|⟨rfl,rfl⟩
  · exact liftCell inc (s j y v)
  exact liftCell inc t

theorem base : Fold B R (num 0) x ↔ B x := by
  constructor
  · rintro ⟨c,h,d⟩
    rcases h _ _ d with ⟨_,b⟩|⟨i,_,_,e,_⟩
    · exact b
    have bad := zero_lt_succ i
    rw [← e] at bad
    exact (lt_irrefl _ bad).elim
  intro t
  exact record (c := num 0) (fun i y q => (Names.no_mark i y q).elim) (.inl ⟨rfl,t⟩)

theorem more : Fold B R (S i) x ↔
    ∃ y z, Fold B R i y ∧ Fold B R i z ∧ R i y z x := by
  constructor
  · rintro ⟨c,h,d⟩
    rcases h _ _ d with ⟨e,_⟩|⟨j,y,z,e,a,b,r⟩
    · have bad := zero_lt_succ i
      rw [e] at bad
      exact (lt_irrefl _ bad).elim
    obtain rfl := succ_inj e
    exact ⟨y,z,⟨c,h,a⟩,⟨c,h,b⟩,r⟩
  rintro ⟨y,z,⟨c,h,a⟩,⟨d,k,b⟩,r⟩
  obtain ⟨w,g⟩ := Names.join c d
  have l : Names.Covers c w := fun _ _ p => (g _ _).mpr (.inl p)
  have u : Names.Covers d w := fun _ _ p => (g _ _).mpr (.inr p)
  refine record (c := w) ?_ (.inr ⟨i,y,z,rfl,l _ _ a,u _ _ b,r⟩)
  intro j v t
  rcases (g _ _).mp t with p|p
  · exact liftCell l (h _ _ p)
  exact liftCell u (k _ _ p)

#print axioms more
end LTF.TOP3.Command.Age.Stack
