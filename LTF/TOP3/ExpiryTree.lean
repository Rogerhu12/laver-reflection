import LTF.TOP3.ExpiryTable
import LTF.TOP3.ActivationQuant

/-! A dynamically bounded name at u has an internal upper marker
strictly below u. Every active member has two places in reserve
below the image of that marker. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

open Relative (Read Family)

def Below (T : Table s t) (A : Tri M) (J : M → M → Prop) (E U : M) :=
  ∀ j x, J j x → ∃ W, le (S (S W)) (T.action j U) ∧ A (T.action j E) W x

def node (p : Env.Finite P b) (raw : Tri M) (rank : M → M) (A : Tri M) (u U x : M) :=
  lt u s ∧ lt U u ∧ P.ok u x ∧
    (rank x = num 0 ∨ ∃ E c, le h E ∧ S E = u ∧
      Family P E (Read s b c) ∧ Delivered P raw E (Read s b c) x ∧
        Below T A (Read s b c) E U)

def Tree (p : Env.Finite P b) (raw : Tri M) (rank : M → M) :=
  largest (add s b) (node p raw rank)

theorem nodeMono (p : Env.Finite P b) (raw : Tri M) (rank : M → M) :
    monotone (node p raw rank) := by
  rintro A B inc u U x ⟨g,l,o,h⟩
  refine ⟨g,l,o,h.imp (fun g => g) ?_⟩
  rintro ⟨E,c,q,t,a,f,w⟩
  refine ⟨E,c,q,t,a,f,?_⟩
  intro j y hit
  obtain ⟨W,r,e⟩ := w j y hit
  exact ⟨W,r,inc _ _ _ e⟩

theorem Tree.unpack (o : Tree p raw rank u U x) :
    node p raw rank (Tree p raw rank) u U x :=
  post (nodeMono p raw rank) (add s b) u U x o

theorem deliveredDef (p : Env.Finite P b) (rows : Rows P raw) :
    expressed (fun E c x => Delivered P raw E (Read s b c) x) := by
  have eq (E c x : M) : Delivered P raw E (Read s b c) x ↔
      P.ok (S E) x ∧ ∀ j v y z r, Row T h j → ActionAt T j (S E) z →
        le z v → lt v s → P.push j x = r → (raw v y r ↔ Read s b c j y) := by
    constructor
    · rintro ⟨a,f⟩
      refine ⟨a,?_⟩
      rintro j v y _ _ w ⟨_,rfl⟩ k l rfl
      exact f j v y w k l
    rintro ⟨a,f⟩
    exact ⟨a,fun j v y w k l => f j v y _ _ w ⟨w.small,rfl⟩ k l rfl⟩
  unfold expressed Definable₄
  simp only [eq]
  unfold le S
  repeat' first
    | apply Matrix.dpRead
    | apply app₂ p.dom
    | apply p.dpPush
    | apply rows.dp
    | apply dpActionAt
    | apply dpRow
    | apply dp_and
    | apply dp_or
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem belowDef (T : Table s t) (b l : M) :
    Definable₄ (fun c k E U => Below T (read l k) (Read s b c) E U) := by
  unfold Definable₄ Below
  have conv (c x j : M) : Read s b c j x → lt j (pow (num 2) s) := fun o => o.1
  have action (c k E U j x : M) :
      (Read s b c j x → ∃ W, le (S (S W)) (T.action j U) ∧ read l k (T.action j E) W x) ↔
      (Read s b c j x → ∃ W a z, ActionAt T j U a ∧ ActionAt T j E z ∧
        le (S (S W)) a ∧ read l k z W x) := by
    constructor
    · intro f hit
      obtain ⟨W,a,r⟩ := f hit
      exact ⟨W,_,_,⟨conv _ _ _ hit,rfl⟩,⟨conv _ _ _ hit,rfl⟩,a,r⟩
    intro f hit
    obtain ⟨W,_,_,⟨_,rfl⟩,⟨_,rfl⟩,a,r⟩ := f hit
    exact ⟨_,a,r⟩
  simp only [action]
  unfold le S
  repeat' first
    | apply Matrix.dpRead
    | apply app₄ (readDef l)
    | apply dpActionAt
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

#print axioms Tree.unpack
end LTF.TOP3.Command.Heredity.Expiry
