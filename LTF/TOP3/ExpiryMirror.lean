import LTF.TOP3.ExpiryTable

/-! A pair of labels is related if both are legal, and matching
members can be chosen in both directions at every subsequent image.
At grade zero identical labels suffice, including future numerals. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

def matchAt (raw A : Tri M) (v x y : M) :=
  (∀ z, raw v z x → ∃ t, raw v t y ∧ A v z t) ∧
  (∀ t, raw v t y → ∃ z, raw v z x ∧ A v z t)

def mirrorStep (P : Slots T h M) (raw : Tri M) (rank : M → M) (A : Tri M) (u x y : M) :=
  lt u s ∧ P.ok u x ∧ P.ok u y ∧
    (x = y ∨ (lt (num 0) (rank x) ∧ lt (num 0) (rank y) ∧
      ∀ j v, Row T h j → le (T.action j u) v → lt v s →
        matchAt raw A v (P.push j x) (P.push j y)))

def Mirror (p : Env.Finite P b) (raw : Tri M) (rank : M → M) :=
  largest (add s b) (mirrorStep P raw rank)

theorem mirrorMono (P : Slots T h M) (raw : Tri M) (rank : M → M) :
    monotone (mirrorStep P raw rank) := by
  rintro A B inc u x y ⟨t,o,l,f⟩
  refine ⟨t,o,l,f.imp (fun z => z) ?_⟩
  rintro ⟨i,k,e⟩
  refine ⟨i,k,?_⟩
  intro j v w b a
  have h := e j v w b a
  constructor
  · intro z m
    obtain ⟨t,o,q⟩ := h.1 z m
    exact ⟨t,o,inc _ _ _ q⟩
  intro t m
  obtain ⟨z,o,q⟩ := h.2 t m
  exact ⟨z,o,inc _ _ _ q⟩

theorem Mirror.unpack (e : Mirror p raw rank u x y) :
    mirrorStep P raw rank (Mirror p raw rank) u x y :=
  post (mirrorMono P raw rank) (add s b) u x y e

variable (g : Graded P raw rank m)
include g

theorem mirrorStepDef (p : Env.Finite P b) :
    arithmetic (add s b) (mirrorStep P raw rank) := by
  have old : Definable (fun x => lt (num 0) (rank x)) := by
    have eq (x : M) : lt (num 0) (rank x) ↔ ∃ y, rank x = y ∧ lt (num 0) y :=
      ⟨fun t => ⟨_,rfl,t⟩,by rintro ⟨_,rfl,t⟩; exact t⟩
    unfold Definable
    simp only [eq]
    apply dp_ex
    exact dp_and (app₂ (R := fun x y => rank x = y) g.grades.graph (dt_var 1) (dt_var 0))
      (dp_lt (dt_const _) (dt_var 0))
  have iffStep (c u x y : M) :
      (∀ j v, Row T h j → le (T.action j u) v → lt v s →
        matchAt raw (read (add s b) c) v (P.push j x) (P.push j y)) ↔
      (∀ j v a z r, Row T h j → ActionAt T j u a → le a v → lt v s →
        P.push j x = z → P.push j y = r → matchAt raw (read (add s b) c) v z r) := by
    constructor
    · rintro f j v _ _ _ w ⟨_,rfl⟩ l k rfl rfl
      exact f j v w l k
    exact fun f j v w l k => f j v _ _ _ w ⟨w.small,rfl⟩ l k rfl rfl
  unfold arithmetic Definable₄ mirrorStep
  simp only [iffStep]
  unfold matchAt le
  repeat' first
    | apply app₁ old
    | apply app₂ p.dom
    | apply p.dpPush
    | apply g.context.rows.dp
    | apply app₄ (readDef (add s b))
    | apply dpActionAt
    | apply dpRow
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_var
    | apply dt_const

theorem mirrorDef (p : Env.Finite P b) : expressed (Mirror p raw rank) :=
  largestDef (mirrorStepDef g p)

theorem introduceMirror (o : mirrorStep P raw rank (Mirror p raw rank) u x y) :
    Mirror p raw rank u x y := by
  have low (z : M) (e : P.ok u z) := lt_of_lt_of_le (p.small e) (le_add_left s b)
  exact introduce (mirrorStepDef g p) (mirrorMono P raw rank)
    ⟨lt_of_lt_of_le o.1 (le_add_right ..),low _ o.2.1,low _ o.2.2.1⟩ o

#print axioms mirrorDef
end LTF.TOP3.Command.Heredity.Expiry
