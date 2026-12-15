import LTF.TOP3.LookLinked

/-! Match all visible and future members, including a comparison
between a ground name and a name from a new layer. The arithmetic
relation is the greatest one on the same bounded cube. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q d H X w x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}


def fullStep (P : Slots T h M) (raw A : Tri M) (u x y : M) :=
  lt u s ∧ P.ok u x ∧ P.ok u y ∧
    ∀ j v, Row T h j → le (T.action j u) v → lt v s →
      matchAt raw A v (P.push j x) (P.push j y)

def Full (p : Env.Finite P b) (raw : Tri M) :=
  largest (add s b) (fullStep P raw)

theorem fullMono (P : Slots T h M) (raw : Tri M) :
    monotone (fullStep P raw) := by
  rintro A B inc u x y ⟨t,o,l,e⟩
  refine ⟨t,o,l,?_⟩
  intro j v w b a
  have h := e j v w b a
  constructor
  · intro z m
    obtain ⟨t,o,q⟩ := h.1 z m
    exact ⟨t,o,inc _ _ _ q⟩
  intro t m
  obtain ⟨z,o,q⟩ := h.2 t m
  exact ⟨z,o,inc _ _ _ q⟩


theorem Full.unpack (e : Full p raw u x y) :
    fullStep P raw (Full p raw) u x y :=
  post (fullMono P raw) (add s b) u x y e

theorem fullStepDef (g : Graded P raw rank m) (p : Env.Finite P b) :
    arithmetic (add s b) (fullStep P raw) := by
  have iffStep (c u x y : M) :
      (∀ j v, Row T h j → le (T.action j u) v → lt v s →
        matchAt raw (read (add s b) c) v (P.push j x) (P.push j y)) ↔
      (∀ j v a z r, Row T h j → ActionAt T j u a → le a v → lt v s →
        P.push j x = z → P.push j y = r → matchAt raw (read (add s b) c) v z r) := by
    constructor
    · rintro f j v _ _ _ w ⟨_,rfl⟩ l k rfl rfl
      exact f j v w l k
    exact fun f j v w l k => f j v _ _ _ w ⟨w.small,rfl⟩ l k rfl rfl
  unfold arithmetic Definable₄ fullStep
  simp only [iffStep]
  unfold matchAt le
  repeat' first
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


theorem fullDef (g : Graded P raw rank m) (p : Env.Finite P b) : expressed (Full p raw) :=
  largestDef (fullStepDef g p)

theorem introduceFull (g : Graded P raw rank m) (o : fullStep P raw (Full p raw) u x y) :
    Full p raw u x y := by
  have low (z : M) (e : P.ok u z) := lt_of_lt_of_le (p.small e) (le_add_left s b)
  exact introduce (fullStepDef g p) (fullMono P raw)
    ⟨lt_of_lt_of_le o.1 (le_add_right ..),low _ o.2.1,low _ o.2.2.1⟩ o

#print axioms fullDef
end LTF.TOP3.Command.Heredity.Expiry
