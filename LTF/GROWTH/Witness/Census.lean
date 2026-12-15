import LTF.GROWTH.Witness.Report

/-! Definable records for the minimum decision at a coded site. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.TOPJOIN
open LTF.TOP3.Command.Names (Ok beta)
open LTF.RULES.LongTrial.Number (betaAnchor)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
  {w o last : Site L (finite g p) d} {B : Test (fieldFrame L (finite g p) d)}
  {R : Ramp L x} {pos : lt (num 0) h} {A : Apparatus L g p D f}

def reach (p : Env.Finite P b) (raw : Tri M) (u v a n : M) :=
  ∃ q y z b, Row T h q ∧ ActionAt T q u y ∧ ActionAt T q v z ∧
    lt z s ∧ P.push q a = b ∧ probe p raw y n b

theorem reachDef (g : Graded P raw rank s) (p : Env.Finite P b) :
    Definable₄ (reach p raw) := by
  unfold Definable₄ reach
  repeat' first
    | apply dpRow
    | apply dpActionAt
    | apply p.dpPush
    | apply (probeDef g p).dp
    | apply dp_ex
    | apply dp_and
    | apply dp_lt
    | apply dt_var
    | apply dt_const

theorem reachAt (C : M → M) :
    reach p raw (C (num 0)) (C (num 2)) a n ↔ allowed P (probe p raw) a C n := by
  constructor
  · rintro ⟨q,_,_,_,r,⟨_,rfl⟩,⟨_,rfl⟩,s,rfl,t⟩
    exact ⟨q,r,s,t⟩
  rintro ⟨q,r,s,t⟩
  exact ⟨q,_,_,_,r,⟨r.small,rfl⟩,⟨r.small,rfl⟩,s,rfl,t⟩

def stored (p : Env.Finite P b) (raw : Tri M) (d x j e u v : M) :=
  ∃ a, Env.At d b e j a ∧
    ((∀ n, le n x → ¬ reach p raw u v a n) ∨
    ∃ n m, le n x ∧ Precedes m n ∧ Env.At d b e (slotA (pick j)) (beta n) ∧
      Env.At d b e (slotB (pick j)) (beta m) ∧ probe p raw u n a ∧
      ∀ r, lt r n → ¬ reach p raw u v a r)

theorem storedDef (g : Graded P raw rank s) (p : Env.Finite P b) (d x : M) :
    Definable₄ (stored p raw d x) := by
  have low := reachDef g p
  have read := probeDef g p
  unfold Definable₄ stored Precedes slotA slotB pick beta LTF.H6.Names.ord le
  repeat' first
    | apply app₄ low
    | apply read.dp
    | apply Env.dpAt
    | apply dp_ex
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem storedAt (w : Site L (finite g p) d) :
    stored p raw d x j w.point.arg (w.point.col (num 0)) (w.point.col (num 2)) ↔
      Report x j w := by
  simp only [stored,Report,SlotAt,reachAt]

noncomputable def census (g : Graded P raw rank s) (p : Env.Finite P b)
    (R : Ramp L x) (pos : lt (num 0) h) (d i : M) :
    Test (fieldFrame L (finite g p) d) where
  holds w := ∀ j, i = pick j → Report x j w
  stable e a j z := (a j z).later R e
  cov e a j z := (a j z).move R pos e

theorem censusDef (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (R : Ramp c.series x) (pos : lt (num 0) h) (d k : M) :
    Indexed (census g p R pos d) k := by
  let A := fun i z => ∀ j, i = pick j → ∃ t q e u v,
    z = addr t q e ∧ Coord c.series t q (num 0) u ∧
      Coord c.series t q (num 2) v ∧ stored p raw d x j e u v
  refine ⟨A,?_,?_⟩
  · have reg := storedDef g p d x
    have co := coordDef c
    unfold A Definable₂ addr pick
    repeat' first
      | apply app₄ reg
      | apply app₄ co
      | apply dp_ex
      | apply dp_all
      | apply dp_imp
      | apply dp_and
      | apply dp_eq
      | apply dt_pair
      | apply dt_var
      | apply dt_const
  intro i _ w
  constructor
  · intro r j b
    obtain ⟨t,q,e,u,v,y,⟨_,yl⟩,⟨_,yh⟩,a⟩ := r j b
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj y
    apply (storedAt w).mp
    rw [w.col]
    unfold image
    rw [yl,yh]
    exact a
  intro r j b
  refine ⟨_,_,_,_,_,rfl,⟨w.row.small,?_⟩,⟨w.row.small,?_⟩,(storedAt w).mpr (r j b)⟩
  all_goals rw [w.col]; rfl

theorem censusKeep (g : Graded P raw rank s) (p : Env.Finite P b)
    (R : Ramp L x) (pos : lt (num 0) h) (d : M) (r : Pending i u) :
    Keeps (census g p R pos d i) u := by
  rintro w o e z j rfl
  exact (z j rfl).keep r e

#print axioms censusDef
end LTF.GROWTH.Witness
