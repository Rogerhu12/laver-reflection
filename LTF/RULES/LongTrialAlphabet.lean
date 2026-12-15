import LTF.RULES.LongTrialVisible

/-! One Square alphabet on the existing graded hierarchy. Equality
is tested at the next coordinate of the same front, so its row
cutoff is exactly the cutoff supplied by compression. -/
namespace LTF.RULES.LongTrial.Guard
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord bag mem mem_ord mem_bag comparable)
open LTF.TOP3.Command.Names (Ok Depth Fits)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}
open Relative (Relation through)
variable {H X : M} {L : Series T h H l}

def equalAt (g : Graded P raw rank m) (p : Env.Finite P b) :
    Relation (slots g p) (S (num 0)) where
  holds a C := Full p raw (C (S (num 0))) a.1 a.2
  move := fun _ _ w k t => Full.act g t w k
  raise := fun _ j _ _ l t => Full.raise g t l j.top

abbrev memberAt (g : Graded P raw rank m) (p : Env.Finite P b) :=
  through (restrictedRows g p) (equalAt g p)

def compare (L : Series T h H l) (p : Env.Finite P b) (raw : Tri M) (i j x y : M) :=
  ∃ v, Coord L i j (S (num 0)) v ∧ Full p raw v x y

def observe (L : Series T h H l) (p : Env.Finite P b) (raw : Tri M) (i j x y : M) :=
  ∃ u, Coord L i j (num 0) u ∧ ∃ z, raw u z y ∧ compare L p raw i j x z

theorem compareDef (c : Chain T h H l X) (g : Graded P raw rank m) (p : Env.Finite P b) :
    Definable₄ (compare c.series p raw) := by
  unfold Definable₄ compare
  apply dp_ex
  exact dp_and (app₄ (coordDef c) (dt_var 1) (dt_var 2) (dt_const _) (dt_var 0))
    ((fullDef g p).dp (dt_var 0) (dt_var 3) (dt_var 4))

theorem observeDef (c : Chain T h H l X) (g : Graded P raw rank m) (p : Env.Finite P b) :
    Definable₄ (observe c.series p raw) := by
  unfold Definable₄ observe
  apply dp_ex
  apply dp_and (app₄ (coordDef c) (dt_var 1) (dt_var 2) (dt_const _) (dt_var 0))
  apply dp_ex
  exact dp_and (g.context.rows.dp (dt_var 1) (dt_var 0) (dt_var 5))
    (app₄ (compareDef c g p) (dt_var 2) (dt_var 3) (dt_var 4) (dt_var 0))

theorem compareAt (w : Row T h j) :
    compare L p raw i j x y ↔ Full p raw (image T j (L.col i) (S (num 0))) x y :=
  ⟨fun ⟨_,⟨_,e⟩,t⟩ => by cases e; exact t,fun t => ⟨_,⟨w.small,rfl⟩,t⟩⟩

theorem observeAt (w : Row T h j) :
    observe L p raw i j x y ↔
      Visible p raw (image T j (L.col i) (num 0)) (image T j (L.col i) (S (num 0))) x y := by
  constructor
  · rintro ⟨u,⟨_,e⟩,z,r,f⟩
    cases e
    exact ⟨z,r,(compareAt w).mp f⟩
  rintro ⟨z,r,f⟩
  exact ⟨_,⟨w.small,rfl⟩,z,r,(compareAt w).mpr f⟩

def letters (c : Chain T h H l X) (g : Graded P raw rank m) (p : Env.Finite P b) :
    Env.Square.Alphabet c.series (finite g p) (equalAt g p) (memberAt g p) where
  eq := compare c.series p raw
  mem := observe c.series p raw
  eqDef := compareDef c g p
  memDef := observeDef c g p
  eqDisplay := fun w => compareAt w
  memDisplay := fun w => observeAt w
  self := fun f o => fullSelf g p (P.extend (oldOk g o)
    (f.mono (zero_le _) (le_refl _)) f.top)
  symm := by
    intro C x y _ _ _ a
    change Full p raw (C (S (num 0))) x y at a
    exact Full.rev g a
  eqCongr := by
    intro C x y u z f _ _ _ _ a b t
    change Full p raw (C (S (num 0))) x u at a
    change Full p raw (C (S (num 0))) y z at b
    change Full p raw (C (S (num 0))) x y at t
    exact Full.chain g (Full.rev g a) (Full.chain g t b)
  memCongr := by
    intro C x y u z f ox oy ou oz a b t
    change Full p raw (C (S (num 0))) x u at a
    change Full p raw (C (S (num 0))) y z at b
    have low := f.inc (zero_lt_succ _) (le_refl _)
    apply (visible g f.base (oldOk g ou) (oldOk g oz) low f.top).mpr
    exact presentCongr g f.base a b
      ((visible g f.base (oldOk g ox) (oldOk g oy) low f.top).mp t)

abbrev Coded (c : Chain T h H l X) (g : Graded P raw rank m) (p : Env.Finite P b)
    (v d : M) :=
  Good c.series (Env.edit (finite g p) d) ((letters c g p).table d) v d

theorem write {d : M} (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (hi : lt d H) :
    ∃ v, Coded c g p v d ∧ Legal c g p v hi :=
  Env.Square.build c (letters c g p) (succ_le_of_lt (lt_of_le_of_lt (zero_le _) hi)) hi

#print axioms letters
#print axioms write
end LTF.RULES.LongTrial.Guard
