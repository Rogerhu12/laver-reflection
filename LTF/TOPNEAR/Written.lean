import LTF.TOPNEAR.Reply

/-! The same price predicates can be read arithmetically from a
single PA assignment and the positive and negative bits of its row. -/
namespace LTF.TOPJOIN.Near
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup existsLookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {e' : M}

def saved (v d b a u : M) :=
  Event (fun q e => AtRow (Pos v) d b q e u)
    (fun q e => AtRow (Neg v) d b q e u) a

theorem savedDef (v d b : M) : Definable₂ (saved v d b) := by
  have pos : Definable₂ (Pos v) := dpPos (dt_const v) (dt_var 0) (dt_var 1)
  have neg : Definable₂ (Neg v) := dpNeg (dt_const v) (dt_var 0) (dt_var 1)
  unfold Definable₂ saved Event Reply entry Key price witness address quant LTF.H.pack S
  simp only [List.foldr]
  repeat' first
    | apply LTF.DESCENT.Trial.dpRow pos
    | apply LTF.DESCENT.Trial.dpRow neg
    | apply app₄ changeDef
    | apply LTF.H6.Assignment.dpLookup
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem written (tbl : Certified c g p v d) (hi : lt d H)
    (room : le (fresh k) d) : Indexed (post c g p v hi) k := by
  refine ⟨saved v d b,savedDef v d b,?_⟩
  intro a r w
  have pos {q e : M} (l : lt q d) :
      AtRow (Pos v) d b q e (code w) ↔ win v hi w q e :=
    rowPos tbl hi l w.row w.col
  have neg {q e : M} (l : lt q d) :
      AtRow (Neg v) d b q e (code w) ↔ lose v hi w q e :=
    rowNeg tbl hi l w.row w.col
  constructor
  · rintro t z i q e key rfl
    have ch := lowCode (lt_trans (queryLow z i q e) r) room
    have sm := tokenLow r room
    exact (t z i q e key rfl).map (pos ch).mp (fun _ _ _ => (neg sm).mp)
      (pos sm).mp (fun _ _ => (neg (subLow ch)).mp)
  rintro t z i q e key rfl
  have ch := lowCode (lt_trans (queryLow z i q e) r) room
  have sm := tokenLow r room
  exact (t z i q e key rfl).map (pos ch).mpr (fun _ _ _ => (neg sm).mpr)
    (pos sm).mpr (fun _ _ => (neg (subLow ch)).mpr)

#print axioms written
end LTF.TOPJOIN.Near
