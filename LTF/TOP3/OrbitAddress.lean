import LTF.TOP3.OrbitCoordinate
import LTF.TOP3.OrbitRep

/-! The transfer, change of variable and scope of an address are
arithmetic predicates over the very same chain as the trial. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X B : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}

private def crossAt (L : Series T h H l) (r i j k q p : M) :=
  (∀ z, lt z r → ∃ u v, Coord L i j z u ∧ Coord L k q z v ∧ ActionAt T p u v) ∧
  ∃ u v w, Coord L i j r u ∧ Coord L k q r v ∧ ActionAt T p u w ∧ le w v

private theorem crossIff {r i j k q p : M} (hj : Row T h j) (hq : Row T h q)
    (hp : Row T h p) :
    crossAt L r i j k q p ↔
      (∀ z, lt z r → T.action p (image T j (L.col i) z) = image T q (L.col k) z) ∧
      le (T.action p (image T j (L.col i) r)) (image T q (L.col k) r) := by
  constructor
  · rintro ⟨all,_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,b⟩
    refine ⟨?_,b⟩
    intro z hz
    obtain ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,_,g⟩ := all z hz
    exact g
  · rintro ⟨all,b⟩
    exact ⟨fun z hz => ⟨_,_,⟨hj.small,rfl⟩,⟨hq.small,rfl⟩,hp.small,all z hz⟩,
      _,_,_,⟨hj.small,rfl⟩,⟨hq.small,rfl⟩,⟨hp.small,rfl⟩,b⟩

private def crosses (L : Series T h H l) (P : Slots T h M) (r a b : M) :=
  ∃ i j x k q y, a = addr i j x ∧ b = addr k q y ∧ Active L P r i j x ∧
    Active L P r k q y ∧ ∃ p, Row T h p ∧ P.push p x = y ∧ crossAt L r i j k q p

private theorem crossEq (L : Series T h H l) (P : Slots T h M) :
    Reach L P = crosses L P := by
  funext r a b
  apply propext
  constructor
  · rintro ⟨i,j,x,k,q,y,rfl,rfl,f,g,p,hp,v,w⟩
    exact ⟨i,j,x,k,q,y,rfl,rfl,f,g,p,hp,v,(crossIff f.2.1 g.2.1 hp).mpr w⟩
  · rintro ⟨i,j,x,k,q,y,rfl,rfl,f,g,p,hp,v,w⟩
    exact ⟨i,j,x,k,q,y,rfl,rfl,f,g,p,hp,v,(crossIff f.2.1 g.2.1 hp).mp w⟩

theorem reachDef (c : Chain T h H l X) (p : Env.Finite P B) :
    Definable₄ (fun r a b (_ : M) => Reach c.series P r a b) := by
  rw [crossEq]
  unfold Definable₄ crosses crossAt addr le
  repeat' first
    | apply app₄ (activeDef c p)
    | apply app₄ (coordDef c)
    | apply p.dpPush
    | apply dpRow
    | apply dpActionAt
    | apply dp_ex
    | apply dp_and
    | apply dp_all
    | apply dp_imp
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem switchDef (c : Chain T h H l X) (p : Env.Finite P B) (d : Env.Addressable e) :
    Definable₄ (Switch c.series e) := by
  unfold Definable₄ Switch addr
  repeat' first
    | apply app₄ (activeDef c p)
    | apply Env.dpAlter d
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem admitsDef (c : Chain T h H l X) (p : Env.Finite P B) :
    Definable₂ (Admits c.series P) := by
  unfold Definable₂ Admits addr
  repeat' first
    | apply app₄ (activeDef c p)
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

structure Addressed (L : Series T h H l) (e : Edit P) (atom : M → M → Prop) : Prop where
  scope : Definable₂ (Admits L P)
  reach : Definable₄ (fun r a b (_ : M) => Reach L P r a b)
  switch : Definable₄ (Switch L e)
  read : Definable₂ atom

theorem addressed (c : Chain T h H l X) (p : Env.Finite P B) (d : Env.Addressable e)
    {atom : M → M → Prop} (u : Definable₂ atom) : Addressed c.series e atom :=
  ⟨admitsDef c p,reachDef c p,switchDef c p d,u⟩

#print axioms addressed
end LTF.TOP3.Command
