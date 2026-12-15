import LTF.TOPJOIN.PairDef
import LTF.TOPJOIN.Margin
import LTF.TOPJOIN.Moving

/-! The members of the graph travel with the same original row.
After j, this includes the graph at arguments between old images. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Graph
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v d f q x y z l r a c E : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

def Payload (g : Graded P raw rank s) (p : Env.Finite P b) (d f u E j z : M) :=
  Row T h j ∧ lt (T.action j E) s ∧
    ∃ x y, Moving.Link (slots g p) d f j x y ∧ Ordered g p (T.action j u) x y z

theorem payloadDef (g : Graded P raw rank s) (p : Env.Finite P b) (d f u E : M) :
    Definable₂ (Payload g p d f u E) := by
  have eq (j z : M) : Payload g p d f u E j z ↔
      ∃ v w x y, ActionAt T j E v ∧ lt v s ∧ ActionAt T j u w ∧
        (Row T h j ∧ Moving.Link (slots g p) d f j x y) ∧ Ordered g p w x y z := by
    constructor
    · rintro ⟨r,t,x,y,e,o⟩
      exact ⟨_,_,x,y,⟨r.small,rfl⟩,t,⟨r.small,rfl⟩,⟨r,e⟩,o⟩
    rintro ⟨_,_,x,y,⟨_,rfl⟩,t,⟨_,rfl⟩,⟨r,e⟩,o⟩
    exact ⟨r,t,x,y,e,o⟩
  have mark {n : Nat} {J X Y : (Fin n → M) → M} (a : DT J) (b : DT X) (c : DT Y) :
      DP (fun σ => Row T h (J σ) ∧ Moving.Link (slots g p) d f (J σ) (X σ) (Y σ)) :=
    app₄ (R := fun j x y (_ : M) => Row T h j ∧ Moving.Link (slots g p) d f j x y)
      (Moving.linkDef (finite g p) d f) a b c c
  unfold Definable₂
  simp only [eq]
  repeat' first
    | apply mark
    | apply dpActionAt
    | apply app₄ (orderedDef g p)
    | apply dp_and
    | apply dp_ex
    | apply dp_lt
    | apply dt_const
    | apply dt_var

theorem Payload.low (a : Payload g p d f u E j z) :
    (slots g p).ok (T.action j u) z := by
  obtain ⟨_,_,_,_,_,m⟩ := a
  exact m.ok

variable (g : Graded P raw rank s) (p : Env.Finite P b) (m : Margin T h d f u E)
include m

theorem payloadFamily :
    Relative.Family (slots g p) E (Payload g p d f u E) where
  defin := payloadDef g p d f u E
  small a := ⟨a.1,a.2.1,(slots g p).extend a.low (T.act_mono m.bundle) a.2.1⟩
  congr := by
    rintro j k z _ w e ⟨_,t,x,y,a,o⟩
    have b := Moving.congr (restrictedLocal g p) m.row m.low m.sourceBound m.targetBound e t a
    rw [e.atCoord _ m.bundle] at o
    rw [e.top] at t
    exact ⟨w,t,x,y,b,o⟩
  move := by
    rintro j q k z r c t ⟨w,_,x,y,a,o⟩
    have b := Moving.move (restrictedLocal g p) m.row m.low r c
      (lt_of_le_of_lt (T.act_mono m.sourceBound) t) (lt_of_le_of_lt (T.act_mono m.targetBound) t) a
    refine ⟨c.row r w,t,_,_,b,?_⟩
    have l := lt_of_le_of_lt (T.act_mono m.bundle) t
    rw [c.action] at l ⊢
    exact o.move r l

theorem store :
    ∃ e, Represents g p E (Payload g p d f u E) e :=
  collectLow g (payloadFamily g p m) m.second m.baseBound m.room (fun _ _ a => a.low)

/-- This is total after every live translation, independently of how
many new arguments exist at that image of the source. -/
theorem covers (r : Row T h j) (sm : lt (T.action j E) s)
    (o : (slots g p).ok (T.action j d) x) :
    ∃ z, Payload g p d f u E j z ∧
      Ordered g p (T.action j u) x (P.push (T.star j f) x) z := by
  have a : Moving.Link (slots g p) d f j x (P.push (T.star j f) x) := ⟨o,rfl⟩
  have t := lt_of_le_of_lt (T.act_mono m.targetBound) sm
  have valid := Moving.valid m.row m.low t a
  obtain ⟨z,b⟩ := makeOrdered ((slots g p).extend o (T.act_mono m.source) t)
    valid (le_trans m.base (le_trans (T.act_ge (le_of_lt m.live) j) (T.act_mono m.source)))
    (gapSix m.first (lt_of_le_of_lt (T.act_mono m.bundle) sm))
    (lt_of_le_of_lt (T.act_mono m.bundle) sm)
  exact ⟨z,⟨r,sm,x,_,a,b⟩,b⟩

#print axioms payloadFamily
#print axioms store
#print axioms covers
end LTF.TOP3.Command.Heredity.Expiry.Graph
