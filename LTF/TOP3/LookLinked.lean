import LTF.TOP3.LookExpiry
import LTF.TOP3.ExpiryMatch

/-! Matching representatives in the restricted domain can be
tested at the same moment and moved by exactly the same row. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}

structure Linked (g : Graded P raw rank m) (p : Env.Finite P b) (u x y : M) : Prop where
  left : (slots g p).ok u x
  right : (slots g p).ok u y
  matchesAt : Mirror p raw rank u x y

theorem linkedSelf (o : (slots g p).ok u x) : Linked g p u x x :=
  ⟨o,o,mirrorRefl g p (oldOk g o)⟩

theorem Linked.act (e : Linked g p u x y) (w : Row T h j) (v : lt (T.action j u) s) :
    Linked g p (T.action j u) (P.push j x) (P.push j y) :=
  ⟨(slots g p).valid e.left w v,(slots g p).valid e.right w v,
    Mirror.act g e.matchesAt w v⟩

theorem Linked.higher (e : Linked g p u x y) (l : le u v) (a : lt v s) :
    Linked g p v x y :=
  ⟨(slots g p).extend e.left l a,(slots g p).extend e.right l a,Mirror.raise g e.matchesAt l a⟩

theorem Linked.now (e : Linked g p u x y) (t : le h s) :
    matchAt raw (Linked g p) u x y := by
  have b := Mirror.now g e.matchesAt t
  constructor
  · intro z a
    obtain ⟨w,r,f⟩ := b.1 z a
    exact ⟨w,r,child g p e.left a,child g p e.right r,f⟩
  intro w r
  obtain ⟨z,a,f⟩ := b.2 w r
  exact ⟨z,a,child g p e.left a,child g p e.right r,f⟩

theorem linkedDef (g : Graded P raw rank m) (p : Env.Finite P b) :
    expressed (Linked g p) := by
  unfold expressed Definable₄
  have eq (u x y : M) : Linked g p u x y ↔
      (slots g p).ok u x ∧ (slots g p).ok u y ∧ Mirror p raw rank u x y :=
    ⟨fun a => ⟨a.left,a.right,a.matchesAt⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩
  simp only [eq]
  exact dp_and (app₂ (finite g p).dom (dt_var 0) (dt_var 1))
    (dp_and (app₂ (finite g p).dom (dt_var 0) (dt_var 2))
      ((mirrorDef g p).dp (dt_var 0) (dt_var 1) (dt_var 2)))

#print axioms Linked.now
#print axioms linkedDef
end LTF.TOP3.Command.Heredity.Expiry
