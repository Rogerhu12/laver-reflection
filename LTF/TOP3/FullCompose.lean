import LTF.TOP3.FullMatch

/-! Converse and composition of matches are postfixed. Earlier
matched copies are included, also for ground members that become
visible only at a later coordinate. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q d H X w x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}


private theorem coinduct {B : Tri M} (f : expressed B)
    (cl : closed (fullStep P raw) B) (hit : B u x y) :
    Full p raw u x y := by
  have bound (u x y : M) (h : B u x y) : box (add s b) u x y := by
    obtain ⟨sm,l,r,_⟩ := cl u x y h
    exact ⟨lt_of_lt_of_le sm (le_add_right ..),
      lt_of_lt_of_le (p.small l) (le_add_left ..),
      lt_of_lt_of_le (p.small r) (le_add_left ..)⟩
  obtain ⟨a,e⟩ := present f bound
  refine ⟨a,?_⟩
  rw [e]
  exact ⟨cl,hit⟩


variable (G : Graded P raw rank m)
include G

theorem Mirror.full (e : Mirror p raw rank u x y) : Full p raw u x y := by
  refine coinduct (mirrorDef G p) ?_ e
  intro u x y q
  obtain ⟨t,a,b,_⟩ := q.unpack
  refine ⟨t,a,b,?_⟩
  intro j v row l t
  rcases q.unpack.2.2.2 with rfl|⟨_,_,m⟩
  · have h := P.extend (P.valid a row (lt_of_le_of_lt l t)) l t
    exact ⟨fun z m => ⟨z,m,mirrorRefl G p (G.context.rows.member h m)⟩,
      fun z m => ⟨z,m,mirrorRefl G p (G.context.rows.member h m)⟩⟩
  exact m j v row l t

theorem Full.rev (e : Full p raw u x y) : Full p raw u y x := by
  let A := fun u x y => Full p raw u y x
  have f : expressed A := by
    unfold expressed Definable₄ A
    exact (fullDef G p).dp (dt_var 0) (dt_var 2) (dt_var 1)
  refine coinduct f ?_ e
  intro u x y h
  change Full p raw u y x at h
  obtain ⟨sm,v,w,q⟩ := h.unpack
  exact ⟨sm,w,v,fun j u k l s => ⟨(q j u k l s).2,(q j u k l s).1⟩⟩

theorem Full.chain (e : Full p raw u x y) (r : Full p raw u y z) : Full p raw u x z := by
  let A := fun u x z => ∃ y, Full p raw u x y ∧ Full p raw u y z
  have f : expressed A := by
    unfold expressed Definable₄ A
    apply dp_ex
    exact dp_and ((fullDef G p).dp (dt_var 1) (dt_var 2) (dt_var 0))
      ((fullDef G p).dp (dt_var 1) (dt_var 0) (dt_var 3))
  refine coinduct f ?_ ⟨y,e,r⟩
  rintro u x z ⟨y,e,r⟩
  obtain ⟨sm,a,b,c⟩ := e.unpack
  obtain ⟨_,_,d,h⟩ := r.unpack
  refine ⟨sm,a,d,?_⟩
  intro j v row size t
  have first := c j v row size t
  have next := h j v row size t
  constructor
  · intro q hit
    obtain ⟨i,v,q₁⟩ := first.1 q hit
    obtain ⟨k,m,q₂⟩ := next.1 i v
    exact ⟨k,m,i,q₁,q₂⟩
  intro q hit
  obtain ⟨i,v,q₂⟩ := next.2 q hit
  obtain ⟨k,m,q₁⟩ := first.2 i v
  exact ⟨k,m,i,q₁,q₂⟩


#print axioms Full.chain
end LTF.TOP3.Command.Heredity.Expiry
