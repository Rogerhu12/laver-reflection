import LTF.TOP3.FullCompose

/-! Match after raising a coordinate or acting by a row. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q d H X w x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}


theorem Full.now (e : Full p raw u x y) (base : le h s) :
    matchAt raw (Full p raw) u x y := by
  obtain ⟨t,a,b,d⟩ := e.unpack
  have k := d _ _ (Row.zero T base) (Or.inr (T.atZero (le_of_lt t))) t
  rwa [P.unit a,P.unit b] at k

variable (G : Graded P raw rank m)
include G

theorem fullSelf (q : Env.Finite P b) (o : P.ok u x) :
    Full q raw u x x :=
  Mirror.full G (mirrorRefl G q o)

theorem Full.raise (e : Full p raw u x y) (l : le u v) (t : lt v s) :
    Full p raw v x y := by
  obtain ⟨_,a,b,f⟩ := e.unpack
  exact introduceFull G ⟨t,P.extend a l t,P.extend b l t,
    fun j d r n => f j d r (le_trans (T.act_mono l) n)⟩

theorem Full.act (e : Full p raw u x y)
    (w : Row T h j) (l : lt (T.action j u) s) :
    Full p raw (T.action j u) (P.push j x) (P.push j y) := by
  obtain ⟨_,a,b,f⟩ := e.unpack
  apply introduceFull G
  refine ⟨l,P.valid a w l,P.valid b w l,?_⟩
  intro q v r o m
  obtain ⟨z,c⟩ := compose T q j
  have bound : le (T.action z u) v := by rw [c.action]; exact o
  have lim := lt_of_le_of_lt bound m
  rw [P.mul a r w c lim,P.mul b r w c lim]
  exact f z v (c.row r w) bound m

def presentIn (p : Env.Finite P b) (raw : Tri M) (u x y : M) :=
  ∃ z, raw u z y ∧ Full p raw u x z

theorem presentDef (p : Env.Finite P b) : expressed (presentIn p raw) := by
  unfold expressed Definable₄ presentIn
  apply dp_ex
  exact dp_and (G.context.rows.dp (dt_var 1) (dt_var 0) (dt_var 3))
    ((fullDef G p).dp (dt_var 1) (dt_var 2) (dt_var 0))

theorem presentRaw (ok : P.ok u y) (r : raw u x y) : presentIn p raw u x y :=
  ⟨x,r,fullSelf G p (G.context.rows.member ok r)⟩

theorem presentCongr (base : le h s)
    (a : Full p raw u x z) (b : Full p raw u y w) (q : presentIn p raw u x y) :
    presentIn p raw u z w := by
  obtain ⟨i,t,n⟩ := q
  obtain ⟨j,r,e⟩ := (b.now base).1 i t
  exact ⟨j,r,Full.chain G (Full.rev G a) (Full.chain G n e)⟩

#print axioms Full.act
#print axioms presentCongr
end LTF.TOP3.Command.Heredity.Expiry
