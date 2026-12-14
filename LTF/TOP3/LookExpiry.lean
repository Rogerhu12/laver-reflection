import LTF.TOP3.LookBuild
import LTF.TOP3.ExpiryLaws

/-! The grade-zero objects stay exactly the old names.
Every positive-grade parent has its members at a strictly earlier
bound, including members tested only in a later domain. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Look)
variable {M : Type} [Ops M] [IsPA M] {s t h b m u x : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
variable (g : Graded P raw rank m) (p : Env.Finite P b)

theorem oldPresent (o : Names.Ok s u x) : (slots g p).ok u x := by
  have a := g.base.first.mpr o
  have l : lt (num 0) u := by
    rcases o.2.view with ⟨i,_,_,f,_⟩|⟨i,_,_,f,_⟩ <;> exact lt_of_le_of_lt (zero_le _) f
  exact ⟨_,treeZero g p a.1 l a.2⟩

theorem restrictedOrigin : Original (slots g p) raw rank where
  first := ⟨fun ⟨v,e⟩ => g.base.first.mp ⟨oldOk g v,e⟩,
    fun v => ⟨oldPresent g p v,(g.base.first.mpr v).2⟩⟩
  step := fun v w t => g.base.step v w t
  entry := fun v => g.base.entry v

theorem restrictedSupport : Look.Support (slots g p) raw rank := by
  rintro u y ⟨U,e⟩ pos
  obtain ⟨small,_,o,d⟩ := e.unpack
  rcases d with z|⟨E,c,base,rfl,a,f,q⟩
  · rw [z] at pos
    exact (lt_irrefl _ pos).elim
  refine ⟨E,lt_succ_self _,?_⟩
  intro v x w t
  have sm := lt_trans (lt_succ_self _) small
  have row := Row.zero T (le_trans base (le_of_lt sm))
  have k : raw (S E) x y := by
    by_cases l : lt v (S E)
    · exact g.context.rows.up (oldOk g w) (le_of_lt l) small t
    · obtain ⟨r,h,b⟩ := g.finiteSupport o pos
      have ox := P.extend (b v x (oldOk g w) t) (le_of_lt h) small
      exact g.context.descend ox o (le_of_not_lt l) (g.context.initial (oldOk g w)).1 t
  have z := f.2 _ _ x row (.inr (T.atZero (le_of_lt small))) small
  rw [P.unit o] at z
  obtain ⟨W,_,v'⟩ := q _ _ (z.mp k)
  rw [T.atZero (le_of_lt sm)] at v'
  exact ⟨W,v'⟩

def look : Look (slots g p) raw :=
  Look.construct (finite g p) (restrictedRows g p)
    (fun a w l t e => restrictedDown g p a w l t e) rank
    (restrictedOrigin g p) (restrictedSupport g p)

#print axioms restrictedOrigin
#print axioms restrictedSupport
#print axioms look
end LTF.TOP3.Command.Heredity.Expiry
