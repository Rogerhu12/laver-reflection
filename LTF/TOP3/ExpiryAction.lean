import LTF.TOP3.ExpiryRaise

/-! The upper marker moves. The layer of the object is unchanged. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

open Relative (Read Family)
theorem Tree.act (g : Graded P raw rank m) (e : Tree p raw rank u U x)
    (row : Row T h j) (lim : lt (T.action j u) s) :
    Tree p raw rank (T.action j u) (T.action j U) (P.push j x) := by
  obtain ⟨_,l,o,f⟩ := e.unpack
  have small := lt_of_le_of_lt (T.act_mono (le_of_lt l)) lim
  have low := T.act_strict small l
  rcases f with old|⟨E,c,base,rfl,a,y,z⟩
  · exact treeZero g p (P.valid o row lim) low ((g.grades.stable o row lim).trans old)
  obtain ⟨V,eq⟩ := pos_is_succ (lt_of_le_of_lt (zero_le _) low)
  have level : le (T.action j E) V := by
    have b := T.act_strict (lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self E))) lim)
      (lt_succ_self E)
    rw [eq] at b
    exact lt_succ.mp b
  have hV := le_trans base (le_trans (T.act_ge (le_of_lt (lt_trans (lt_succ_self E)
    (g.context.initial o).1)) j) level)
  rw [eq] at low lim ⊢
  apply treeRow g p (lt_succ.mp low) hV (trimRows (a.shift row) level)
    (shiftEntry y a row eq lim)
  rintro k v ⟨sm,r,⟨_,_,_,t⟩,hit⟩
  obtain ⟨W,m,i⟩ := z r v hit
  rw [t.action] at m i
  exact ⟨W,m,Tree.raise g i (T.act_mono level) sm⟩

def legal (p : Env.Finite P b) (raw : Tri M) (rank : M → M) (u x : M) :=
  ∃ U, Tree p raw rank u U x

def slots (g : Graded P raw rank m) (p : Env.Finite P b) : Slots T h M where
  ok := legal p raw rank
  push := P.push
  extend := by
    rintro u v x ⟨U,e⟩ l t
    exact ⟨U,Tree.raise g e l t⟩
  valid := by
    rintro u x j ⟨U,e⟩ w t
    exact ⟨_,Tree.act g e w t⟩
  unit := by
    rintro u x ⟨U,e⟩
    exact P.unit e.unpack.2.2.1
  mul := by
    rintro u x i j k ⟨U,e⟩ a w c t
    exact P.mul e.unpack.2.2.1 a w c t
  fixed := by
    rintro u x j ⟨U,e⟩ w
    exact P.fixed e.unpack.2.2.1 w

theorem oldOk (g : Graded P raw rank m) (o : (slots g p).ok u x) : P.ok u x := by
  obtain ⟨_,e⟩ := o
  exact e.unpack.2.2.1

theorem finite (g : Graded P raw rank m) (p : Env.Finite P b) :
    Env.Finite (slots g p) b := by
  refine ⟨fun o => p.small (oldOk g o),?_,p.act⟩
  change Definable₂ (legal p raw rank)
  unfold Definable₂ legal
  apply dp_ex
  exact (treeDef g p).dp (dt_var 1) (dt_var 0) (dt_var 2)

#print axioms finite
end LTF.TOP3.Command.Heredity.Expiry
