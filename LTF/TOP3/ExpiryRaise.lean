import LTF.TOP3.ExpiryRestrict

/-! Closure under increasing the current bound, proved with a
single mask containing all such extensions. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

open Relative (Read Family)
def higher (s : M) (A : Tri M) (v U x : M) :=
  ∃ u, le u v ∧ lt v s ∧ A u U x

theorem higherDef (a : expressed A) (s : M) : expressed (higher s A) := by
  unfold expressed Definable₄ higher le
  repeat' first
    | apply a.dp
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_var
    | apply dt_const

theorem highClosed (p : Env.Finite P b) (raw : Tri M) (rank : M → M) :
    closed (node p raw rank) (higher s (Tree p raw rank)) := by
  rintro v U x ⟨u,l,t,r⟩
  obtain ⟨_,lim,o,f⟩ := r.unpack
  refine ⟨t,lt_of_lt_of_le lim l,P.extend o l t,f.imp (fun z => z) ?_⟩
  rintro ⟨E,c,base,rfl,w,d,z⟩
  obtain ⟨V,bv⟩ := pos_is_succ (lt_of_lt_of_le (zero_lt_succ _) l)
  subst v
  have lo := lt_succ.mp (lt_of_lt_of_le (lt_succ_self _) l)
  have a := trimRows w lo
  have g := trimEntry d lo t
  have ok : Below T (higher s (Tree p raw rank)) (trim T V (Read s b c)) V U := by
    rintro j y ⟨m,n⟩
    obtain ⟨W,h,i⟩ := z j y n
    exact ⟨W,h,_,T.act_mono lo,m,i⟩
  obtain ⟨_,k,_,_,eq⟩ := a.code p
  rw [← eq] at a g ok
  exact ⟨V,k,le_trans base lo,rfl,a,g,ok⟩

theorem Tree.raise (g : Graded P raw rank m) (e : Tree p raw rank u U x)
    (l : le u v) (t : lt v s) : Tree p raw rank v U x := by
  have z (i j k : M) (w : higher s (Tree p raw rank) i j k) : box (add s b) i j k := by
    obtain ⟨u,l,t,e⟩ := w
    have o := e.unpack
    have bound := lt_of_lt_of_le t (le_add_right s b)
    exact ⟨bound,lt_trans (lt_of_lt_of_le o.2.1 l) bound,
      lt_of_lt_of_le (p.small o.2.2.1) (le_add_left ..)⟩
  obtain ⟨c,eq⟩ := present (higherDef (treeDef g p) s) z
  refine ⟨c,?_⟩
  rw [eq]
  exact ⟨highClosed p raw rank,u,l,t,e⟩

#print axioms Tree.raise
end LTF.TOP3.Command.Heredity.Expiry
