import LTF.TOP3.ExpiryNode

/-! A family can be used at a later support by restricting to rows
that still act below the top at that support. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

open Relative (Read Family)
def trim (T : Table s t) (V : M) (J : M → M → Prop) (j x : M) :=
  lt (T.action j V) s ∧ J j x

theorem trimRows (a : Family P E J) (l : le E V) : Family P V (trim T V J) where
  defin := by
    have eq : trim T V J = fun j x =>
        (∃ v, ActionAt T j V v ∧ lt v s) ∧ J j x := by
      funext j x
      apply propext
      exact ⟨fun p => ⟨⟨_,⟨(a.small p.2).1.small,rfl⟩,p.1⟩,p.2⟩,
        fun ⟨⟨_,⟨_,rfl⟩,b⟩,v⟩ => ⟨b,v⟩⟩
    rw [eq]
    unfold Definable₂
    repeat' first
      | apply dpActionAt
      | apply app₂ a.defin
      | apply dp_and
      | apply dp_ex
      | apply dp_lt
      | apply dt_const
      | apply dt_var
  small := by
    rintro j x ⟨t,p⟩
    obtain ⟨w,_,v⟩ := a.small p
    exact ⟨w,t,P.extend v (T.act_mono l) t⟩
  congr := by
    rintro j k x r w e ⟨t,p⟩
    rw [e _ (le_refl _)] at t
    exact ⟨t,a.congr r w (fun i b => e i (le_trans b l)) p⟩
  move := fun w c b v => ⟨b,a.move w c (lt_of_le_of_lt (T.act_mono l) b) v.2⟩

theorem trimEntry (a : Delivered P raw E J x) (l : le E V) (top : lt (S V) s) :
    Delivered P raw V (trim T V J) x := by
  have up := succ_le_of_lt (lt_succ.mpr l)
  refine ⟨P.extend a.1 up top,?_⟩
  intro j v y w f m
  have t := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self V))) (lt_of_le_of_lt f m)
  exact (a.2 j v y w (le_trans (T.act_mono up) f) m).trans
    ⟨fun p => ⟨t,p⟩,And.right⟩

theorem shiftEntry (a : Delivered P raw E J x) (t : Family P E J)
    (row : Row T h j) (eq : T.action j (S E) = S V) (lim : lt (S V) s) :
    Delivered P raw V (trim T V (Relative.shifted T h J j)) (P.push j x) := by
  have sm : lt (T.action j (S E)) s := by rw [eq]; exact lim
  have o := P.valid a.1 row sm
  rw [eq] at o
  refine ⟨o,?_⟩
  intro k v y w f m
  obtain ⟨q,c⟩ := compose T k j
  have fit : le (T.action q (S E)) v := by rw [c.action,eq]; exact f
  have l := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self V))) (lt_of_le_of_lt f m)
  rw [P.mul a.1 w row c (lt_of_le_of_lt fit m),a.2 _ _ _ (c.row w row) fit m]
  unfold trim
  rw [Relative.shiftedAt t w row c]
  exact ⟨fun p => ⟨l,p⟩,And.right⟩

#print axioms shiftEntry
end LTF.TOP3.Command.Heredity.Expiry
