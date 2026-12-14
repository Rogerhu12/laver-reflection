import LTF.TOP3.OrbitReject

/-! A witness and its left translate by itself have the same effect
on the target prefix. The translated row fixes the target tuple. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X Y : Type} [Ops M] [IsPA M] {s t h H l n r j i : M} {T : Table s t}
  {P : Slots T h X} {L : Series T h H l} {w u v : Point L P} {C D : M → M}

theorem Witness.twin (f : Front s h H C) (a : Witness T r C D j) :
    Row T (D (num 0)) (T.star j j) ∧
    ∀ i, le i r → T.action (T.star j j) (D i) = T.action j (D i) := by
  have same := T.fix_lift (le_of_lt (f.bound (zero_le _))) a.row.fix j
  rw [a.agree _ (zero_le _)] at same
  refine ⟨⟨T.star_lt ..,same⟩,?_⟩
  intro i l
  have e := T.act_intertwine j j (C i)
  rw [a.agree i l] at e
  exact e

structure Twin (w v u : Point L P) (j r : M) : Prop where
  row : Row T h j
  first : Witness T (S r) w.col v.col j
  order : lt (S r) H
  small : lt (T.action j (v.col (S r))) s
  agree : ∀ i, le i r → u.col i = T.action j (v.col i)
  old : u.arg = v.arg

theorem Point.together (step : Step (S n) w v) (hr : lt (S r) H) :
    ∃ j y z, Move w y ∧ Step n y z ∧ Twin w v y j r := by
  have e := forward step (zero_lt_succ _)
  obtain ⟨j,a⟩ := e.atPos (S r) hr
  have row : Row T h j :=
    ⟨a.row.small,fun i l => a.row.fix i (lt_of_lt_of_le l e.src.start)⟩
  have low := lt_of_le_of_lt a.guard (e.dst.bound (succ_le_of_lt hr))
  obtain ⟨x,f,g⟩ := splitEnd step
  obtain ⟨y,z,m,p,eq,arg⟩ := compress step f g (lt_trans (lt_succ_self _) hr) row low
  have old : y.arg = v.arg := by
    rw [arg,step.2.1,P.fixed w.valid a.row]
  exact ⟨j,y,z,m,p,row,a,hr,low,eq,old⟩

namespace Twin
variable (a : Twin w v u j r)
include a

theorem pushed : lt (T.action j (v.col (num 0))) s :=
  lt_of_le_of_lt (T.act_mono (v.front.mono (zero_le _) (le_of_lt a.order))) a.small

theorem fixes {Q : Slots T h Y} {x : Y} (g : Q.ok (w.col (num 0)) x) :
    Q.push j x = x := Q.fixed g a.first.row

theorem twoImages {Q : Slots T h Y} (B : Prefix Q i) (b : le i r)
    {x : Y} (o : Q.ok (v.col (num 0)) x) (yes : B.holds x v.col) :
    B.holds x u.col ∧ B.holds (Q.push j x) u.col := by
  have k := le_trans b (le_of_lt (lt_succ_self _))
  have l := le_trans k (le_of_lt a.order)
  have f := v.front.cut l
  have m := lt_of_le_of_lt (T.act_mono (v.front.mono k (le_of_lt a.order))) a.small
  have moved (q : M) (row : Row T h q)
      (eq : ∀ n, le n i → T.action q (v.col n) = T.action j (v.col n)) :
      B.holds (Q.push q x) u.col := by
    have lim : lt (T.action q (v.col i)) s := by rw [eq _ (le_refl _)]; exact m
    exact B.congr (f.map lim) (u.front.cut l) (Q.valid o row ((f.map lim).bound (zero_le _)))
      (fun n dn => (eq n dn).trans (a.agree n (le_trans dn b)).symm)
      (B.move f o row lim yes)
  obtain ⟨other,same⟩ := a.first.twin w.front
  have row : Row T h (T.star j j) :=
    ⟨other.small,fun n g => other.fix n (lt_of_lt_of_le g v.front.start)⟩
  have hit := moved _ row (fun n g => same n (le_trans g k))
  rw [Q.fixed o other] at hit
  exact ⟨hit,moved _ a.row (fun _ _ => rfl)⟩

end Twin
#print axioms Point.together
#print axioms Twin.twoImages
end LTF.TOP3.Command