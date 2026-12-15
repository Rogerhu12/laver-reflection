import LTF.GROWTH.Witness.Return
import LTF.TOPJOIN.Compress

/-! Pay for the value selection at one of the spare prices. The
price is independent of the input and of the requested observation. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.TOP3.Command.Heredity.Expiry (Tri expressed)
variable {M Y : Type} [Ops M] [IsPA M] {s t h H l r x i k q n b u a : M} {T : Table s t}
  {L : Series T h H l} {P : Slots T h M} {F : Slots T h Y} {C D Z : M → M} {O : Tri M}
variable {w z : Pinned L F}

theorem chooseRow (p : Env.Finite P b) (o : expressed O) (R : Ramp L x)
    (ok : P.ok (C (num 0)) a) (e : Edge T h H C D) (gap : lt u (D (num 0)))
    (v : Pinned L F) (f : Edge T h H D v.point.col) :
    ∃ j, Row T h j ∧ lt (T.action j u) s ∧ Chosen P O x (P.push j a) (image T j C) := by
  have hi := lt_trans (num_lt.mpr (by decide : 2 < 3)) R.high
  have first : Edge T (num 0) R.r C D :=
    shorten e R.leH (fun _ _ => rfl) (fun _ _ => rfl)
  rcases pickEdge p o a R v f with ⟨A,z,no⟩|⟨A,B,m,t,z,y,yes,no⟩
  · exact pickNone (first.trans z) hi ok e.src.start
      (lt_trans gap (z.before (zero_le _) (zero_le _))) no
  have g : Edge T (num 0) R.r C A := by
    rcases t with rfl|t
    · exact first
    exact first.trans t
  have lim : le (D (num 0)) (A (num 0)) := by
    rcases t with rfl|t
    · exact le_refl _
    exact le_of_lt (t.before (zero_le _) (zero_le _))
  exact pickSome (g.trans z) z hi ok e.src.start
    (le_of_lt (g.before (zero_le _) (zero_le _)))
    (lt_trans (lt_of_lt_of_le gap lim) (z.before (zero_le _) (zero_le _))) y yes no

theorem selectRow (p : Env.Finite P b) (o : expressed O) (R : Ramp L x)
    (ok : P.ok (w.point.col (num 0)) a)
    (e : Pinned.Step (add (num 4) n) w z) :
    ∃ j y v, Row T h j ∧ Pinned.Move w y ∧ Pinned.Step n y v ∧
      y.point.col = image T j w.point.col ∧ y.point.arg = F.push j w.point.arg ∧
      Chosen P O x (P.push j a) y.point.col := by
  rw [add_comm,show (num 4 : M) = add (num 1) (num 3) from num_add 1 3,← add_assoc] at e
  obtain ⟨d,t,f⟩ := e.split
  obtain ⟨u,t₀,t₁⟩ := t.split
  have early := Point.forward t.forget (zero_lt_succ n)
  have gap := (Point.forward t₁.forget zero_lt_one).sep
  have later := Point.forward f.forget (num_lt.mpr (by decide : 0 < 3))
  obtain ⟨j,row,live,yes⟩ := chooseRow p o R ok early gap z later
  obtain ⟨y,v,m,d,col,arg⟩ := t₀.move row live
  exact ⟨j,y,v,row,m,d,col,arg,by rw [col]; exact yes⟩

#print axioms selectRow
end LTF.GROWTH.Witness
