import LTF.TOP3.FullApply

/-! Filter only the old row. All parameters and all quantifiers in
the test range over the whole restricted universe. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


abbrev SelectedAt (w : Assign c g p d) (v : M) (hi : lt d H) (low : lt a d)
    (a₀ y : M) :=
  Represents g p (w.col H)
    (chooseRow (finite g p) raw (matrixAt c g p v hi low) w.col H a₀ (num 0) w.arg) y

theorem fullChoose (tbl : Certified c g p v d) (high : lt d H)
    (mark : le (num 2) d) (low : lt a d)
    (small : lt (S (w.col H)) s) (o : (slots g p).ok (w.col (num 0)) a₀) :
    ∃ y, SelectedAt w v high low a₀ y := by
  have dv : Definable (Pos v a) := dpPos (dt_const v) (dt_const a) (dt_var 0)
  have t := Relative.fromColumn (c := c) (Env.liftFinite (finite g p) d)
    (tbl.rep high low) dv (le_of_lt (affordable high low)) w
  have k := Relative.updateFamily (restrictedLocal g p) w.front w.valid t (num 0)
  have l := restrict (finite g p) (restrictedRows g p) (restrictedLocal g p) w.front o k
  refine collectLow g l (twoSteps w.front (le_trans mark (le_of_lt high)))
    (le_trans w.front.start (w.front.mono (zero_le _) (le_refl _))) small ?_
  rintro j x ⟨⟨row,lim,m⟩,_⟩
  exact (restrictedRows g p).member ((slots g p).valid o row lim) m

variable {f : M}

theorem chosenMatrix (tbl : Certified c g p v d) (high : lt d H)
    (ok : WF a) (low : lt a d) (small : lt (output a) d)
    (track : Following w y (output a) (num 0) u j)
    (tx : Env.At d b u.arg (num 0) x)
    (eq : Full p raw (u.col (num 0)) x z)
    (fv : Env.Good (slots g p) d b (u.col (num 0)) f)
    (off : Env.Off d b (num 0) ((Env.slots (finite g p) d).push j w.arg) f)
    (fz : Env.At d b f (num 0) z) :
    (verdict c g p v high a).pos u ↔ (matrixAt c g p v high low).holds f u.col := by
  let r : Assign c g p d := ⟨u.col,u.time,f,u.bound,u.src,u.front,fv⟩
  have rel : ∀ i t m, i ≠ output a → Env.At d b u.arg i t → Env.At d b f i m →
      Full p raw (u.col (num 0)) t m := by
    intro i t m ne q s₁
    by_cases h : i = num 0
    · subst i
      rw [Env.Good.unique u.valid q tx,fv.unique s₁ fz]
      exact eq
    obtain ⟨p₀,k⟩ := Env.Good.get w.valid q.1
    have now := track.kept i ne h _ k
    have moved := Env.moved (finite g p) w.valid track.row
      (track.edge.src.bound (zero_le _)) k
    rw [Env.Good.unique u.valid q now,fv.unique s₁ ((off i h _).mp moved)]
    exact fullSelf g p (oldOk g (Env.Good.ok u.valid now))
  have span : le (Run.width a) (output a) :=
    le_trans (le_add_right (Run.width a) (num 2)) (le_add_right (input a) (num 1))
  refine Iff.trans ?_ (matrixAt_iff (v := v) high low r).symm
  constructor
  · exact fullSync (w := u) (u := r) tbl high low ok span small rfl rfl rel
  exact fullSync (w := r) (u := u) tbl high low ok span small rfl rfl
    (fun i t m h q s₁ => Full.rev g (rel i m t h s₁ q))

#print axioms fullChoose
#print axioms chosenMatrix
end LTF.TOP3.Command.Heredity.Expiry