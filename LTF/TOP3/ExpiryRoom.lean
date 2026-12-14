import LTF.TOP3.OrbitCoordinate
import LTF.TOP3.RunTail

/-! An unsaturated row cannot shorten the interval from the support
to the expiry. Reserving two points below the image of the support
and just one below the image of the expiry strictly decreases the
remaining allowance. All distances are internal PA elements. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Run (sub subAdd)
variable {M : Type} [Ops M] [IsPA M] {s t E U V W : M} {T : Table s t}

noncomputable def allowance (s E U : M) := sub s (sub E U)

private theorem dpDistance {n : Nat} {a b c : (Fin n → M) → M}
    (da : DT a) (db : DT b) (dc : DT c) :
    DP (fun z => sub (a z) (b z) = c z) :=
  app₂ (R := fun i y : M => Run.eval (.sub B.Raw.A.id.hd B.Raw.A.id.tl) i = y)
    (Run.evalDef _) (dt_pair da db) dc

theorem allowanceDef : Definable₄ (fun s E U y : M => allowance s E U = y) := by
  have g : (fun s E U y : M => allowance s E U = y) =
      (fun s E U y : M => ∃ i, sub E U = i ∧ sub s i = y) := by
    funext s E U y
    apply propext
    exact ⟨fun a => ⟨_,rfl,a⟩,by rintro ⟨_,rfl,a⟩; exact a⟩
  rw [g]
  unfold Definable₄
  apply dp_ex
  apply dp_and <;> apply dpDistance <;> apply dt_var

private theorem distance (l : le U E) : add U (sub E U) = E := by
  obtain ⟨k,q⟩ : ∃ k, E = add U k := by
    rcases l with h | h
    · obtain ⟨j,g⟩ := lt_iff_add.mp h
      exact ⟨_,g⟩
    exact ⟨num 0,h.symm.trans (add_zero U).symm⟩
  rw [q,subAdd]

private theorem distanceLe (l : le U E) : le (sub E U) E := by
  have m := le_add_left U (sub E U)
  rw [distance l] at m
  exact m

theorem allowanceSum (e : lt E s) (l : le U E) :
    add (sub E U) (allowance s E U) = s :=
  distance (le_trans (distanceLe l) (le_of_lt e))

theorem allowanceTop (e : lt E s) (l : le U E) : le (allowance s E U) s :=
  distanceLe (le_trans (distanceLe l) (le_of_lt e))

theorem allowancePos (e : lt E s) (l : le U E) : lt (num 0) (allowance s E U) := by
  rcases zero_le (allowance s E U) with a | a
  · exact a
  have eq := allowanceSum e l
  rw [← a,add_zero] at eq
  have bad := lt_of_le_of_lt (distanceLe l) e
  rw [eq] at bad
  exact (lt_irrefl _ bad).elim

private theorem actionLength (j : M) (r : lt j (pow (num 2) s)) (U n : M)
    (c : lt (T.action j (add U n)) s) :
    le (add (T.action j U) n) (T.action j (add U n)) := by
  let P := fun i => ∀ y, ActionAt T j (add U i) y → lt y s →
    le (add (T.action j U) i) y
  have d : Definable P := by
    unfold Definable P le
    repeat' first
      | apply dpActionAt
      | apply dp_all
      | apply dp_imp
      | apply dp_or
      | apply dp_eq
      | apply dp_lt
      | apply dt_add
      | apply dt_var
      | apply dt_const
  suffices P n from this _ ⟨r,rfl⟩ c
  apply induction_on n d
  · rintro y ⟨_,rfl⟩ _
    rw [add_zero,add_zero]
    exact le_refl _
  rintro i ih y ⟨_,rfl⟩ low
  have b : lt (add U i) (add U (S i)) := by rw [add_succ]; exact lt_succ_self _
  have h := lt_of_le_of_lt (T.act_mono (le_of_lt b)) low
  have a := ih _ ⟨r,rfl⟩ h
  rw [add_succ (T.action j U)]
  exact succ_le_of_lt (lt_of_le_of_lt a (T.act_strict h b))

theorem actionGap (j : M) (l : le U E) (c : lt (T.action j E) s) :
    le (add (T.action j U) (sub E U)) (T.action j E) := by
  obtain ⟨i,r,a⟩ := T.norm j
  have e (x : M) : T.action j x = T.action i x := by
    unfold Table.action
    rw [a]
  rw [e] at c
  rw [e U,e E]
  have z := actionLength (T := T) i r U (sub E U) (by rw [distance l]; exact c)
  rw [distance l] at z
  exact z

theorem allowanceChild (j : M) (e : lt E s) (l : le U E)
    (c : lt (T.action j E) s) (p : S V = T.action j E)
    (q : le (S (S W)) (T.action j U)) :
    le W V ∧ lt (allowance s V W) (allowance s E U) := by
  have d := le_trans (add_le_add_right q _) (actionGap j l c)
  rw [← p,succ_add,succ_add] at d
  have g := lt_succ.mp (lt_of_lt_of_le (lt_succ_self _) d)
  have h := le_of_lt (lt_of_lt_of_le (lt_succ_self _) g)
  have w := le_trans (le_add_right W (sub E U)) h
  have small : lt V s := lt_trans (lt_succ_self V) (by rw [p]; exact c)
  have larger : lt (sub E U) (sub V W) := by
    apply Classical.byContradiction
    intro no
    have b := add_le_add_left (le_of_not_lt no) W
    rw [distance w] at b
    exact not_lt_of_le (le_trans g b) (lt_succ_self _)
  refine ⟨w,?_⟩
  apply Classical.byContradiction
  intro no
  have f := lt_of_lt_of_le (add_lt_add_right larger (allowance s E U))
    (add_le_add_left (le_of_not_lt no) (sub V W))
  rw [allowanceSum e l,allowanceSum small w] at f
  exact lt_irrefl s f

#print axioms allowanceDef
#print axioms allowanceChild
end LTF.TOP3.Command.Heredity
