import LTF.TOP3.Command
import LTF.E.CheckedAction

/-! Composition of rows on the one table extracted from the trial.
In particular, no external sequence of larger tables is used. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M}
variable {p q j k u v : M} {T : Table s t}

structure Row (T : Table s t) (h j : M) : Prop where
  small : lt j (pow (num 2) s)
  fix : ∀ i, lt i h → T.action j i = i

structure Compose (T : Table s t) (p q j : M) : Prop where
  small : lt j (pow (num 2) s)
  law : ∀ x, T.star j x = T.star p (T.star q x)

theorem Compose.action (f : Compose T p q j) (i : M) :
    T.action j i = T.action p (T.action q i) := by
  change E.Coded.PAQuery.val2 s (T.star j (pow (num 2) i)) = _
  rw [f.law,T.action_spec] <;> rfl

theorem Compose.row (f : Compose T p q j) (a : Row T h p) (b : Row T h q) :
    Row T h j :=
  ⟨f.small,fun i hi => by rw [f.action,b.fix _ hi,a.fix _ hi]⟩

theorem Row.zero (T : Table s t) (hs : le h s) : Row T h (num 0) :=
  ⟨two_pow_pos _,fun _ hi => T.atZero (le_of_lt (lt_of_lt_of_le hi hs))⟩

theorem Row.lift (a : Row T h q) (hs : le h s) (p : M) : Row T h (T.star p q) :=
  ⟨T.star_lt ..,fun i hi => T.fix_lift hs a.fix p i (lt_of_lt_of_le hi (T.act_ge hs p))⟩

private theorem cycleEntry (T : Table s t) (hx : lt u (pow (num 2) s)) :
    ∃ j, lt j (pow (num 2) s) ∧ ∀ x, T.star x (S j) = T.star x u := by
  rcases zero_or_succ u with z|⟨j,rfl⟩
  · obtain ⟨j,hj⟩ := pos_is_succ (two_pow_pos s)
    exact ⟨j,by rw [hj]; exact lt_succ_self _,fun x => by rw [← hj,z,T.zero,T.period]⟩
  · exact ⟨j,lt_trans (lt_succ_self _) hx,fun _ => rfl⟩

private theorem equalRows (T : Table s t) (p q j : M) :
    Definable (fun x => T.star j x = T.star p (T.star q x)) := by
  let R := fun x z => T.star j x = z
  let U := fun x z => T.projectedRow p q x = z
  have dr : Definable₂ R := T.defrow j
  have du : Definable₂ U := T.projected_def p q
  have d : Definable (fun x => ∃ z, R x z ∧ U x z) := by
    unfold Definable
    apply dp_ex
    exact dp_and
      (app₂ (R := R) (f := fun σ : Fin 2 → M => σ 1) (g := fun σ => σ 0) dr
        (dt_var 1) (dt_var 0))
      (app₂ (R := U) (f := fun σ : Fin 2 → M => σ 1) (g := fun σ => σ 0) du
        (dt_var 1) (dt_var 0))
  have e : (fun x => ∃ z, R x z ∧ U x z) =
      (fun x => T.star j x = T.star p (T.star q x)) := by
    funext x
    apply propext
    exact ⟨fun ⟨_,a,b⟩ => a.trans b.symm,fun a => ⟨_,a,rfl⟩⟩
  rwa [← e]

theorem compose (T : Table s t) (p q : M) : ∃ j, Compose T p q j := by
  obtain ⟨j,small,link⟩ := cycleEntry T (T.star_lt p (S q))
  refine ⟨j,small,fun x => induction_on x (equalRows T p q j) ?_ ?_⟩
  · rw [T.zero,T.zero,T.zero]
  · intro i ih
    rw [T.step j i,T.step q i,T.ld,link,ih]

#print axioms compose
end LTF.TOP3.Command
