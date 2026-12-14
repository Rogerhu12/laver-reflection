import LTF.TOP3.ExpiryAt

/-! A row selects arithmetic labels at a given coordinate. The
predicate may depend on that row through the support of the name. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Digits
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Family Seen Scale Look spanSize)
open Names (Fits Ok beta)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m U E H l N X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {Q : M → M → Prop} {D : M → Prop} {C : M → M}

structure Selection (T : Table s t) (h E : M) (Q : M → M → Prop) : Prop where
  defin : Definable₂ Q
  congr : ∀ {j k i}, Row T h j → Row T h k →
    (∀ a, le a E → T.action j a = T.action k a) → Q j i → Q k i
  move : ∀ {j k q i}, Row T h j → Row T h q → Compose T q j k →
    lt (T.action k E) s → Q j i → Q k i

theorem fixed (T : Table s t) (h E : M) (d : Definable D) :
    Selection T h E (fun _ => D) where
  defin := app₁ d (dt_var 1)
  congr _ _ _ a := a
  move _ _ _ _ a := a

def offered (T : Table s t) (h U E : M) (Q : M → M → Prop) (j x : M) :=
  Row T h j ∧ lt (T.action j E) s ∧ ∃ i, x = beta i ∧ Fits (T.action j U) i ∧ Q j i

theorem offeredDef (f : Selection T h E Q) (U : M) :
    Definable₂ (offered T h U E Q) := by
  have e : offered T h U E Q = fun j x => Row T h j ∧ ∃ a v i,
      ActionAt T j U a ∧ ActionAt T j E v ∧ lt v s ∧ x = beta i ∧ Fits a i ∧ Q j i := by
    funext j x
    apply propext
    constructor
    · rintro ⟨r,m,i,l,u,t⟩
      exact ⟨r,_,_,i,⟨r.small,rfl⟩,⟨r.small,rfl⟩,m,l,u,t⟩
    rintro ⟨r,a,v,i,⟨_,rfl⟩,⟨_,rfl⟩,m,l,u,t⟩
    exact ⟨r,m,i,l,u,t⟩
  rw [e]
  unfold Definable₂
  apply dp_and (dpRow (T := T) (h := h) (dt_var 0))
  apply dp_ex
  apply dp_ex
  apply dp_ex
  exact dp_and (dpActionAt (T := T) (dt_var 3) (dt_const U) (dt_var 2))
    (dp_and (dpActionAt (T := T) (dt_var 3) (dt_const E) (dt_var 1))
      (dp_and (dp_lt (dt_var 1) (dt_const s)) (dp_and
        (dp_eq (dt_var 4) (dt_pair (dt_const (mul (num 2) (num 0))) (dt_var 0)))
        (dp_and (app₂ Names.fitsDef (dt_var 2) (dt_var 0))
          (app₂ f.defin (dt_var 3) (dt_var 0))))))

theorem old (pos : lt (num 0) U) (l : le U E) (e : lt E s)
    (z : offered T h U E Q j x) : Ok s (T.action j E) x := by
  obtain ⟨_,a,i,rfl,b,_⟩ := z
  exact ⟨a,Names.ordFits _ (lt_of_lt_of_le (lt_of_lt_of_le pos l)
    (T.act_ge (le_of_lt e) j)) (b.mono (T.act_mono l))⟩

theorem family (g : Graded P raw rank s) (base : lt (num 0) h) (low : le h U)
    (l : le U E) (e : lt E s) (f : Selection T h E Q) :
    Family P E (offered T h U E Q) where
  defin := offeredDef f _
  small a := ⟨a.1,a.2.1,(g.base.first.mpr (old (lt_of_lt_of_le base low) l e a)).1⟩
  congr := by
    rintro j k x r w eq ⟨_,sm,i,rfl,a,t⟩
    rw [eq E (le_refl _)] at sm
    rw [eq U l] at a
    exact ⟨w,sm,i,rfl,a,f.congr r w eq t⟩
  move := by
    intro j q k x r c m a
    have ok := old (lt_of_lt_of_le base low) l e a
    obtain ⟨j₀,_,i,rfl,u,t⟩ := a
    have sm := m
    rw [c.action] at sm
    have o := lt_of_le_of_lt (le_trans low l) e
    have ul : le (T.action j U) s :=
      le_trans (T.act_mono l) (le_of_lt ok.1)
    refine ⟨c.row r j₀,m,i,(g.base.step ok r sm).trans (Names.betaPush base o r i),
      ?_,f.move j₀ r c m t⟩
    rw [c.action]
    exact u.mono (T.act_ge ul q)

#print axioms family
end LTF.TOP3.Command.Heredity.Expiry.Digits
