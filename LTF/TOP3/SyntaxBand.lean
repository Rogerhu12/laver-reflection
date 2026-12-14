import LTF.TOP3.SyntaxSegment

/-! Separate bounds for the two polarities. For a fixed offset k
the index is the least r such that c is below tower (1+k+2r).
The graph and minimization use induction in the original PA model. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {c r k : M}

def index (k r : M) := S (add k (add r r))

private def Fits (k c r : M) := ∃ v, tower (index k r) = v ∧ lt c v

private theorem fitsDef (k : M) : Definable₂ (Fits k) := by
  have f := towerDef (M := M)
  unfold Definable₂ Fits index S
  repeat' first
    | apply app₂ f
    | apply dp_ex
    | apply dp_and
    | apply dp_lt
    | apply dt_add
    | apply dt_var
    | apply dt_const

private theorem least (k c : M) : ∃ r, Fits k c r ∧ ∀ i, Fits k c i → le r i := by
  let P := Fits k c
  have f : Definable P := app₂ (fitsDef k) (dt_const c) (dt_var 0)
  let A := fun n => (∃ x, lt x n ∧ P x) → ∃ x, P x ∧ ∀ y, P y → le x y
  have d : Definable A := by
    unfold Definable A le
    exact dp_imp (dp_ex (dp_and (dp_lt (dt_var 0) (dt_var 1)) (app₁ f (dt_var 0))))
      (dp_ex (dp_and (app₁ f (dt_var 0)) (dp_all (dp_imp (app₁ f (dt_var 0))
        (dp_or (dp_lt (dt_var 1) (dt_var 0)) (dp_eq (dt_var 1) (dt_var 0)))))))
  have l : le c (add k (add c c)) := le_trans (le_add_right c c) (le_add_left ..)
  have low : lt c (tower (index k c)) :=
    lt_of_lt_of_le (lt_succ.mpr l) (towerLow _)
  suffices A (S c) from this ⟨c,lt_succ_self _,_,rfl,low⟩
  apply induction_on _ d
  · rintro ⟨u,small,_⟩
    exact (not_lt_zero _ small).elim
  intro i ih some
  by_cases old : ∃ x, lt x i ∧ P x
  · exact ih old
  obtain ⟨u,small,hu⟩ := some
  have eq : u = i := (lt_succ.mp small).resolve_left (fun a => old ⟨u,a,hu⟩)
  subst u
  exact ⟨i,hu,fun z hz => le_of_not_lt (fun h => old ⟨z,h,hz⟩)⟩

noncomputable def band (k c : M) := Classical.choose (least k c)

theorem bound (k c : M) : lt c (tower (index k (band k c))) := by
  obtain ⟨_,rfl,b⟩ := (Classical.choose_spec (least k c)).1
  exact b

theorem minimize (h : lt c (tower (index k r))) : le (band k c) r :=
  (Classical.choose_spec (least k c)).2 r ⟨_,rfl,h⟩

theorem bandDef (k : M) : Definable₂ (fun c r => band k c = r) := by
  let P := fun c r => Fits k c r ∧ ∀ i, Fits k c i → le r i
  have eq : (fun c r => band k c = r) = P := by
    funext c r
    apply propext
    constructor
    · rintro rfl
      exact Classical.choose_spec (least k c)
    rintro ⟨⟨x,rfl,low⟩,h⟩
    exact le_antisymm (minimize low) (h _ (Classical.choose_spec (least k c)).1)
  rw [eq]
  have f := fitsDef k
  unfold Definable₂ P le
  exact dp_and f (dp_all (dp_imp (app₂ f (dt_var 1) (dt_var 0))
    (dp_or (dp_lt (dt_var 2) (dt_var 0)) (dp_eq (dt_var 2) (dt_var 0)))))

noncomputable abbrev pos (c : M) := band (num 0) c
noncomputable abbrev neg (c : M) := band (num 1) c
noncomputable abbrev peak (d : M) := band (num 2) d

theorem posBound (c : M) : lt c (tower (S (add (pos c) (pos c)))) := by
  have h := bound (num 0) c
  rw [index,zero_add] at h
  exact h

private theorem indexOne (x : M) : index (num 1) x = S (S (add x x)) := by
  rw [index,numeral 0,succ_add,zero_add]

theorem negBound (c : M) : lt c (tower (S (S (add (neg c) (neg c))))) := by
  have h := bound (num 1) c
  rw [indexOne] at h
  exact h

theorem posLow (h : lt c (tower (S (add r r)))) : le (pos c) r := by
  apply minimize (k := num 0)
  rwa [index,zero_add]

theorem negLow (h : lt c (tower (S (S (add r r))))) : le (neg c) r := by
  apply minimize (k := num 1)
  rwa [index,numeral 0,succ_add,zero_add]

theorem higher (n : M) : lt (tower n) (tower (S n)) := by
  rw [rise n]
  exact lt_two_pow_self _

theorem negPos (c : M) : le (neg c) (pos c) :=
  negLow (lt_trans (posBound c) (higher _))

#print axioms bandDef
#print axioms negPos
end LTF.TOP3.Command.Syntax
