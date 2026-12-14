import LTF.TOP3.LookLinked

/-! Every chain observation, including the internal-length ones,
is invariant under replacing a name by its matching representative. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}

variable (K : Look (slots g p) raw)

theorem Linked.observation (a : Linked g p u x y) (b : le h s) (n : M) :
    K.test u x n ↔ K.test u y n := by
  let Q := fun n => ∀ x y, Linked g p u x y → (K.test u x n ↔ K.test u y n)
  have d : Definable Q := by
    unfold Definable Q
    apply dp_all
    apply dp_all
    apply dp_imp
    · exact (linkedDef g p).dp (dt_const u) (dt_var 1) (dt_var 0)
    apply dp_iff
    · exact app₄ (R := fun u x n (_ : M) => K.test u x n) K.graph
        (dt_const u) (dt_var 1) (dt_var 2) (dt_const u)
    exact app₄ (R := fun u x n (_ : M) => K.test u x n) K.graph
      (dt_const u) (dt_var 0) (dt_var 2) (dt_const u)
  suffices Q n from this x y a
  apply induction_on n d
  · intro i j e
    exact iff_of_true (K.zero e.left) (K.zero e.right)
  intro i ih x y e
  rw [K.step e.left,K.step e.right]
  constructor
  · rintro ⟨z,m,t⟩
    obtain ⟨w,r,f⟩ := (e.now b).1 z m
    exact ⟨w,r,(ih z w f).mp t⟩
  rintro ⟨w,r,t⟩
  obtain ⟨z,m,f⟩ := (e.now b).2 w r
  exact ⟨z,m,(ih z w f).mpr t⟩

theorem Linked.absent (a : Linked g p u x y) (b : le h s) (n : M) :
    K.absent u x n ↔ K.absent u y n := by
  constructor
  · intro k j w t q
    exact k j w t ((Linked.observation K (a.act w t) b n).mpr q)
  intro k j w t q
  exact k j w t ((Linked.observation K (a.act w t) b n).mp q)

theorem Linked.gap (a : Linked g p u x y) (c : Linked g p u i k) (b : le h s) :
    K.gap u x i ↔ K.gap u y k := by
  unfold Look.gap
  exact exists_congr fun n => and_congr Iff.rfl
    (and_congr (Linked.observation K a b n) (Linked.absent K c b n))

#print axioms Linked.observation
#print axioms Linked.gap
end LTF.TOP3.Command.Heredity.Expiry
