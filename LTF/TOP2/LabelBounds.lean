import LTF.TOP2.LabelOperation
import LTF.A.Comprehension
import LTF.I.OrdinaryInduction

/-!
# One internally bounded table for a PA operation

For a formula with free variables y, x, q and the original environment,
the query, first input and second input have separate strict bounds.
The table is chosen before q, x and y. A lookup outside any one of the
bounds is false. Neither the bounds nor the table need be standard.

The operation being tabulated is a fixed PA formula. Identifying it
with the operation of a selected schedule remains a separate task.
-/
namespace LTF.TOP2.LabelOperation
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (pack)
variable {M : Type} [Ops M] {n : Nat}

/-- Inserting a table or an address under the three arguments
leaves the original parameters and their order unchanged. -/
private def omitSlot : Laver.Arith.Sub (n+3) (n+4) :=
  Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
    (fun i => .var (param 4 i))))

private theorem sat_omitSlot (ρ : Fin n → M) (a q x y : M) (p : Form (n+3)) :
    sat (ext y (ext x (ext q (ext a ρ)))) (p.sub omitSlot) ↔
      sat (ext y (ext x (ext q ρ))) p := by
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  refine Fin.cases ?_ (fun l => ?_) k <;> rfl

private def clip (Q X Y : Term n) (p : Form (n+3)) : Form (n+3) :=
  .and (.lt (.var 2) Q.lift.lift.lift)
    (.and (.lt (.var 1) X.lift.lift.lift)
      (.and (.lt (.var 0) Y.lift.lift.lift) p))

private theorem sat_clip (ρ : Fin n → M) (q x y : M) (Q X Y : Term n)
    (p : Form (n+3)) :
    sat (ext y (ext x (ext q ρ))) (clip Q X Y p) ↔
      lt q (val ρ Q) ∧ lt x (val ρ X) ∧ lt y (val ρ Y) ∧
        sat (ext y (ext x (ext q ρ))) p := by
  simp only [clip,sat_and,sat,val,val_lift] <;> rfl

/-- The preimage of a predicate under the three-coordinate address. -/
private def atAddress (p : Form (n+3)) : Form (n+1) :=
  .ex (.ex (.ex (.and (.eq (.var 3) (pack (.var 2) (pack (.var 1) (.var 0))))
    (p.sub omitSlot))))

private theorem sat_atAddress (ρ : Fin n → M) (i : M) (p : Form (n+3)) :
    sat (ext i ρ) (atAddress p) ↔
      ∃ q x y, i = pair q (pair x y) ∧ sat (ext y (ext x (ext q ρ))) p := by
  rw [atAddress,sat_ex]
  apply exists_congr
  intro q
  rw [sat_ex]
  apply exists_congr
  intro x
  rw [sat_ex]
  apply exists_congr
  intro y
  rw [sat_and,sat_omitSlot] <;> rfl

variable [IsPA M]

private theorem digitSmall {s i b : M} (hs : lt s (pow (num 2) b)) (h : bit s i) :
    lt i b := by
  obtain ⟨a,_,r,_,e⟩ := h
  have small : le (pow (num 2) i) s := by
    rw [e]
    exact le_trans (le_mul_of_pos_right _ (zero_lt_succ _)) (le_add_right _ _)
  exact Classical.byContradiction fun no =>
    not_lt_of_le (pow_le_pow_two (le_of_not_lt no)) (lt_of_le_of_lt small hs)

/-- One bounded code for the whole operation, including the global
elimination direction for *every* query and pair of inputs. -/
theorem internal (ρ : Fin n → M) (Q X Y : Term n) (p : Form (n+3)) :
    ∃ t : M, lt t (pow (num 2) (pair (val ρ Q) (pair (val ρ X) (val ρ Y)))) ∧
      ∀ q x y, bit t (pair q (pair x y)) ↔
        lt q (val ρ Q) ∧ lt x (val ρ X) ∧ lt y (val ρ Y) ∧
          sat (ext y (ext x (ext q ρ))) p := by
  let B := pair (val ρ Q) (pair (val ρ X) (val ρ Y))
  let r := clip Q X Y p
  obtain ⟨t,ht,get⟩ := comprehension (I.Translate.PAInd.definableAt ρ (atAddress r)) B
  refine ⟨t,ht,fun q x y => ?_⟩
  constructor
  · intro h
    obtain ⟨a,u,v,e,hp⟩ := (sat_atAddress ρ _ r).mp ((get _ (digitSmall ht h)).mp h)
    obtain ⟨rfl,f⟩ := pair_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj f
    exact (sat_clip ..).mp hp
  · intro h
    have small := pair_lt_pair h.1 (pair_lt_pair h.2.1 h.2.2.1)
    exact (get _ small).mpr ((sat_atAddress ρ _ r).mpr ⟨q,x,y,rfl,(sat_clip ..).mpr h⟩)

/-- After the existential binder, slots 3,2,1,0 are the table, query
and two inputs. The bit reader is the same formula as for finite edges. -/
def tabulate (Q X Y : Term n) (p : Form (n+3)) : Form n :=
  .ex (.and (.lt (.var 0) (.pow (.num 2) (pack Q.lift (pack X.lift Y.lift))))
    (.all (.all (.all (.iff (read (.var 3) (.var 2) (.var 1) (.var 0))
      ((clip Q X Y p).sub omitSlot))))))

theorem sat_tabulate (ρ : Fin n → M) (Q X Y : Term n) (p : Form (n+3)) :
    sat ρ (tabulate Q X Y p) := by
  obtain ⟨t,ht,look⟩ := internal ρ Q X Y p
  rw [tabulate,sat_ex]
  refine ⟨t,(sat_and ..).mpr ⟨?_,?_⟩⟩
  · change lt t (pow (num 2) (pair (val (ext t ρ) Q.lift)
      (pair (val (ext t ρ) X.lift) (val (ext t ρ) Y.lift))))
    rw [val_lift,val_lift,val_lift]
    exact ht
  · intro q x y
    rw [sat_iff,sat_read_iff,sat_omitSlot,sat_clip]
    exact look q x y

theorem tableProof (Γ : Context n) (Q X Y : Term n) (p : Form (n+3)) :
    Proof Γ (tabulate Q X Y p) := by
  apply I.consequence
  intro N _ _ ρ _
  exact sat_tabulate ρ Q X Y p

#print axioms internal
#print axioms sat_tabulate
#print axioms tableProof
end LTF.TOP2.LabelOperation
