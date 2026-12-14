import LTF.TOP3.RelativeIndex
import LTF.TOP3.OrbitAddress

/-! An ordered pair of arguments occupies one slot. Codes outside
the pairing range are never active and map to zero. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Assembly
variable {U V : M → Prop} {A B : Relation P r} {X : M}

def Graph (P : Slots T h M) (j t w : M) :=
  (∃ x y a b, t = pair x y ∧ P.push j x = a ∧ P.push j y = b ∧ w = pair a b) ∨
    (¬ ∃ x y, t = pair x y) ∧ w = num 0

theorem onPair : Graph P j (pair x y) z ↔ z = pair (P.push j x) (P.push j y) := by
  constructor
  · rintro (⟨a,b,_,_,e,rfl,rfl,rfl⟩|⟨q,_⟩)
    · obtain ⟨rfl,rfl⟩ := pair_inj e
      rfl
    · exact (q ⟨_,_,rfl⟩).elim
  exact fun t => .inl ⟨_,_,_,_,rfl,rfl,rfl,t⟩

theorem total (P : Slots T h M) (j z : M) : ∃! w, Graph P j z w := by
  by_cases v : ∃ x y, z = pair x y
  · obtain ⟨x,y,rfl⟩ := v
    exact ⟨_,onPair.mpr rfl,fun _ t => onPair.mp t⟩
  refine ⟨num 0,.inr ⟨v,rfl⟩,?_⟩
  rintro _ (⟨a,b,_,_,e,_⟩|⟨_,rfl⟩)
  · exact (v ⟨_,_,e⟩).elim
  rfl

noncomputable def pushed (P : Slots T h M) (j z : M) : M :=
  Classical.choose (total P j z).exists

theorem pushed_iff : pushed P j z = y ↔ Graph P j z y := by
  have k : Graph P j z (pushed P j z) := Classical.choose_spec (total P j z).exists
  exact ⟨fun h => h ▸ k,fun w => (total P j z).unique k w⟩

theorem pushPair (P : Slots T h M) (j x y : M) :
    pushed P j (pair x y) = pair (P.push j x) (P.push j y) :=
  pushed_iff.mpr (onPair.mpr rfl)

noncomputable def box (P : Slots T h M) : Slots T h M where
  ok u z := ∃ x y, z = pair x y ∧ P.ok u x ∧ P.ok u y
  push := pushed P
  extend := by
    rintro _ _ _ ⟨x,y,rfl,a,b⟩ k q
    exact ⟨_,_,rfl,P.extend a k q,P.extend b k q⟩
  valid := by
    rintro _ _ _ ⟨x,y,rfl,a,b⟩ k q
    exact ⟨_,_,pushPair ..,P.valid a k q,P.valid b k q⟩
  unit := by
    rintro _ _ ⟨x,y,rfl,a,b⟩
    rw [pushPair,P.unit a,P.unit b]
  mul := by
    rintro _ _ _ _ _ ⟨x,y,rfl,a,b⟩ w z t l
    rw [pushPair,pushPair,pushPair,P.mul a w z t l,P.mul b w z t l]
  fixed := by
    rintro _ _ _ ⟨x,y,rfl,a,b⟩ q
    rw [pushPair,P.fixed a q,P.fixed b q]

theorem finite (p : Env.Finite P b) : Env.Finite (box P) (pair b b) := by
  constructor
  · rintro _ _ ⟨x,y,rfl,a,b⟩
    exact pair_lt_pair (p.small a) (p.small b)
  · change Definable₂ (fun u z => ∃ x y, z = pair x y ∧ P.ok u x ∧ P.ok u y)
    unfold Definable₂
    repeat' first
      | apply app₂ p.dom
      | apply dp_ex
      | apply dp_and
      | apply dp_eq
      | apply dt_pair
      | apply dt_var
  · change Definable₄ (fun j x y (_ : M) => pushed P j x = y)
    have e : (fun j x y (_ : M) => pushed P j x = y) =
        (fun j x y (_ : M) => Graph P j x y) := by
      funext j x y a
      exact propext pushed_iff
    rw [e]
    unfold Definable₄ Graph
    repeat' first
      | apply p.dpPush
      | apply dp_ex
      | apply dp_and
      | apply dp_or
      | apply dp_not
      | apply dp_eq
      | apply dt_pair
      | apply dt_var
      | apply dt_const

#print axioms finite
end Assembly
end LTF.TOP3.Command.Relative
