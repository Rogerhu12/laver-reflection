import LTF.TOP3.RelativeLocation
import LTF.TOP3.OrbitCopy

/-! Each line of the comparison table is a bounded predicate.
Writing a later line preserves the complete predicate of each
earlier line, including its values outside the address space. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Assembly
variable {U V : M → Prop} {A B : Relation P r} {X : M}

def cell (b v k z : M) := lt z b ∧ mark v k z

theorem insert (b v n : M) (d : Definable U) :
    ∃ w, (∀ i, lt i n → cell b w i = cell b v i) ∧
      ∀ z, lt z b → (cell b w n z ↔ U z) := by
  let Q (i z : M) := (i = n ∧ U z) ∨ (lt i n ∧ mark v i z)
  have dq : Definable₂ Q := by
    unfold Definable₂ Q
    repeat' first
      | apply app₁ d
      | apply dp_mark
      | apply dp_or
      | apply dp_and
      | apply dp_lt
      | apply dp_eq
      | apply dt_const
      | apply dt_var
  obtain ⟨w,_,f⟩ := square dq (add (S n) b)
  have law (i z : M) (hi : le i n) (hz : lt z b) : cell b w i z ↔ Q i z :=
    (show cell b w i z ↔ mark w i z from ⟨And.right,fun m => ⟨hz,m⟩⟩).trans (f i z (lt_of_lt_of_le (lt_succ.mpr hi) (le_add_right ..))
      (lt_of_lt_of_le hz (le_add_left ..)))
  refine ⟨w,?_,?_⟩
  · intro i hi
    funext z
    apply propext
    by_cases hz : lt z b
    · rw [law i z (le_of_lt hi) hz]
      have h : i ≠ n := by
        rintro rfl
        exact lt_irrefl _ hi
      exact ⟨fun t => ⟨hz,t.elim (fun f => (h f.1).elim) And.right⟩,
        fun t => .inr ⟨hi,t.2⟩⟩
    exact iff_of_false (fun t => hz t.1) (fun t => hz t.1)
  intro z hz
  rw [law n z (le_refl _) hz]
  exact ⟨fun t => t.elim And.right (fun f => (lt_irrefl _ f.1).elim),
    fun t => .inl ⟨rfl,t⟩⟩

def GateAt (g : M → M) (k z : M) :=
  ∃ i j x y, z = addr i j (pair x y) ∧ Gate g k x y

def guardAt (a : Grades P raw g m) (k r : M) : Relation P r where
  holds d _ := Gate g k d.1 d.2
  move := by
    rintro C ⟨x,y⟩ j f o w q ⟨b,d,t⟩
    have z := (f.map q).bound (zero_le _)
    change Gate g k (P.push j x) (P.push j y)
    unfold Gate
    rw [a.stable (x := x) o.1 w z,a.stable (x := y) o.2 w z]
    exact ⟨b,d,fun i k => congrArg (P.push j) (t i k)⟩
  raise _ _ _ _ _ t := t

theorem readsGuard (a : Grades P raw g m) (L : Series T h H l) (k r : M) :
    Reads L (guardAt a k r) (GateAt g k) := by
  intro i j x y _ _
  constructor
  · rintro ⟨_,_,_,_,e,t⟩
    obtain ⟨rfl,rfl,f⟩ := addr_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj f
    exact t
  exact fun t => ⟨_,_,_,_,rfl,t⟩

def line (L : Series T h H l) (P : Slots T h M) (raw : M → M → M → Prop)
    (g : M → M) (b v i z : M) :=
  GateAt g i z ∧ ∀ k, i = S k → StepBits L P raw k (cell b v k) z

def Lines (L : Series T h H l) (P : Slots T h M) (raw : M → M → M → Prop)
    (g : M → M) (b v n : M) :=
  ∀ i, lt i n → Closed L (box P) (add i i) (cell b v i) ∧
    ∀ z, Admits L (box P) (add i i) z → (cell b v i z ↔ line L P raw g b v i z)

theorem firstLine : line L P raw g b v (num 0) = GateAt g (num 0) := by
  funext z
  exact propext ⟨And.left,fun t => ⟨t,fun i eq => (succ_ne_zero _ eq.symm).elim⟩⟩

theorem nextLine : line L P raw g b v (S k) =
    fun z => GateAt g (S k) z ∧ StepBits L P raw k (cell b v k) z := by
  funext z
  apply propext
  refine and_congr_right (fun _ => ⟨fun t => t _ rfl,?_⟩)
  intro t i eq
  obtain rfl := succ_inj eq
  exact t

theorem line_eq {w : M} (copy : ∀ i, lt i n → cell b w i = cell b v i)
    (l : le i n) : line L P raw g b w i = line L P raw g b v i := by
  rcases zero_or_succ i with rfl|⟨k,rfl⟩
  · rw [firstLine,firstLine]
  rw [nextLine,nextLine,copy k (lt_of_lt_of_le (lt_succ_self _) l)]

#print axioms insert
#print axioms readsGuard
end Assembly
end LTF.TOP3.Command.Relative
