import LTF.H6.Extensional
import LTF.A.TermUnique

/-! T3-R. Combining internally many finite sets of labelled nodes
into one shared certificate. The labels and the number of nodes
are allowed to be nonstandard. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}


def Covers (c d : M) := ∀ x y, mark c x y → mark d x y

theorem covers_refl (c : M) : Covers c c := fun _ _ h => h

theorem Covers.trans (h : Covers a b) (k : Covers b c) : Covers a c :=
  fun x y t => k x y (h x y t)

variable [IsPA M]

theorem join (c d : M) :
    ∃ w, ∀ x y, mark w x y ↔ mark c x y ∨ mark d x y := by
  let P := fun z => bit c z ∨ bit d z
  have dp : Definable P := by
    unfold P bit pair S
    definable
  obtain ⟨w,h,_⟩ := code_of dp (add c d) (fun z g =>
    g.elim (fun t => lt_of_lt_of_le (bit_lt t) (le_add_right _ _))
      (fun t => lt_of_lt_of_le (bit_lt t) (le_add_left _ _)))
  exact ⟨w,fun _ _ => h _⟩

theorem insertMark (c a b : M) :
    ∃ w, ∀ x y, mark w x y ↔ mark c x y ∨ x = a ∧ y = b := by
  let P := fun z => bit c z ∨ z = pair a b
  have dp : Definable P := by
    unfold P bit pair S
    definable
  obtain ⟨w,h,_⟩ := code_of dp (add c (S (pair a b))) (by
    rintro z (v|rfl)
    · exact lt_of_lt_of_le (bit_lt v) (le_add_right _ _)
    · exact lt_of_lt_of_le (lt_succ_self _) (le_add_left _ _))
  exact ⟨w,fun x y => (h (pair x y)).trans
    (or_congr Iff.rfl ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩)⟩

structure Family (F : M → Prop) : Prop where
  defin : Definable F
  start : F (num 0)
  merge : ∀ {c d}, F c → F d → ∃ w, F w ∧ Covers c w ∧ Covers d w

theorem gather {F : M → Prop} (f : Family F) {P : M → M → Prop}
    (dp : Definable₂ P) (mono : ∀ {c d x}, Covers c d → P c x → P d x)
    (b : M) (h : ∀ x, lt x b → ∃ c, F c ∧ P c x) :
    ∃ d, F d ∧ ∀ x, lt x b → P d x := by
  let Q := fun n => le n b → ∃ d, F d ∧ ∀ x, lt x n → P d x
  have df := f.defin
  have dq : Definable Q := by
    unfold Q le
    definable
  have t : Q b := by
    apply induction_on b dq
    · exact fun _ => ⟨_,f.start,fun x l => (not_lt_zero x l).elim⟩
    intro n ih e
    have l := lt_of_lt_of_le (lt_succ_self n) e
    obtain ⟨c,hc,u⟩ := ih (le_of_lt l)
    obtain ⟨d,hd,v⟩ := h n l
    obtain ⟨w,hw,a,r⟩ := f.merge hc hd
    refine ⟨w,hw,fun x g => ?_⟩
    rcases lt_succ.mp g with q|rfl
    · exact mono a (u x q)
    · exact mono r v
  exact t (le_refl _)

theorem no_mark (x y : M) : ¬ mark (num 0) x y :=
  fun h => not_lt_zero _ (bit_lt h)

omit [IsPA M] in
theorem dpNormal : Definable (normal (M := M)) := by
  have d : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  unfold Definable normal predOf before ord pair S
  definable

#print axioms gather
end LTF.TOP3.Command.Names
