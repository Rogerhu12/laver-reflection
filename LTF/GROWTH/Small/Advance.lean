import LTF.GROWTH.Small.Slice

/-! Rows translating part of the common spine. The last inequality
for the transported endpoint is part of every construction below. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (compose Compose)

def Advance (A : M → M) (r j n a : M) :=
  ∀ i, le j i → le (add i n) r → J C a (A i) = A (add i n)

def Glide (A : M → M) (r j n x y : M) :=
  ∃ a, lt a (P s) ∧ (∀ i, lt i j → J C a (A i) = A i) ∧
    Advance C A r j n a ∧ le (J C a x) y

variable {C} {A : M → M} {K : M}

theorem Spine.idAdvance (g : Spine C r K A) (j : M) :
    Advance C A r j (num 0) (num 0) := by
  intro i _ l
  rw [add_zero] at l ⊢
  exact C.table.atZero (le_of_lt (g.bound l))

theorem Advance.combine (p : Advance C A r j n a) (q : Advance C A r j m b)
    (e : Compose C.table b a w) : Advance C A r j (add n m) w := by
  intro i hi l
  rw [← add_assoc] at l ⊢
  have k := le_trans (le_add_right ..) l
  exact (e.action _).trans ((congrArg (J C b) (p i hi k)).trans
    (q _ (le_trans hi (le_add_right ..)) l))

theorem Glide.combine (p : Glide C A r j n x y) (q : Glide C A r j m y z) :
    Glide C A r j (add n m) x z := by
  obtain ⟨a,_,f,h,u⟩ := p
  obtain ⟨b,_,g,d,v⟩ := q
  obtain ⟨w,e⟩ := compose C.table b a
  refine ⟨w,e.small,fun i hi => (e.action _).trans
    ((congrArg (J C b) (f _ hi)).trans (g _ hi)),h.combine d e,?_⟩
  exact le_trans (.inr (e.action _)) (le_trans (C.table.act_mono u) v)

theorem Spine.rawShift (g : Spine C r K A) (h : Trail (Link C A r) n x y) :
    ∃ a, Advance C A r (num 0) n a ∧ le (J C a x) y := by
  let Q := fun d z => ∃ a, Advance C A r (num 0) d a ∧ le (J C a x) z
  have f := g.dag
  have df : Definable₂ Q := by unfold Q Advance; small_def
  refine h.fold df ⟨_,g.idAdvance _,idLe ..⟩ ?_
  intro i _ u v ih edge
  obtain ⟨a,t,b⟩ := ih
  obtain ⟨_,q,m,e⟩ := edge
  obtain ⟨w,cw⟩ := compose C.table q a
  refine ⟨w,?_,le_trans (.inr (cw.action _)) (le_trans (C.table.act_mono b) (.inr e))⟩
  intro j p l
  rw [add_succ] at l ⊢
  have r := lt_of_lt_of_le (lt_succ_self _) l
  exact (cw.action _).trans ((congrArg (J C q) (t j p (le_of_lt r))).trans (m _ r))

#print axioms Spine.rawShift
end LTF.GROWTH.Small
