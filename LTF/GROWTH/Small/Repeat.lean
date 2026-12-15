import LTF.GROWTH.Small.Along

/-! A short chain consists of the products D, D·L, D·L², ... .
Keeping products as table rows permits induction on internal indices. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (compose)

def Right (L x y : M) := ∀ u, J C y u = J C x (J C L u)

structure Products (L D m : M) (F : M → M) : Prop where
  graph : Definable₂ (fun i u => F i = u)
  start : F (num 0) = D
  step : ∀ i, lt i m → Right C L (F i) (F (S i))

theorem products (L D m : M) : ∃ F, Products C L D m F := by
  have f : Definable₂ (Right C L) := by unfold Right; small_def
  have total (x : M) : ∃ y, Right C L x y := by
    obtain ⟨y,g⟩ := compose C.table x L
    exact ⟨y,g.action⟩
  obtain ⟨_,t⟩ := Trail.total _ f total D m
  obtain ⟨F,d,a,_,b⟩ := t.stream
  exact ⟨F,d,a,b⟩

variable {C} {A F : M → M} {K L D : M}

theorem Products.next (p : Products C L D m F)
    (t : ∀ i, le i H → J C L (A i) = target A H i) (u : lt i m) :
    Follows C A H (F i) (F (S i)) :=
  fun _ h => (p.step _ u _).trans (congrArg (J C (F i)) (t _ h))

def whereAt (H i j : M) := add j (mul i (Scale.delta H))

theorem whereZero (H j : M) : whereAt H (num 0) j = j := by
  rw [whereAt,zero_mul,add_zero]

theorem whereStep (H i j : M) :
    whereAt H (S i) j = whereAt H i (add j (Scale.delta H)) := by
  unfold whereAt
  rw [succ_mul,add_assoc,add_comm (Scale.delta H)]

theorem whereTail (H i j : M) :
    whereAt H (S i) j = add (whereAt H i j) (Scale.delta H) := by
  unfold whereAt
  rw [succ_mul,add_assoc]

theorem whereMono (H : M) (l : le i m) : le (whereAt H i j) (whereAt H m j) :=
  add_le_add_left (mul_le_mul_right l _) _

theorem whereBelow (H i : M) (j : M) : le j (whereAt H i j) := le_add_right ..

theorem Products.slide (p : Products C L D m F) (g : Spine C r K A)
    (a : Advance C A r H (Scale.delta H) L) (u : le i m)
    (v : le H j) (b : le (whereAt H i j) r) :
    J C (F i) (A j) = J C D (A (whereAt H i j)) := by
  let Q := fun i => ∀ j, le H j → le (whereAt H i j) r →
    J C (F i) (A j) = J C D (A (whereAt H i j))
  have f := p.graph
  have d := g.dag
  have df : Definable Q := by unfold Q whereAt; small_def
  refine reach df ?_ ?_ u j v b
  · intro x _ _
    rw [whereZero,p.start]
  intro h l ih x lo hi
  rw [whereStep] at hi ⊢
  have up := a x lo (le_trans (whereBelow ..) hi)
  exact (p.step h l _).trans ((congrArg (J C (F h)) up).trans
    (ih _ (le_trans lo (le_add_right ..)) hi))

#print axioms products
#print axioms Products.slide
end LTF.GROWTH.Small
