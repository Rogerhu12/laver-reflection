import LTF.CHOICE.Chain
import LTF.CHOICE.LiftOrder

/-! Meeting internal dense sets by arithmetic recursion. The set of dense
requirements may be indexed by the entire PA model. In particular there
is no hypothesis of external countability or an external generic. -/
namespace LTF.CHOICE
open LTF.A.Model LTF.RULES Lift

variable {M P : Type} [Ops M] [IsPA M]

/-- `D` is any uniformly definable family. It need not consist of dense
sets. For each row we will enter the set or make it inaccessible. -/
structure Schedule (A : Order P) (D : M → P → Prop) where
  read : M → P
  onto : ∀ p, ∃ i, read i = p
  orderDef : Definable₂ (fun i j => A.le (read i) (read j))
  rowDef : Definable₂ (fun i j => D i (read j))

structure Generic (A : Order P) (D : M → P → Prop) (H : P → Prop) : Prop extends
    Filter A H where
  meetBelow : ∀ i p, H p → A.DenseBelow p (D i) → ∃ q, H q ∧ D i q

namespace Schedule
variable {A : Order P} {D : M → P → Prop} (C : Schedule A D)

def Step (i x y : M) :=
  A.le (C.read y) (C.read x) ∧
    ((∃ z, A.le (C.read z) (C.read x) ∧ D i (C.read z)) → D i (C.read y))

omit [IsPA M] in
private theorem stepAux {B F : M → M → Prop} (o : Definable₂ B) (f : Definable₂ F) :
    Definable₃ (fun i x y => B y x ∧ ((∃ z, B z x ∧ F i z) → F i y)) := by
  unfold Definable₃
  definable

omit [IsPA M] in
theorem stepDef : Definable₃ C.Step := stepAux C.orderDef C.rowDef

omit [IsPA M] in
theorem serial (i x : M) : ∃ y, C.Step i x y := by
  by_cases e : ∃ z, A.le (C.read z) (C.read x) ∧ D i (C.read z)
  · obtain ⟨z,l,h⟩ := e
    exact ⟨z,l,fun _ => h⟩
  exact ⟨x,A.refl _,fun v => (e v).elim⟩

def At (a : M) := Chain.Term C.Step a

theorem atDef (a : M) : Definable₂ (C.At a) := Chain.termDef C.stepDef a

theorem existsAt (a i : M) : ∃ x, C.At a i x := Chain.total C.stepDef C.serial a i

theorem decreasing {a i j x y : M} (l : le i j) (hx : C.At a i x) (hy : C.At a j y) :
    A.le (C.read y) (C.read x) := by
  let U (k : M) := le i k → ∀ u, C.At a k u → A.le (C.read u) (C.read x)
  have du : Definable U := by
    unfold Definable U le
    apply dp_imp
    · definable
    apply dp_all
    apply dp_imp
    · apply app₂ (C.atDef a) <;> definable
    apply app₂ C.orderDef <;> definable
  have same {k u : M} (e : i = k) (h : C.At a k u) : A.le (C.read u) (C.read x) := by
    subst k
    rw [Chain.single C.stepDef h hx]
    exact A.refl _
  suffices U j from this l _ hy
  apply induction_on j du
  · exact fun e _ h => same (e.resolve_left (not_lt_zero i)) h
  intro k ih e u h
  rcases e with b|q
  · obtain ⟨v,t,r⟩ := Chain.next.mp h
    exact A.trans r.1.1 (ih (lt_succ.mp b) v t)
  exact same q h

def generated (a : M) (p : P) := ∃ i x, C.At a i x ∧ A.le (C.read x) p

theorem generatedDef (a : M) : Definable (fun u => C.generated a (C.read u)) := by
  unfold Definable generated
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₂ (C.atDef a) <;> definable
  apply app₂ C.orderDef <;> definable

theorem contains (a : M) : C.generated a (C.read a) :=
  ⟨num 0,a,Chain.start _ _,A.refl _⟩

theorem filter (a : M) : Filter A (C.generated a) := by
  refine ⟨⟨_,C.contains a⟩,?_,?_⟩
  · rintro p q l ⟨i,x,t,h⟩
    exact ⟨i,x,t,A.trans h l⟩
  rintro p q ⟨i,x,t,h⟩ ⟨j,y,u,k⟩
  by_cases l : le i j
  · exact ⟨_,⟨j,y,u,A.refl _⟩,A.trans (C.decreasing l t u) h,k⟩
  have b := le_of_not_lt (x := j) (y := i) (fun s => l (.inl s))
  exact ⟨_,⟨i,x,t,A.refl _⟩,h,A.trans (C.decreasing b u t) k⟩

theorem generic (a : M) : Generic A D (C.generated a) := by
  refine ⟨C.filter a,?_⟩
  intro i p hp dense
  obtain ⟨y,t⟩ := C.existsAt a (S i)
  obtain ⟨x,u,r⟩ := Chain.next.mp t
  obtain ⟨q,_,l,k⟩ := (C.filter a).meet hp ⟨i,x,u,A.refl _⟩
  obtain ⟨z,b,e⟩ := dense q l
  obtain ⟨v,h⟩ := C.onto z
  subst z
  exact ⟨_,⟨_,_,t,A.refl _⟩,r.1.2 ⟨v,A.trans b k,e⟩⟩

theorem through (p : P) :
    ∃ H, Generic A D H ∧ H p ∧ Definable (fun u => H (C.read u)) := by
  obtain ⟨a,rfl⟩ := C.onto p
  exact ⟨_,C.generic a,C.contains a,C.generatedDef a⟩

#print axioms through
end Schedule
end LTF.CHOICE
