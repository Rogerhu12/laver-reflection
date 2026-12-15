import LTF.CHOICE.LiftTail

/-! The union of coordinate names. Single-valuedness is proved by
passing to one common strengthening. At a limit the proof uses the
ground order of spliced conditions, without a limit-filter inference. -/
namespace LTF.CHOICE.Lift
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}
variable {I K V L : Type} {π : Projection A B} {r : X}
  {T : Tail π I K V} {D : Name π r}

namespace Tail

def pool (T : Tail π I K V) (D : Name π r) (i : I) (t : Y) (x : K) (y : V) :=
  ∃ p, D.holds (π.down t) p ∧ T.cell i t p x y

def Single (T : Tail π I K V) (D : Name π r) (i : I) (t : Y) :=
  ∀ x y z, T.pool D i t x y → T.pool D i t x z → y = z

def Compare (T : Tail π I K V) (D : Name π r) (q : Y) (i : I) :=
  ∀ s p, D.holds s p → (T.pre i).le (π.splice q s) p

def Extend (T : Tail π I K V) (D : Name π r) (q : Y) (i : I) :=
  ∀ s p, D.holds s p → ∀ t, (T.pre i).le t (π.splice q s) →
    ∀ x y, T.cell i t p x y → T.cell i t (π.splice q s) x y

variable {i : I} {t q : Y}

theorem prefixCompare (base : π.down q = r)
    (ih : ∀ j, T.index.earlier j i → T.Extend D q j) : T.Compare D q i := by
  intro s p h
  have l : A.le s (π.down q) := by rw [base]; exact D.base h
  refine T.initial.mpr ⟨?_,fun j e => ih j e s p h⟩
  rw [π.cut l]
  exact D.below h

/-- A decided common member gives both values in the very same
partial function. No sequence of decisions is chosen. -/
theorem singleAt (base : π.down q = r) (d : D.Directed)
    (a : T.Compare D q i) (m : (T.pre i).le t q) : T.Single D i t := by
  rintro x y z ⟨p,b,h⟩ ⟨p',b',h'⟩
  obtain ⟨s,l,u,f,g,k⟩ := d _ _ _ b b' _ (A.refl _)
  let v := π.splice t s
  have cut : π.down v = s := π.cut l
  have vt : (T.pre i).le v t := T.weaken i (π.strengthen l)
  have sq : A.le s (π.down q) := by rw [base]; exact D.base f
  have low : A.le (π.down v) s := by rw [cut]; exact A.refl _
  have vq := T.preSplice sq ((T.pre i).trans vt m) low
  have vu := (T.pre i).trans vq (a s u f)
  have vs := T.preSplice (D.below f) vu low
  exact T.single ((T.whole.mp g).2 i v vs x y (T.mono vt h))
    ((T.whole.mp k).2 i v vs x z (T.mono vt h'))

/-- A uniform name for the legal union may default to empty elsewhere.
The validity test need only hold below the chosen prefix. -/
def Written (T : Tail π I K V) (D : Name π r) (q : Y) :=
  π.down q = r ∧ ∀ i t, A.le (π.down t) r →
    (∀ u, (T.pre i).le u t → T.Single D i u) →
    ∀ x y, T.pool D i t x y → T.cell i t q x y

theorem extendAt (d : D.Directed) (w : T.Written D q)
    (a : T.Compare D q i) : T.Extend D q i := by
  intro s p h t l x y e
  have sq : A.le s (π.down q) := by rw [w.1]; exact D.base h
  have tq := (T.pre i).trans l (T.weaken i (π.strengthen sq))
  have b := T.proj l
  rw [π.cut sq] at b
  apply (T.tailEq sq).mpr
  exact w.2 i t (A.trans b (D.base h))
    (fun u v => singleAt w.1 d a ((T.pre i).trans v tq))
    x y ⟨p,D.mono b h,e⟩

theorem unionBound (d : D.Directed) (w : T.Written D q)
    (internal : T.index.internal (T.Extend D q)) : D.Bound q := by
  have all := T.index.inductionOn _ internal
    (fun _ ih => extendAt d w (prefixCompare w.1 ih))
  refine ⟨w.1,?_⟩
  intro s p h
  have l : A.le s (π.down q) := by rw [w.1]; exact D.base h
  refine T.whole.mpr ⟨?_,fun i => all i s p h⟩
  rw [π.cut l]
  exact D.below h

end Tail
#print axioms Tail.singleAt
#print axioms Tail.unionBound
end LTF.CHOICE.Lift
