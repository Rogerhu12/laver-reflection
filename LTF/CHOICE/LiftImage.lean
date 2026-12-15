import LTF.CHOICE.LiftProgram

/-! The image of a projected generic filter is a directed name.
The lower square is used only to arrange each needed projection on
a dense set. The resulting upper square is again a density statement. -/
namespace LTF.CHOICE.Lift
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}

variable {π : Projection A B} {σ : Projection B C}
  {f : X → Y} {j : Y → Z} {r : Y} {q : Z}

structure Square (π : Projection A B) (σ : Projection B C) (f : X → Y) (j : Y → Z) :
    Prop where
  commute : ∀ x, σ.down (j x) = f (π.down x)
  mono : ∀ {x y}, B.le x y → C.le (j x) (j y)

/-- A checked image condition, with both base comparisons recorded. -/
def images (σ : Projection B C) (j : Y → Z) (r : Y) : Name σ r where
  holds s p := B.le s r ∧ B.le s (σ.down p) ∧ ∃ x, B.le s x ∧ j x = p
  base := fun h => h.1
  below := fun h => h.2.1
  mono := by
    rintro s t p a ⟨b,c,x,d,e⟩
    exact ⟨B.trans a b,B.trans a c,x,B.trans a d,e⟩

theorem Square.projectDense (a : Square π σ f j) (h : Aligned π f r)
    {s x : Y} (l : B.le s r) (m : B.le s x) : B.Ensures s (σ.down (j x)) := by
  rw [a.commute]
  exact h s _ l (π.mono m)

theorem Square.directed (a : Square π σ f j) (h : Aligned π f r) :
    (images σ j r).Directed := by
  rintro s p q ⟨sr,_,x,sx,rfl⟩ ⟨_,_,y,sy,rfl⟩ t ts
  have tr := B.trans ts sr
  obtain ⟨u,l,m⟩ := a.projectDense h tr (B.refl _) t (B.refl _)
  have b := σ.strengthen m
  exact ⟨u,l,j t,⟨B.trans l tr,m,t,l,rfl⟩,
    C.trans b (a.mono (B.trans ts sx)),C.trans b (a.mono (B.trans ts sy))⟩

theorem Square.aligned (a : Square π σ f j) (h : Aligned π f r)
    (b : (images σ j r).Bound q) : Aligned σ j q := by
  intro t x tq tx u ut
  have uq := C.trans ut tq
  have ur := σ.mono uq
  rw [b.1] at ur
  have ux := B.trans (σ.mono ut) tx
  obtain ⟨s,l,m⟩ := a.projectDense h ur ux _ (B.refl _)
  have sr := B.trans l ur
  have member : (images σ j r).holds s (j x) := ⟨sr,m,x,B.trans l ux,rfl⟩
  exact ⟨_,σ.strengthen l,C.trans (σ.modify uq l) (b.2 s _ member)⟩

variable {I K V L N : Type} {T : Tail σ I K V} {J : Layout I L Z N}

theorem Square.lift (a : Square π σ f j) (h : Aligned π f r)
    (c : Program T J (images σ j r)) (support : J.Admissible (images σ j r))
    (small : J.Thin (images σ j r))
    (internal : ∀ q, T.index.internal (T.Extend (images σ j r) q)) :
    ∃ q, σ.down q = r ∧ Aligned σ j q := by
  obtain ⟨q,b⟩ := unionExists (a.directed h) c support small internal
  exact ⟨q,b.1,a.aligned h b⟩

#print axioms Square.directed
#print axioms Square.lift
end LTF.CHOICE.Lift
