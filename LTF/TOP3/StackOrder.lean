import LTF.TOP3.StackLaws

/-! Splitting at a nonstandard index needs the room at the very
last guard. Joining the remaining lower steps to that room
supplies the intermediate guard. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

theorem lawsStep (f : Laws K i) : Laws K (S i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x u
    obtain ⟨y,g,_,rfl,b,_⟩ := liveStep.mp u
    rw [walkStep,ticksZero,clockZero]
    exact ⟨rfl,f.1 _ b⟩
  · intro u v w n m a b c p q
    obtain ⟨x,g,_,rfl,ox,_⟩ := liveStep.mp a
    obtain ⟨y,h,_,rfl,oy,_⟩ := liveStep.mp b
    obtain ⟨z,k,_,rfl,oz,_⟩ := liveStep.mp c
    obtain ⟨rfl,t⟩ := walkStep.mp p
    obtain ⟨rfl,r⟩ := walkStep.mp q
    rw [walkStep,clockSum,ticksSum]
    exact ⟨rfl,stepJoin f ox oy oz t r⟩
  · intro u v w a b c p q
    obtain ⟨x,g,_,rfl,ox,_⟩ := liveStep.mp a
    obtain ⟨y,h,_,rfl,oy,_⟩ := liveStep.mp b
    obtain ⟨z,k,_,rfl,oz,_⟩ := liveStep.mp c
    obtain ⟨t,l⟩ := pushStep.mp p
    obtain ⟨r,h⟩ := pushStep.mp q
    exact pushStep.mpr ⟨f.2.2.1 _ _ _ ox oy oz t r,le_trans l h⟩
  · intro u v n a b p
    obtain ⟨x,g,_,rfl,ox,_⟩ := liveStep.mp a
    obtain ⟨y,h,_,rfl,oy,_⟩ := liveStep.mp b
    obtain ⟨rfl,t⟩ := walkStep.mp p
    obtain ⟨r,l⟩ := f.2.2.2.1 _ _ _ ox oy t
    exact ⟨pushStep.mpr ⟨r,le_add_right ..⟩,le_trans (ticksLarge ..) l⟩
  intro u w n m a b p
  obtain ⟨x,g,_,rfl,ox,_⟩ := liveStep.mp a
  obtain ⟨z,k,v,rfl,oz,ov,d⟩ := liveStep.mp b
  obtain ⟨rfl,t⟩ := walkStep.mp p
  rw [clockSum] at d
  rw [ticksSum] at t
  obtain ⟨y,oy,left,right⟩ := stepSplit f ox oz t
  have len := stepJoin f oy oz ov right d
  have atY := cut (n := advance n g) f oy ov len
    (le_trans (le_add_right ..) (le_add_left ..))
  refine ⟨pair y (advance n g),livePair.mpr ⟨oy,atY⟩,walkStep.mpr ⟨rfl,left⟩,?_⟩
  exact walkStep.mpr ⟨clockSum ..,right⟩

theorem laws (K i : M) : Laws K i :=
  induction_on i (lawsDef K) (lawsZero K) (fun _ f => lawsStep f)

abbrev Point (K i : M) := { x : M // Live K i x }

def frame (K i : M) : Frame M (Point K i) where
  Step n x y := Walk i n x.val y.val
  Move x y := Push i x.val y.val
  refl x := (laws K i).1 x.val x.property
  split := by
    intro n m x z e
    obtain ⟨y,v,p,q⟩ := stepSplit (laws K i) x.property z.property e
    exact ⟨⟨y,v⟩,p,q⟩

theorem ordered (K i : M) : Order (frame K i) where
  join := by
    intro n m x y z p q
    exact stepJoin (laws K i) x.property y.property z.property p q
  comp := by
    intro x y z p q
    exact (laws K i).2.2.1 _ _ _ x.property y.property z.property p q
  walk := by
    intro n x y p
    exact ((laws K i).2.2.2.1 _ _ _ x.property y.property p).1

#print axioms laws
#print axioms ordered
end LTF.TOP3.Command.Age.Stack
