import LTF.CHOICE.TapeRankRec

namespace LTF.CHOICE.Base
open G Poset
variable {X : Type} {r : X → X → Prop} (B : Base r)
variable {a b c i j x y z u v t V W f g : X}

theorem stepClosed (h : Closed r a) : Closed r (B.succ a) := by
  intro x m y n
  apply (B.next _ _).mpr
  rcases (B.next _ _).mp m with i|rfl
  · exact .inl (h _ i _ n)
  exact .inl n

theorem stageAt (h : Ordinal r a) : RankStage r a (B.stage a) := by
  obtain ⟨t,k⟩ := B.collect (fun x y => B.stage x = y) B.stageDef (B.succ a)
  have all : ∀ i, r i (B.succ a) → ∃ y, r y t ∧ B.stage i = y :=
    fun i m => k i m ⟨_,rfl⟩
  obtain ⟨f,map,read⟩ := B.toSets.collect (P := fun x y => B.stage x = y) B.stageDef all
    (fun _ _ _ _ _ _ e q => e.symm.trans q)
  have put (i : X) (m : r i (B.succ a)) : Reads r f i (B.stage i) := by
    obtain ⟨y,w,e⟩ := all i m
    exact (read i _).mpr ⟨m,e.symm ▸ w,rfl⟩
  refine ⟨B.succ a,f,B.next _,map.1,map.2.1,put a (B.step a),?_⟩
  intro i v m z
  obtain ⟨low,_,eq⟩ := (read _ _).mp m
  rw [← eq,B.stageFormula]
  constructor
  · rintro ⟨j,k,s⟩
    exact ⟨j,_,k,put j (B.stepClosed h.1 i low j k),s⟩
  rintro ⟨j,w,k,e,s⟩
  exact ⟨j,k,((read j w).mp e).2.2.symm ▸ s⟩

theorem stageEq (h : Ordinal r a) (s : RankStage r a V) : V = B.stage a := by
  obtain ⟨d,f,n,pairs,total,top,rule⟩ := s
  have step : d = B.succ a := B.ext _ _ (fun z => (n z).trans (B.next a z).symm)
  subst d
  have k : Recursion.History r (Gather r (Sub r)) f := by
    intro i y g
    have low : r i (B.succ a) := by
      obtain ⟨p,m,o⟩ := g
      obtain ⟨j,w,u,v⟩ := pairs p m
      exact (op_unique o v).1.symm ▸ u
    refine ⟨?_,rule i y g⟩
    intro j m
    obtain ⟨w,e,_⟩ := total j (B.stepClosed h.1 i low j m)
    exact ⟨w,e⟩
  exact Recursion.unique B B.stageRule ⟨f,k,top⟩ (B.computed B.stageRule a)

include B in
theorem stageUnique (h : Ordinal r a) :
    ∃ V, RankStage r a V ∧ ∀ W, RankStage r a W → W = V :=
  ⟨B.stage a,B.stageAt h,fun _ s => B.stageEq h s⟩

theorem stageMono (h : Ordinal r b) (m : r a b) : Sub r (B.stage a) (B.stage b) := by
  intro x k
  obtain ⟨i,l,d⟩ := (B.stageFormula a x).mp k
  exact (B.stageFormula b x).mpr ⟨i,h.1 _ m _ l,d⟩

theorem stageClosed (h : Ordinal r a) : Closed r (B.stage a) := by
  intro x m y k
  obtain ⟨i,l,d⟩ := (B.stageFormula a x).mp m
  exact B.stageMono h l y (d y k)

theorem stageStep (m : r a b) : r (B.stage a) (B.stage b) :=
  (B.stageFormula b _).mpr ⟨a,m,fun _ g => g⟩

theorem powerStage (h : Ordinal r a) (x : X) :
    r x (B.stage (B.succ a)) ↔ Sub r x (B.stage a) := by
  rw [B.stageFormula]
  constructor
  · rintro ⟨j,m,d⟩
    rcases (B.next a j).mp m with k|rfl
    · exact fun z g => B.stageMono h k z (d z g)
    exact d
  exact fun d => ⟨a,B.step a,d⟩

theorem finalStage (h : Limit r a) (x : X) :
    r x (B.stage a) ↔ ∃ b, r b a ∧ r x (B.stage b) := by
  constructor
  · intro m
    obtain ⟨i,l,d⟩ := (B.stageFormula a x).mp m
    obtain ⟨j,k,e⟩ := h.2.2 i l
    exact ⟨j,k,(B.stageFormula j x).mpr ⟨i,e,d⟩⟩
  exact fun ⟨b,k,u⟩ => B.stageMono h.1 k x u

#print axioms stageUnique
#print axioms powerStage
#print axioms finalStage
end LTF.CHOICE.Base
