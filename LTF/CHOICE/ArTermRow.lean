import LTF.CHOICE.ArTerm

namespace LTF.CHOICE.Comparison
open LTF.A.Model LTF.DESCENT LTF.G LTF.CHOICE.Arithmetic LTF.B.FromTape LTF.B.FromTape.Translate
variable {M X Y Z : Type} [Ops M] [IsPA M] {w : World M X} {v : World M Y}
  {s : Z → Z → Prop} {h z p f g u : M} {C : Comparison w v s}

theorem Term.next (d : ¬ lt z h) (a : C.Term h (S z) g) :
    C.Term h z (Graph.nextValue z g) := by
  intro e l m
  obtain ⟨x,y,k,i,j⟩ := a e l m
  obtain ⟨u,r,b,q,t⟩ := k.successor
  exact ⟨u,r,b,evalSucc C.ground d i q,evalSucc C.target d j t⟩

theorem Term.binary {F : M → M → M → Graph.Z M} {R : X → X → X → Prop} {T : Y → Y → Y → Prop}
    (d : ¬ lt z h) (a : C.Term h (S z) g) (b : C.Term h (S (S z)) u)
    (m : C.Calculates R T) (r : ReadsOp w F R) (t : ReadsOp v F T) :
    C.Term h z (Graph.binaryValue F z g u) := by
  intro e l k
  obtain ⟨x,y,s',i,j⟩ := a e l k
  obtain ⟨x',y',s'',i',j'⟩ := b e l k
  obtain ⟨a',b',k',m',n'⟩ := m s' s''
  exact ⟨a',b',k',evalBinary r d i i' m',evalBinary t d j j' n'⟩

theorem termRow {R : H.Prior M} (d : ¬ lt z h)
    (step : ValRow R h p z f)
    (ih : ∀ h u z g, R 0 [h,u,z,g] → C.Term h z g) :
    C.Term h z f := by
  rcases step with ⟨a,b,_,q,rfl⟩|⟨_,rfl⟩|⟨_,_,_,k,rfl⟩|⟨_,_,_,_,i,j,o⟩
  · intro e l m
    have low : lt b h := by
      rw [← q]
      exact lt_of_le_of_lt (le_add_left _ _) (lt_succ_self _)
    exact ⟨_,_,m b low,evalVar low,evalVar low⟩
  · intro _ _ _
    obtain ⟨x,y,b,g',l⟩ := C.emptyPair
    exact ⟨x,y,b,evalEmpty C.ground g',evalEmpty C.target l⟩
  · exact (ih _ _ _ _ k).next d
  have a := ih _ _ _ _ i
  have b := ih _ _ _ _ j
  rcases o with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact a.binary d b C.plus Reading.plus Reading.plus
  · exact a.binary d b C.times Reading.times Reading.times
  exact a.binary d b C.power Reading.power Reading.power

#print axioms termRow
end LTF.CHOICE.Comparison
