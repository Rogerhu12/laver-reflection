import LTF.RULES.RankTailMask

/-! Persistent supports for the strictly filtered finite-mask clauses.
The operations retain actual mask extensions at every challenge.
No completion or consistency statement is part of Live. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open LTF.LA2.Checker (WF)
open RankSlice (Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s u v a d c e bound : M}

theorem Live.mono (source : Live h p s) (keep : Free.Includes u v p s) :
    Live h u v := by
  intro b
  obtain ⟨a,d,mask,included⟩ := source b
  exact ⟨a,d,mask,⟨fun c e hit => included.1 c e (keep.1 c e hit),
    fun c e hit => included.2 c e (keep.2 c e hit)⟩⟩

theorem Live.merge (first : Live h p s) (second : Live h u v) :
    ∃ a d, Live h a d ∧ Free.Includes p s a d ∧ Free.Includes u v a d := by
  obtain ⟨a,ha⟩ := Join.combine p u
  obtain ⟨d,hd⟩ := Join.combine s v
  have left : Free.Includes p s a d :=
    ⟨fun c e hit => (ha c e).mpr (.inl hit),
      fun c e hit => (hd c e).mpr (.inl hit)⟩
  have right : Free.Includes u v a d :=
    ⟨fun c e hit => (ha c e).mpr (.inr hit),
      fun c e hit => (hd c e).mpr (.inr hit)⟩
  refine ⟨a,d,?_,left,right⟩
  intro b
  obtain ⟨p',s',firstMask,firstKeep⟩ := first b
  obtain ⟨u',v',secondMask,secondKeep⟩ := second b
  obtain ⟨r,t,mask,inFirst,inSecond⟩ := _root_.LTF.RULES.RankTail.merge firstMask secondMask
  refine ⟨r,t,mask,⟨?_,?_⟩⟩
  · intro c e hit
    exact ((ha c e).mp hit).elim
      (fun old => inFirst.1 c e (firstKeep.1 c e old))
      (fun old => inSecond.1 c e (secondKeep.1 c e old))
  · intro c e hit
    exact ((hd c e).mp hit).elim
      (fun old => inFirst.2 c e (firstKeep.2 c e old))
      (fun old => inSecond.2 c e (secondKeep.2 c e old))

theorem Live.empty (h : M) : Live h (num 0) (num 0) := by
  intro b
  exact ⟨num 0,num 0,Mask.empty h b,⟨fun _ _ hit => hit,fun _ _ hit => hit⟩⟩

theorem Live.formed (source : Live h p s)
    (hit : mark p c e ∨ mark s c e) : WF c := by
  obtain ⟨u,v,mask,keep⟩ := source (num 0)
  exact mask.formed (hit.imp (keep.1 c e) (keep.2 c e))

theorem Live.leaf (source : Live h p s)
    (hit : mark p c e ∨ mark s c e) : Free.Leaf c := by
  obtain ⟨u,v,mask,keep⟩ := source (num 0)
  exact mask.leaf (hit.imp (keep.1 c e) (keep.2 c e))

/-- Every later mask extension can be clipped to the same degree
without changing the chosen low-degree seed. -/
theorem Live.clip (source : Live h p s)
    (left : Slice p bound u) (right : Slice s bound v) : Live h u v := by
  intro b
  obtain ⟨a,d,mask,keep⟩ := source b
  obtain ⟨a',positive⟩ := RankSlice.clip a bound
  obtain ⟨d',negative⟩ := RankSlice.clip d bound
  refine ⟨a',d',mask.clip positive negative,⟨?_,?_⟩⟩
  · intro c e hit
    exact positive.keeps (left.member hit) (keep.1 c e (left.forget hit))
  · intro c e hit
    exact negative.keeps (right.member hit) (keep.2 c e (right.forget hit))

#print axioms Live.merge
#print axioms Live.clip
end LTF.RULES.RankTail
