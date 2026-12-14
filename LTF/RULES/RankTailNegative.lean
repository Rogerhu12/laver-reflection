import LTF.RULES.RankTailGen

/-! A negative universal is added from one actual selected update
whose false body has strictly lower-degree certificates. Neither a
bare false completion nor failure of a positive sign is used as a
negative certificate. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open RankSlice (Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h b r i a e x f p s : M}

theorem appendLowerNegative (source : Mask h b p s) (closed : RankPersistent.Closed r p s)
    (wf : WF a) (rank : Degree (atom 4 i a) r)
    (domain : names h x) (selected : chart selector i a e x)
    (next : Next e i x f) (forced : LocalForces p s a f False) :
    ∃ t, Mask h b p t ∧ RankPersistent.Closed (S r) p t ∧ Free.Includes p s p t ∧
      mark t (atom 4 i a) e ∧ Slice p r p ∧ Slice t r s := by
  have parentExcluded (g : M) : ¬ (mark p (atom 4 i a) g ∨ mark s (atom 4 i a) g) := by
    intro hit
    obtain ⟨_,q,degree,small⟩ := closed _ g hit
    rw [KeyDegree.unique degree rank] at small
    exact lt_irrefl _ small
  obtain ⟨one,singleton⟩ := Diagonal.singleton (atom 4 i a) e
  obtain ⟨t,joined⟩ := Join.combine s one
  have more : Free.Includes p s p t :=
    ⟨fun _ _ hit => hit,fun c g hit => (joined c g).mpr (.inl hit)⟩
  have left : Slice p r p :=
    fun c g => ⟨fun hit => ⟨hit,closed c g (.inl hit)⟩,fun hit => hit.1⟩
  have right : Slice t r s := by
    intro c g
    constructor
    · intro hit
      exact ⟨more.2 c g hit,closed c g (.inr hit)⟩
    · rintro ⟨hit,member⟩
      rcases (joined c g).mp hit with old | extra
      · exact old
      · obtain ⟨rfl,rfl⟩ := (singleton c g).mp extra
        obtain ⟨_,q,degree,small⟩ := member
        rw [KeyDegree.unique degree rank] at small
        exact (lt_irrefl _ small).elim
  have parent : Row h b p t (atom 4 i a) e := by
    refine ⟨RawTree.wfAllIntro i wf,⟨i,a,.inr (.inr rfl)⟩,?_,?_⟩
    · intro j l u v _ _
      constructor
      · intro equal
        have bad : (4 : Nat) = 0 := num_inj.mp (pair_inj equal).1
        omega
      · intro equal
        have bad : (4 : Nat) = 1 := num_inj.mp (pair_inj equal).1
        omega
    · intro j body q equal degree
      have sameBinder : i = j := (pair_inj (pair_inj equal).2).1
      have sameBody : a = body := (pair_inj (pair_inj (pair_inj equal).2).2).1
      subst j body
      have sameRank : q = r := KeyDegree.unique degree rank
      subst q
      constructor
      · intro hit
        exact (parentExcluded e (.inl hit)).elim
      · intro _
        exact ⟨x,domain,selected,f,next,p,s,left,right,forced⟩
  have closed' : RankPersistent.Closed (S r) p t := by
    intro c g hit
    rcases hit with yes | no
    · exact (closed c g (.inl yes)).mono (le_of_lt (lt_succ_self r))
    · rcases (joined c g).mp no with old | extra
      · exact (closed c g (.inr old)).mono (le_of_lt (lt_succ_self r))
      · obtain ⟨rfl,rfl⟩ := (singleton c g).mp extra
        exact ⟨RawTree.wfAllIntro i wf,r,rank,lt_succ_self r⟩
  refine ⟨t,?_,closed',more,(joined _ _).mpr (.inr ((singleton _ _).mpr ⟨rfl,rfl⟩)),left,right⟩
  intro c g hit
  by_cases newPoint : mark one c g
  · obtain ⟨rfl,rfl⟩ := (singleton c g).mp newPoint
    exact parent
  have oldNegative : mark t c g → mark s c g :=
    fun no => ((joined c g).mp no).resolve_right newPoint
  exact (source c g (hit.imp id oldNegative)).keep more id oldNegative

theorem negativeLower (wf : WF a) (rank : Degree (atom 4 i a) r)
    (domain : names h x) (selected : chart selector i a e x)
    (next : Next e i x f)
    (bad : ∀ b, ∃ p s, Mask h b p s ∧ RankPersistent.Closed r p s ∧
      LocalForces p s a f False) :
    ∃ s, Live h (num 0) s ∧ mark s (atom 4 i a) e ∧
      LocalForces (num 0) s (atom 4 i a) e False ∧
      (∀ b, ∃ u v, Mask h b u v ∧ Free.Includes (num 0) s u v ∧
        RankPersistent.Closed (S r) u v) := by
  obtain ⟨one,singleton⟩ := Diagonal.singleton (atom 4 i a) e
  have marked : mark one (atom 4 i a) e := (singleton _ _).mpr ⟨rfl,rfl⟩
  have extensions (b : M) : ∃ u v, Mask h b u v ∧
      Free.Includes (num 0) one u v ∧ RankPersistent.Closed (S r) u v := by
    obtain ⟨p,s,source,closed,body⟩ := bad b
    obtain ⟨v,mask,low,_,hit,_,_⟩ :=
      appendLowerNegative source closed wf rank domain selected next body
    refine ⟨p,v,mask,⟨?_,?_⟩,low⟩
    · intro c g no
      exact (not_lt_zero _ (Names.bit_lt no)).elim
    · intro c g yes
      obtain ⟨rfl,rfl⟩ := (singleton c g).mp yes
      exact hit
  refine ⟨one,?_,marked,LocalForces.byNegative marked,extensions⟩
  intro b
  obtain ⟨u,v,mask,keep,_⟩ := extensions b
  exact ⟨u,v,mask,keep⟩

#print axioms appendLowerNegative
#print axioms negativeLower
end LTF.RULES.RankTail
