import LTF.TOPJOIN.ReadMarks

/-! A trace with the bounded observations has the required unrestricted
common witnesses. The names of the graph witnesses are fixed before
passing to any larger finite prefix. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M] {F : M → Prop} {k u D i j n a b c x y z q e f : M}
open LTF.TOP2.Branch (Traced)
variable {Q : M → (M → Prop) → Prop}

theorem underMember {P : M → (M → Prop) → Prop} (h : Traced F Q)
    (r : R F x y) (a b : M)
    (get : ∀ k U, Q k U → lt a k → lt b k → lt (address 1 x y) k → R U x y → P k U) :
    Traced F P := by
  intro n
  let m := pair (pair a b) (pair n (address 1 x y))
  have d : lt (pair a b) m := fst_lt_pair ..
  have l : lt n m := lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
  have t : lt (address 1 x y) m := lt_trans (snd_lt_pair ..) (snd_lt_pair ..)
  obtain ⟨k,U,s,u,agree⟩ := h m
  exact ⟨k,U,lt_trans l s,get _ _ u (lt_trans (fst_lt_pair ..) (lt_trans d s))
    (lt_trans (snd_lt_pair ..) (lt_trans d s)) (lt_trans t s)
    ((agree _ t).mp r),fun _ q => agree _ (lt_trans q l)⟩

theorem tracedStore (h : Traced F StoreAt) (r : R F x lower) :
    ∃ a, R F a graph ∧ PairAt F x (shift x) a := by
  let a := forward x
  have read : Traced F (fun k U => MemberAt k U (slotC a) graph ∧
      PairObs k U x (shift x) (slotC a) (slotA a) (slotB a)) :=
    underMember h r a a (fun _ _ t l _ m good => t x a rfl l m good)
  exact ⟨slotC a,tracedMember (read.map (fun _ _ t => t.1)),
    tracedPair (b := slotA a) (c := slotB a) (read.map (fun _ _ t => t.2))⟩

theorem tracedRead (h : Traced F ReadAt) (r : R F x graph) :
    ∃ y, R F y lower ∧ PairAt F y (shift y) x := by
  let a := backward x
  have read : Traced F (fun k U => MemberAt k U (slotA a) lower ∧
      PairObs k U (slotA a) (shift (slotA a)) x (slotB a) (slotC a)) :=
    underMember h r a (shift (slotA a))
      (fun _ _ t l s m good => t x a rfl l m good s)
  exact ⟨slotA a,tracedMember (read.map (fun _ _ t => t.1)),
    tracedPair (b := slotB a) (c := slotC a) (read.map (fun _ _ t => t.2))⟩

theorem common (h : Traced F (Marks D)) : Common D F where
  defaultFixed := by
    obtain ⟨_,_,g,l,r⟩ := h.one (address 0 (shift (num 1)) (num 1))
    exact r.mpr (g.1.1 l)
  transfer := by
    intro q e f m
    obtain ⟨_,_,g,l,t,a,b⟩ := h.two (pair q e) (pair q f)
    exact a.trans ((g.1.2 q e f m l t).trans b.symm)
  initial := tracedSegment (h.map (fun _ _ t => t.2.1))
  source := tracedSegment (h.map (fun _ _ t => t.2.2.1))
  target := tracedSegment (h.map (fun _ _ t => t.2.2.2.1))
  climbs := tracedMember (h.map (fun _ _ t => t.2.2.2.2.1.1))
  grows := tracedMember (h.map (fun _ _ t => t.2.2.2.2.1.2.1))
  orbit := by
    refine ⟨Track,trackDef,firstIn,fun _ _ _ g => g.next,?_⟩
    intro i x b t
    exact tracedMember (h.map (fun _ _ g => g.2.2.2.2.1.2.2 i x b t))
  total := fun _ r => tracedStore (h.map (fun _ _ t => t.2.2.2.2.2.1)) r
  exactGraph := fun _ r => tracedRead (h.map (fun _ _ t => t.2.2.2.2.2.2)) r

#print axioms common
end LTF.TOPJOIN
