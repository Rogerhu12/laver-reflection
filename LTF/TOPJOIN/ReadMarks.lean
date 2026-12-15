import LTF.TOPJOIN.MarkDef
import LTF.DESCENT.TrialMap

/-! Reading the three Tarski–Vaught conditions. The address of
the new witness dominates the membership tests for every parameter
of the PA assignment, including its default. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M] {F : M → Prop} {k u D i j n a b c x y z q e f : M}
open LTF.TOP2.Branch (Traced)
variable {Q : M → (M → Prop) → Prop}

theorem witnessHigh (z a e : M) :
    lt a (witness z a e) ∧ lt (address 1 (S e) z) (witness z a e) := by
  have m : lt (pair a (address 1 (S e) z)) (witness z a e) :=
    lt_trans (snd_lt_pair ..) (snd_lt_pair ..)
  exact ⟨lt_trans (fst_lt_pair ..) m,lt_trans (snd_lt_pair ..) m⟩

theorem witnessParam (z a : M) (h : Lookup e j x) :
    lt (address 1 x z) (witness z a e) := by
  have t : le x (S e) := by
    rcases smallName h with b|rfl
    · exact le_of_lt (lt_trans b (lt_succ_self _))
    rw [numeral 0]
    exact succ_le_of_lt (zero_lt_succ e)
  exact lt_of_le_of_lt (addressBound t _) (witnessHigh z a e).2

theorem tracedMember (h : Traced F (fun k U => MemberAt k U x y)) : R F x y := by
  obtain ⟨_,_,o,a,r⟩ := h.one (address 1 x y)
  exact r.mpr (o a)

theorem tracedTV (h : Traced F (fun k U => TVAt k U z))
    (i q e : M) (old : ∀ j x, Lookup e j x → R F x z)
    (bad : ¬ F (pair (quant i q) e)) :
    ∃ x f, R F x z ∧ Change e i x f ∧ ¬ F (pair q f) := by
  let a := pair (quant i q) e
  let u := witness z a e
  obtain ⟨f,c⟩ := H6.Assignment.replaceName i u e
  let n := pair u (pair (address 1 u z) (pair q f))
  have l : lt u n := fst_lt_pair ..
  have m : lt (address 1 u z) n := lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
  have t : lt (pair q f) n := lt_trans (snd_lt_pair ..) (snd_lt_pair ..)
  obtain ⟨k,U,d,p,agree⟩ := h n
  have inside : ∀ j x, Lookup e j x → R U x z :=
    fun j x look => (agree _ (lt_trans (witnessParam z a look) l)).mp (old j x look)
  have absent : ¬ U a := fun y => bad
    ((agree a (lt_trans (witnessHigh z a e).1 l)).mpr y)
  obtain ⟨here,miss⟩ := p i q e a u f rfl rfl (lt_trans l d) inside absent c
  exact ⟨u,f,(agree _ m).mpr (here (lt_trans m d)),c,
    fun good => miss (lt_trans t d) ((agree _ t).mp good)⟩

theorem tracedSegment (h : Traced F (fun k U => SegmentAt k U z)) :
    Segment F z := by
  refine ⟨tracedMember (h.map (fun _ _ t => t.1)),?_,
    tracedTV (h.map (fun _ _ t => t.2.2))⟩
  intro x y r t
  obtain ⟨_,_,p,l,m,n,a,b,c⟩ := h.three (address 1 x y) (address 1 y z) (address 1 x z)
  exact c.mpr (p.2.1 x y l m n (a.mp r) (b.mp t))

theorem tracedTwo (h : Traced F (fun k U => TwoAt k U x y a)) : Two F x y a := by
  intro z
  obtain ⟨_,_,p,l,m,n,c,r,t⟩ := h.three (address 1 z a) (address 0 z x) (address 0 z y)
  exact c.trans ((p z l m n).trans (or_congr r.symm t.symm))

theorem tracedPair (h : Traced F (fun k U => PairObs k U x y a b c)) :
    PairAt F x y a :=
  ⟨b,c,tracedTwo (h.map (fun _ _ t => t.1)),tracedTwo (h.map (fun _ _ t => t.2.1)),
    tracedTwo (h.map (fun _ _ t => t.2.2))⟩

#print axioms tracedSegment
end LTF.TOPJOIN
