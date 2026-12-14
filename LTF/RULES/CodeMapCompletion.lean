import LTF.RULES.CodeMap

/-! Merge the image of selected source decisions with the target
decisions. Collisions of two different source leaves are checked
explicitly before the target Boolean table is completed. -/
namespace LTF.RULES.CodeMap
open LTF.A.Model LTF.H6
open LTF.H6.Free
variable {M : Type} [Ops M] [IsPA M]
variable {R : M → M → Prop} {F : M → Prop}
variable {p s u v e f n k : M}

private theorem imageMask (defined : Definable₂ R) (family : Definable F)
    (source target sourceEnv targetEnv n k : M) :
    ∃ q, ∀ d, mark q d (num 0) ↔ lt d k ∧
      (mark target d targetEnv ∨
        ∃ a, lt a n ∧ F a ∧ R a d ∧ mark source a sourceEnv) := by
  let P := fun z => ∃ d, z = pair d (num 0) ∧ lt d k ∧
    (mark target d targetEnv ∨
      ∃ a, lt a n ∧ F a ∧ R a d ∧ mark source a sourceEnv)
  have dp : Definable P := by
    unfold Definable P
    repeat' first
      | apply app₁ family
      | apply app₂ defined
      | apply dp_mark
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_and
      | apply dp_or
      | apply dp_ex
  obtain ⟨q,hq,_⟩ := Names.code_of dp (pair k (num 1)) (by
    rintro z ⟨d,rfl,small,_⟩
    exact pair_lt_pair small zero_lt_one)
  refine ⟨q,?_⟩
  intro d
  change bit q (pair d (num 0)) ↔ _
  rw [hq]
  constructor
  · rintro ⟨c,eq,small,hit⟩
    obtain rfl : d = c := (pair_inj eq).1
    exact ⟨small,hit⟩
  · rintro ⟨small,hit⟩
    exact ⟨d,rfl,small,hit⟩

/-- Three kinds of cross conflict suffice: source against target in
each direction, and two source leaves with a common image. -/
theorem imageComplete
    (defined : Definable₂ R) (family : Definable F)
    (sourceLeaf : ∀ a, mark p a e ∨ mark s a e → Leaf a)
    (targetLeaf : ∀ d, mark u d f ∨ mark v d f → Leaf d)
    (preservesLeaf : ∀ a d, F a → Leaf a → R a d → Leaf d)
    (bound : ∀ a d, lt a n → F a → R a d → lt d k)
    (targetSeparate : ∀ d, lt d k → mark u d f → ¬ mark v d f)
    (forward : ∀ a d, lt a n → F a → R a d → mark p a e → ¬ mark v d f)
    (backward : ∀ a d, lt a n → F a → R a d → mark u d f → ¬ mark s a e)
    (sameImage : ∀ a b d, lt a n → lt b n → F a → F b →
      R a d → R b d → mark p a e → ¬ mark s b e) :
    ∃ t, Compatible u v k f t ∧
      ∀ a d, lt a n → F a → R a d →
        (mark p a e → bit t d) ∧ (mark s a e → ¬ bit t d) := by
  obtain ⟨yes,hy⟩ := imageMask defined family p u e f n k
  obtain ⟨no,hn⟩ := imageMask defined family s v e f n k
  have leaf (d : M) (hit : mark yes d (num 0) ∨ mark no d (num 0)) : Leaf d := by
    rcases hit with hit | hit
    · rcases ((hy d).mp hit).2 with here | ⟨a,_,fa,run,old⟩
      · exact targetLeaf d (.inl here)
      · exact preservesLeaf a d fa (sourceLeaf a (.inl old)) run
    · rcases ((hn d).mp hit).2 with here | ⟨a,_,fa,run,old⟩
      · exact targetLeaf d (.inr here)
      · exact preservesLeaf a d fa (sourceLeaf a (.inr old)) run
  have separated (d : M) (small : lt d k)
      (pos : mark yes d (num 0)) (neg : mark no d (num 0)) : False := by
    rcases ((hy d).mp pos).2 with target | ⟨a,ha,fa,ra,source⟩
    · rcases ((hn d).mp neg).2 with bad | ⟨a,ha,fa,ra,bad⟩
      · exact targetSeparate d small target bad
      · exact backward a d ha fa ra target bad
    · rcases ((hn d).mp neg).2 with bad | ⟨b,hb,fb,rb,bad⟩
      · exact forward a d ha fa ra source bad
      · exact sameImage a b d ha hb fa fb ra rb source bad
  obtain ⟨t,complete⟩ := completeCut yes no k (num 0) leaf separated
  refine ⟨t,⟨complete.1,?_⟩,?_⟩
  · intro d small
    exact ⟨fun hit => (complete.2 d small).1 ((hy d).mpr ⟨small,.inl hit⟩),
      fun hit => (complete.2 d small).2 ((hn d).mpr ⟨small,.inl hit⟩)⟩
  · intro a d small fa run
    have dk := bound a d small fa run
    exact ⟨fun hit => (complete.2 d dk).1
        ((hy d).mpr ⟨dk,.inr ⟨a,small,fa,run,hit⟩⟩),
      fun hit => (complete.2 d dk).2
        ((hn d).mpr ⟨dk,.inr ⟨a,small,fa,run,hit⟩⟩)⟩

#print axioms imageComplete
end LTF.RULES.CodeMap
