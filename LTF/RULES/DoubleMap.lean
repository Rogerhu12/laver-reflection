import LTF.RULES.LiveMap

/-! Two different code maps send two persistent supports to one common
Boolean image table. Four kinds of collisions are checked separately;
the two assignments are never identified. -/
namespace LTF.RULES.DoubleMap
open LTF.A.Model LTF.H6
open Free
open Stable (Live)
variable {M : Type} [Ops M] [IsPA M]
variable {R Q : M → M → Prop} {F G D : M → Prop} {W : Choice.Choices M}
variable {p s u v e f n m : M}

private theorem image
    (defined : Definable₂ R) (family : Definable F) (p e n k : M)
    (bound : ∀ a d, lt a n → R a d → lt d k) :
    ∃ q, ∀ d, mark q d (num 0) ↔
      ∃ a, lt a n ∧ F a ∧ R a d ∧ mark p a e := by
  let P := fun z => ∃ d a, z = pair d (num 0) ∧
    lt a n ∧ F a ∧ R a d ∧ mark p a e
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
      | apply dp_ex
  obtain ⟨q,hq,_⟩ := Names.code_of dp (pair k (num 1)) (by
    rintro z ⟨d,a,rfl,small,_,run,_⟩
    exact pair_lt_pair (bound a d small run) zero_lt_one)
  refine ⟨q,?_⟩
  intro d
  change bit q (pair d (num 0)) ↔ _
  rw [hq]
  constructor
  · rintro ⟨c,a,eq,small,fa,run,hit⟩
    obtain rfl : d = c := (pair_inj eq).1
    exact ⟨a,small,fa,run,hit⟩
  · rintro ⟨a,small,fa,run,hit⟩
    exact ⟨d,a,rfl,small,fa,run,hit⟩

/-- The maps may be noninjective, and may depend on different
environments. No conflict condition is suppressed by merging them. -/
theorem synchronize
    (definedR : Definable₂ R) (definedQ : Definable₂ Q)
    (familyF : Definable F) (familyG : Definable G)
    (mapR : CodeMap.Morphism R) (mapQ : CodeMap.Morphism Q)
    (negF : ∀ a, F (Choice.negCode a) → F a)
    (impF : ∀ a b, F (Diagonal.atom 3 a b) → F a ∧ F b)
    (negG : ∀ a, G (Choice.negCode a) → G a)
    (impG : ∀ a b, G (Diagonal.atom 3 a b) → G a ∧ G b)
    (left : Live D W p s) (right : Live D W u v)
    (leafR : ∀ a d, F a → Leaf a → R a d → Leaf d)
    (leafQ : ∀ a d, G a → Leaf a → Q a d → Leaf d)
    (sameLeft : ∀ a b d, lt a n → lt b n → F a → F b →
      Leaf a → Leaf b → R a d → R b d →
      Positive D W a e → Negative D W b e → False)
    (sameRight : ∀ a b d, lt a m → lt b m → G a → G b →
      Leaf a → Leaf b → Q a d → Q b d →
      Positive D W a f → Negative D W b f → False)
    (forward : ∀ a b d, lt a n → lt b m → F a → G b →
      Leaf a → Leaf b → R a d → Q b d →
      Positive D W a e → Negative D W b f → False)
    (backward : ∀ a b d, lt a n → lt b m → F a → G b →
      Leaf a → Leaf b → R a d → Q b d →
      Positive D W b f → Negative D W a e → False) :
    ∃ k t w z, Laws k t ∧ Compatible p s n e w ∧ Compatible u v m f z ∧
      (∀ a d, lt a n → R a d → lt d k) ∧
      (∀ a d, lt a m → Q a d → lt d k) ∧
      (∀ a d, lt a n → F a → R a d → (bit w a ↔ bit t d)) ∧
      ∀ a d, lt a m → G a → Q a d → (bit z a ↔ bit t d) := by
  obtain ⟨kR,boundR⟩ := CodeMap.bounded definedR mapR n
  obtain ⟨kQ,boundQ⟩ := CodeMap.bounded definedQ mapQ m
  let k := add kR kQ
  have leftBound (a d : M) (small : lt a n) (run : R a d) : lt d k :=
    lt_of_lt_of_le (boundR a d small run) (le_add_right _ _)
  have rightBound (a d : M) (small : lt a m) (run : Q a d) : lt d k :=
    lt_of_lt_of_le (boundQ a d small run) (le_add_left _ _)
  obtain ⟨yes,hy⟩ := image definedQ familyG u f m k rightBound
  obtain ⟨no,hn⟩ := image definedQ familyG v f m k rightBound
  have targetLeaf (d : M) (hit : mark yes d (num 0) ∨ mark no d (num 0)) : Leaf d := by
    rcases hit with hit | hit
    · obtain ⟨a,_,ga,run,old⟩ := (hy d).mp hit
      exact leafQ a d ga (right.leaf (.inl old)) run
    · obtain ⟨a,_,ga,run,old⟩ := (hn d).mp hit
      exact leafQ a d ga (right.leaf (.inr old)) run
  have targetSeparate (d : M) (_ : lt d k)
      (pos : mark yes d (num 0)) (neg : mark no d (num 0)) : False := by
    obtain ⟨a,smallA,ga,runA,pa⟩ := (hy d).mp pos
    obtain ⟨b,smallB,gb,runB,nb⟩ := (hn d).mp neg
    exact sameRight a b d smallA smallB ga gb
      (right.leaf (.inl pa)) (right.leaf (.inr nb)) runA runB
      (right.positive (byPositive pa)) (right.negative (byNegative nb))
  obtain ⟨t,imageTable,leftAsserted⟩ := CodeMap.imageComplete
    (u := yes) (v := no) (f := num 0)
    definedR familyF (fun _ hit => left.leaf hit) targetLeaf leafR
    (fun a d small _ run => leftBound a d small run) targetSeparate
    (by
      intro a d small fa run pos neg
      obtain ⟨b,smallB,gb,runB,nb⟩ := (hn d).mp neg
      exact forward a b d small smallB fa gb
        (left.leaf (.inl pos)) (right.leaf (.inr nb)) run runB
        (left.positive (byPositive pos)) (right.negative (byNegative nb)))
    (by
      intro a d small fa run pos neg
      obtain ⟨b,smallB,gb,runB,pb⟩ := (hy d).mp pos
      exact backward a b d small smallB fa gb
        (left.leaf (.inr neg)) (right.leaf (.inl pb)) run runB
        (right.positive (byPositive pb)) (left.negative (byNegative neg)))
    (fun a b d smallA smallB fa fb ra rb pos neg =>
      sameLeft a b d smallA smallB fa fb
        (left.leaf (.inl pos)) (left.leaf (.inr neg)) ra rb
        (left.positive (byPositive pos)) (left.negative (byNegative neg)))
  obtain ⟨w,ct,readLeft⟩ := CodeMap.pullFamily definedR familyF mapR negF impF
    (fun _ hit => left.leaf hit) (fun _ _ pos neg => left.separate pos neg)
    (fun a d small _ run => leftBound a d small run) imageTable.1
    (fun a d small fa _ run => leftAsserted a d small fa run)
  have rightAsserted (a d : M) (small : lt a m) (ga : G a)
      (_ : Leaf a) (run : Q a d) :
      (mark u a f → bit t d) ∧ (mark v a f → ¬ bit t d) :=
    ⟨fun hit => (imageTable.2 d (rightBound a d small run)).1
        ((hy d).mpr ⟨a,small,ga,run,hit⟩),
      fun hit => (imageTable.2 d (rightBound a d small run)).2
        ((hn d).mpr ⟨a,small,ga,run,hit⟩)⟩
  obtain ⟨z,cz,readRight⟩ := CodeMap.pullFamily definedQ familyG mapQ negG impG
    (fun _ hit => right.leaf hit) (fun _ _ pos neg => right.separate pos neg)
    (fun a d small _ run => rightBound a d small run) imageTable.1 rightAsserted
  exact ⟨k,t,w,z,imageTable.1,ct,cz,leftBound,rightBound,readLeft,readRight⟩

#print axioms synchronize
end LTF.RULES.DoubleMap
