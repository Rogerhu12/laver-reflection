import LTF.RULES.CodeMapCompletion
import LTF.RULES.LiveExtract

/-! Pull a common image table back to persistent source supports.
Every possible collision is checked against the original global signs.
All source intervals, maps and assignment codes are internal. -/
namespace LTF.RULES.LiveMap
open LTF.A.Model LTF.H6
open LTF.H6.Free
open LTF.RULES.Stable (Live)
variable {M : Type} [Ops M] [IsPA M]
variable {R : M → M → Prop} {F D : M → Prop} {W : Choice.Choices M}
variable {p s u v e f n : M}

/-- The image table is unconstrained apart from the source marks.
This version requires only source-source collision exclusion. -/
theorem sourceOnly
    (defined : Definable₂ R) (family : Definable F) (map : CodeMap.Morphism R)
    (underNeg : ∀ a, F (Choice.negCode a) → F a)
    (underImp : ∀ a d, F (Diagonal.atom 3 a d) → F a ∧ F d)
    (live : Live D W p s)
    (preservesLeaf : ∀ a d, F a → Leaf a → R a d → Leaf d)
    (sameImage : ∀ a b d, lt a n → lt b n → F a → F b →
      Leaf a → Leaf b → R a d → R b d →
      Positive D W a e → Negative D W b e → False) :
    ∃ k t w, Laws k t ∧ Compatible p s n e w ∧
      (∀ a d, lt a n → R a d → lt d k) ∧
      ∀ a d, lt a n → F a → R a d → (bit w a ↔ bit t d) := by
  obtain ⟨k,bound⟩ := CodeMap.bounded defined map n
  have empty (c z : M) : ¬ mark (num 0 : M) c z :=
    fun hit => not_lt_zero _ (Names.bit_lt hit)
  obtain ⟨t,table,asserted⟩ := CodeMap.imageComplete
    (u := num 0) (v := num 0) (f := num 0)
    defined family
    (fun _ hit => live.leaf hit)
    (fun c hit => (hit.elim (empty c (num 0)) (empty c (num 0))).elim)
    preservesLeaf (fun a d small _ run => bound a d small run)
    (fun d _ hit => (empty d (num 0) hit).elim)
    (fun _ d _ _ _ _ hit => empty d (num 0) hit)
    (fun _ d _ _ _ hit => (empty d (num 0) hit).elim)
    (fun a b d smallA smallB fa fb ra rb yes no =>
      sameImage a b d smallA smallB fa fb
        (live.leaf (.inl yes)) (live.leaf (.inr no)) ra rb
        (live.positive (byPositive yes)) (live.negative (byNegative no)))
  obtain ⟨w,source,reads⟩ := CodeMap.pullFamily defined family map underNeg underImp
    (fun _ hit => live.leaf hit) (fun _ _ yes no => live.separate yes no)
    (fun a d small _ run => bound a d small run) table.1
    (fun a d small fa _ run => asserted a d small fa run)
  exact ⟨k,t,w,table.1,source,bound,reads⟩

/-- Two persistent supports synchronize through a possibly many-to-one
code map. Forward, backward, and source-source conflicts are all explicit. -/
theorem synchronize
    (defined : Definable₂ R) (family : Definable F) (map : CodeMap.Morphism R)
    (underNeg : ∀ a, F (Choice.negCode a) → F a)
    (underImp : ∀ a d, F (Diagonal.atom 3 a d) → F a ∧ F d)
    (left : Live D W p s) (right : Live D W u v)
    (preservesLeaf : ∀ a d, F a → Leaf a → R a d → Leaf d)
    (forward : ∀ a d, lt a n → F a → Leaf a → R a d →
      Positive D W a e → Negative D W d f → False)
    (backward : ∀ a d, lt a n → F a → Leaf a → R a d →
      Positive D W d f → Negative D W a e → False)
    (sameImage : ∀ a b d, lt a n → lt b n → F a → F b →
      Leaf a → Leaf b → R a d → R b d →
      Positive D W a e → Negative D W b e → False) :
    ∃ k t w, Compatible u v k f t ∧ Compatible p s n e w ∧
      (∀ a d, lt a n → R a d → lt d k) ∧
      ∀ a d, lt a n → F a → R a d → (bit w a ↔ bit t d) := by
  obtain ⟨k,bound⟩ := CodeMap.bounded defined map n
  obtain ⟨t,table,asserted⟩ := CodeMap.imageComplete defined family
    (fun _ hit => left.leaf hit) (fun _ hit => right.leaf hit)
    preservesLeaf (fun a d small _ run => bound a d small run)
    (fun _ _ yes no => right.separate yes no)
    (fun a d small fa run yes no =>
      forward a d small fa (left.leaf (.inl yes)) run
        (left.positive (byPositive yes)) (right.negative (byNegative no)))
    (fun a d small fa run yes no =>
      backward a d small fa (left.leaf (.inr no)) run
        (right.positive (byPositive yes)) (left.negative (byNegative no)))
    (fun a b d smallA smallB fa fb ra rb yes no =>
      sameImage a b d smallA smallB fa fb
        (left.leaf (.inl yes)) (left.leaf (.inr no)) ra rb
        (left.positive (byPositive yes)) (left.negative (byNegative no)))
  obtain ⟨w,source,reads⟩ := CodeMap.pullFamily defined family map underNeg underImp
    (fun _ hit => left.leaf hit) (fun _ _ yes no => left.separate yes no)
    (fun a d small _ run => bound a d small run) table.1
    (fun a d small fa _ run => asserted a d small fa run)
  exact ⟨k,t,w,table,source,bound,reads⟩

#print axioms sourceOnly
#print axioms synchronize
end LTF.RULES.LiveMap
