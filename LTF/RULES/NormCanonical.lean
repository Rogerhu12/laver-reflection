import LTF.RULES.NormCollision
import LTF.RULES.CodeMapCanonical

/-! Canonical choice for the common normal-form table. Every true
source leaf has a positive source leaf with the same normal form. -/
namespace LTF.RULES.NormCanonical
open LTF.A.Model LTF.H6
open LTF.H6.Free
open LTF.LA2.Checker (WF)
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]

theorem canonicalCut (p s cut e : M)
    (oldLeaf : ∀ c, mark p c e ∨ mark s c e → Leaf c)
    (oldSeparate : ∀ c, lt c cut → mark p c e → ¬ mark s c e) :
    ∃ t, Compatible p s cut e t ∧
      ∀ c, lt c cut → Leaf c → (bit t c ↔ mark p c e) := by
  let P := fun z : M => ∃ c, z = pair c e ∧ lt c cut ∧ Leaf c ∧ ¬ mark p c e
  have dp : Definable P := by
    unfold P Leaf Diagonal.atom mark bit pair S
    definable
  obtain ⟨u,spec,_⟩ := Names.code_of dp (pair cut (S e)) (by
    rintro z ⟨c,rfl,small,_,_⟩
    exact pair_lt_pair small (lt_succ_self e))
  have added (c v : M) : mark u c v ↔
      v = e ∧ lt c cut ∧ Leaf c ∧ ¬ mark p c e := by
    change bit u (pair c v) ↔ _
    rw [spec]
    constructor
    · rintro ⟨d,eq,small,leaf,no⟩
      obtain ⟨rfl,rfl⟩ := pair_inj eq
      exact ⟨rfl,small,leaf,no⟩
    · rintro ⟨rfl,small,leaf,no⟩
      exact ⟨c,rfl,small,leaf,no⟩
  obtain ⟨v,join⟩ := Join.combine s u
  have leaf (c : M) (hit : mark p c e ∨ mark v c e) : Leaf c := by
    rcases hit with yes | no
    · exact oldLeaf c (.inl yes)
    · rcases (join c e).mp no with old | new
      · exact oldLeaf c (.inr old)
      · exact ((added c e).mp new).2.2.1
  have separate (c : M) (small : lt c cut) (yes : mark p c e) (no : mark v c e) : False := by
    rcases (join c e).mp no with old | new
    · exact oldSeparate c small yes old
    · exact ((added c e).mp new).2.2.2 yes
  obtain ⟨t,full⟩ := completeCut p v cut e leaf separate
  have keep : Includes p s p v :=
    ⟨fun _ _ h => h,fun c z h => (join c z).mpr (.inl h)⟩
  refine ⟨t,full.pull keep,?_⟩
  intro c small leaf
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact (full.2 c small).2 ((join c e).mpr (.inr
      ((added c e).mpr ⟨rfl,small,leaf,no⟩))) yes
  · exact (full.2 c small).1

private theorem image (p cut e k : M)
    (bound : ∀ a d, lt a cut → Norm.Graph (num 0) e a d → lt d k) :
    ∃ q, ∀ d, mark q d (num 0) ↔
      ∃ a, lt a cut ∧ WF a ∧ Norm.Graph (num 0) e a d ∧ mark p a e := by
  let P := fun z => ∃ d a, z = pair d (num 0) ∧
    lt a cut ∧ WF a ∧ Norm.Graph (num 0) e a d ∧ mark p a e
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_ex
    apply dp_and
    · apply dp_eq
      · apply dt_var
      · apply dt_pair
        · apply dt_var
        · apply dt_const
    apply dp_and
    · apply dp_lt
      · apply dt_var
      · apply dt_const
    apply dp_and
    · apply app₁ NormImages.wfDefined <;> apply dt_var
    apply dp_and
    · apply app₂ (CodeMap.normDefined (num 0) e) <;> apply dt_var
    apply dp_mark
    · apply dt_const
    · apply dt_var
    · apply dt_const
  obtain ⟨q,hq,_⟩ := Names.code_of dp (pair k (num 1)) (by
    rintro z ⟨d,a,rfl,small,_,graph,_⟩
    exact pair_lt_pair (bound a d small graph) zero_lt_one)
  refine ⟨q,?_⟩
  intro d
  change bit q (pair d (num 0)) ↔ _
  rw [hq]
  constructor
  · rintro ⟨c,a,eq,small,wf,graph,hit⟩
    obtain rfl : d = c := (pair_inj eq).1
    exact ⟨a,small,wf,graph,hit⟩
  · rintro ⟨a,small,wf,graph,hit⟩
    exact ⟨d,a,rfl,small,wf,graph,hit⟩

def Aligned (cut e w : M) :=
  ∀ a b d, lt a cut → lt b cut → WF a → WF b →
    Norm.Graph (num 0) e a d → Norm.Graph (num 0) e b d →
      (bit w a ↔ bit w b)

def Origins (p cut e w : M) :=
  ∀ c, lt c cut → WF c → Leaf c → bit w c →
    ∃ a d, lt a cut ∧ WF a ∧ mark p a e ∧
      Norm.Graph (num 0) e c d ∧ Norm.Graph (num 0) e a d

def Plain (p cut e w : M) :=
  ∀ c, lt c cut → ¬ WF c → Leaf c → (bit w c ↔ mark p c e)

variable {h p s : M}

theorem nonempty (live : Stable.Live (names h) (chart selector) p s) (cut e : M) :
    ∃ w, Compatible p s cut e w ∧ Aligned cut e w ∧ Origins p cut e w ∧ Plain p cut e w := by
  obtain ⟨k,bound⟩ := CodeMap.bounded
    (CodeMap.normDefined (num 0) e) (CodeMap.normMorphism (num 0) e) cut
  obtain ⟨yes,hy⟩ := image p cut e k bound
  obtain ⟨no,hn⟩ := image s cut e k bound
  have leaf (d : M) (hit : mark yes d (num 0) ∨ mark no d (num 0)) : Leaf d := by
    rcases hit with hit | hit
    · obtain ⟨a,_,_,graph,old⟩ := (hy d).mp hit
      exact CodeMap.normLeaf graph (live.leaf (.inl old))
    · obtain ⟨a,_,_,graph,old⟩ := (hn d).mp hit
      exact CodeMap.normLeaf graph (live.leaf (.inr old))
  have separated (d : M) (_ : lt d k)
      (pos : mark yes d (num 0)) (neg : mark no d (num 0)) : False := by
    obtain ⟨a,_,wa,ga,pa⟩ := (hy d).mp pos
    obtain ⟨b,_,wb,gb,nb⟩ := (hn d).mp neg
    exact NormImages.noOpposite wa wb ga gb
      (live.positive (byPositive pa)) (live.negative (byNegative nb))
  obtain ⟨t,table,canonical⟩ := canonicalCut yes no k (num 0) leaf separated
  have asserted (a d : M) (small : lt a cut) (wa : WF a)
      (_ : Leaf a) (graph : Norm.Graph (num 0) e a d) :
      (mark p a e → bit t d) ∧ (mark s a e → ¬ bit t d) :=
    ⟨fun hit => (table.2 d (bound a d small graph)).1
        ((hy d).mpr ⟨a,small,wa,graph,hit⟩),
      fun hit => (table.2 d (bound a d small graph)).2
        ((hn d).mpr ⟨a,small,wa,graph,hit⟩)⟩
  obtain ⟨w,compatible,reads,plain⟩ := CodeMap.pullCanonical
    (CodeMap.normDefined (num 0) e) NormImages.wfDefined (CodeMap.normMorphism (num 0) e)
    (fun _ wf => NormImages.wfNeg wf) (fun _ _ wf => NormImages.wfImp wf)
    (fun _ hit => live.leaf hit) (fun _ _ pos neg => live.separate pos neg)
    (fun a d small _ graph => bound a d small graph) table.1 asserted
  refine ⟨w,compatible,?_,?_,plain⟩
  · intro a b d smallA smallB wa wb ga gb
    exact (reads a d smallA wa ga).trans (reads b d smallB wb gb).symm
  · intro c small wc lc trueAt
    obtain ⟨d,graph⟩ := Norm.total e c (num 0)
    have imageTrue := (reads c d small wc graph).mp trueAt
    have imageHit := (canonical d (bound c d small graph)
      (CodeMap.normLeaf graph lc)).mp imageTrue
    obtain ⟨a,smallA,wa,ga,hit⟩ := (hy d).mp imageHit
    exact ⟨a,d,smallA,wa,hit,graph,ga⟩

#print axioms canonicalCut
#print axioms nonempty
end LTF.RULES.NormCanonical
