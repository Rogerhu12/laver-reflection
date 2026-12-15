import LTF.CHOICE.ZEmbedding

namespace LTF.CHOICE.Scheme
variable {X : Type}

/-- The height of the target is strictly below the chosen limit.
All auxiliary graphs will be bounded using this one inequality. -/
def Below (r : X → X → Prop) (l m : X) :=
  Arithmetic.Natural r m ∧ ∃ omega a b, (∀ d, r d omega ↔ Arithmetic.Natural r d) ∧
    G.Limit r a ∧ G.Limit r b ∧ r omega a ∧ r a b ∧ r b l ∧
    ∃ V W f, G.RankStage r a V ∧ G.RankStage r b W ∧
      G.Internal.Elementary r (TOP2.internalForms r) omega f V W ∧ Critical r f a m

end LTF.CHOICE.Scheme
