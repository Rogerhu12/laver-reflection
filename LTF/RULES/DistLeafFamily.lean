import LTF.RULES.DistCode
import LTF.H6.Coherence

/-! An internally bounded definable family of leaves that cannot be
persistently false has one common completion after a uniform source
challenge. All requested truth bits are added to the same table. -/
namespace LTF.RULES.DistLeafFamily
open LTF.A.Model LTF.H6
open LTF.H6.Free
open Tower (names selector)
open Choice (chart)

variable {M : Type} [Ops M] [IsPA M]
variable {F : M → Prop} {h e cut : M}

def Blocked (F : M → Prop) (h e cut c b : M) :=
  lt c cut → F c → ∀ p s, Mask (names h) (chart selector) b p s → ¬ mark s c e

private theorem blockedDef (defined : Definable F) (h e cut : M) :
    Definable₂ (Blocked F h e cut) := by
  unfold Definable₂ Blocked
  repeat' first
    | apply app₁ defined
    | apply DistCode.maskDef selector
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_not
    | apply dp_imp
    | apply dp_all

theorem blockLater (defined : Definable F)
    (possible : ∀ c, lt c cut → F c → ¬ Negative (names h) (chart selector) c e) :
    ∃ B, ∀ b, le B b → ∀ c, lt c cut → F c → ∀ p s,
      Mask (names h) (chart selector) b p s → ¬ mark s c e := by
  have every (c : M) : Cutoff.Large (Blocked F h e cut c) := by
    by_cases needed : lt c cut ∧ F c
    · obtain ⟨B,no⟩ := Classical.not_forall.mp (possible c needed.1 needed.2)
      refine ⟨B,?_⟩
      intro b high _ _ p s mask hit
      exact no ⟨p,s,weakenBound mask (.inl high),byNegative hit⟩
    · exact ⟨num 0,fun _ _ low fresh => (needed ⟨low,fresh⟩).elim⟩
  obtain ⟨B,bound⟩ := Cutoff.collect cut (Blocked F h e cut)
    (blockedDef defined h e cut) every
  exact ⟨S B,fun b hb c hc => bound b (lt_of_lt_of_le (lt_succ_self B) hb) c hc hc⟩

private theorem marks (defined : Definable F) (cut e : M) :
    ∃ p, ∀ c v, mark p c v ↔ v = e ∧ lt c cut ∧ F c := by
  let P := fun z : M => ∃ c, z = pair c e ∧ lt c cut ∧ F c
  have dp : Definable P := by
    unfold Definable P
    repeat' first
      | apply app₁ defined
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_and
      | apply dp_ex
  obtain ⟨p,spec,_⟩ := Names.code_of dp (pair cut (S e)) (by
    rintro z ⟨c,rfl,low,_⟩
    exact pair_lt_pair low (lt_succ_self e))
  refine ⟨p,?_⟩
  intro c v
  change bit p (pair c v) ↔ _
  rw [spec]
  constructor
  · rintro ⟨j,eq,low,fresh⟩
    have parts := pair_inj eq
    exact ⟨parts.2,parts.1.symm ▸ low,parts.1.symm ▸ fresh⟩
  · rintro ⟨rfl,low,fresh⟩
    exact ⟨c,rfl,low,fresh⟩

theorem completeLater (defined : Definable F)
    (leaves : ∀ c, F c → Leaf c)
    (possible : ∀ c, lt c cut → F c → ¬ Negative (names h) (chart selector) c e) :
    ∃ B, ∀ b, le B b → ∀ p s, Mask (names h) (chart selector) b p s →
      ∃ t, Compatible p s cut e t ∧ ∀ c, lt c cut → F c → bit t c := by
  obtain ⟨B,blocked⟩ := blockLater defined possible
  obtain ⟨new,added⟩ := marks defined cut e
  refine ⟨B,?_⟩
  intro b high p s mask
  obtain ⟨p',joined⟩ := Join.combine p new
  have inc : Includes p s p' s :=
    ⟨fun c v hit => (joined c v).mpr (.inl hit),fun _ _ hit => hit⟩
  have leaf (c : M) : mark p' c e ∨ mark s c e → Leaf c := by
    rintro (yes | no)
    · rcases (joined c e).mp yes with old | new
      · exact mask.leaf c e (.inl old)
      · exact leaves c ((added c e).mp new).2.2
    · exact mask.leaf c e (.inr no)
  have sep (c : M) (low : lt c cut) : mark p' c e → ¬ mark s c e := by
    intro yes no
    rcases (joined c e).mp yes with old | new
    · exact separate mask c e old no
    · exact blocked b high c low ((added c e).mp new).2.2 p s mask no
  obtain ⟨t,compatible⟩ := completeCut p' s cut e leaf sep
  refine ⟨t,compatible.pull inc,?_⟩
  intro c low fresh
  exact (compatible.2 c low).1 ((joined c e).mpr
    (.inr ((added c e).mpr ⟨rfl,low,fresh⟩)))

#print axioms blockLater
#print axioms completeLater
end LTF.RULES.DistLeafFamily
