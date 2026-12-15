import LTF.CHOICE.Heights

namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {t γ b g d e : X} {i j k l m : Nat} {P : Poset r}

/-- Only an inverse limit needs a name for a new ordinal. -/
def Inverse (r : X → X → Prop) (t γ : X) := Limit r t ∧ ¬ RankRegular r γ

def Quota (r : X → X → Prop) (t γ b g d : X) :=
  (Inverse r t γ → Canonical r b g γ d) ∧ (¬ Inverse r t γ → Check r b γ d)

theorem Coded.inverse : Coded (fun r a => Inverse r (a i) (a j)) := by
  unfold Inverse
  exact Coded.both Coded.limit (Coded.neg Coded.rankRegular)

theorem Coded.quota :
    Coded (fun r a => Quota r (a i) (a j) (a k) (a l) (a m)) := by
  unfold Quota
  exact Coded.both (Coded.imp Coded.inverse Coded.canonical)
    (Coded.imp (Coded.neg Coded.inverse) Coded.check)

theorem quotaExists (P : Poset r) (B : Base r) (rich : Lift.Rich r) (t γ : X) :
    ∃ d, Quota r t γ P.base P.graph d := by
  by_cases h : Inverse r t γ
  · obtain ⟨v,a⟩ := canonicalExists P B rich γ
    exact ⟨v,fun _ => a,fun k => (k h).elim⟩
  exact ⟨_,fun k => (h k).elim,fun _ => (checkIff P B γ _).mpr rfl⟩

theorem Quota.unique (h : Quota r t γ P.base P.graph d) (B : Base r)
    (u : Quota r t γ P.base P.graph e) : d = e := by
  by_cases p : Inverse r t γ
  · exact (h.1 p).unique B (u.1 p)
  exact ((checkIff P B γ d).mp (h.2 p)).symm.trans ((checkIff P B γ e).mp (u.2 p))

theorem Quota.fixed (h : Quota r t γ P.base P.graph d) (B : Base r)
    (p : ¬ Inverse r t γ) : d = P.checkName B γ :=
  ((checkIff P B γ d).mp (h.2 p)).symm

theorem nextNotLimit {i' : X} (B : Base r) (a : Next r i' t) : ¬ Limit r t := by
  intro lim
  obtain ⟨j,m,h⟩ := lim.2.2 i' ((a _).mpr (.inr rfl))
  rcases (a j).mp m with u|u
  · exact B.asymm u h
  exact B.ir _ (u ▸ h)

theorem ordinalCases (o : Ordinal r t) :
    EmptyAt r t ∨ (∃ i, Next r i t) ∨ Limit r t := by
  by_cases e : EmptyAt r t
  · exact .inl e
  by_cases g : ∀ i, r i t → ∃ j, r j t ∧ r i j
  · exact .inr (.inr ⟨o,e,g⟩)
  apply Or.inr
  apply Or.inl
  apply Classical.byContradiction
  intro n
  apply g
  intro i m
  apply Classical.byContradiction
  intro bad
  apply n
  refine ⟨i,?_⟩
  intro z
  constructor
  · intro h
    rcases o.2.2 z i h m with a|a|a
    · exact .inr a
    · exact .inl a
    exact (bad ⟨z,h,a⟩).elim
  rintro (h|rfl)
  · exact o.1 _ m _ h
  exact m

#print axioms Quota.unique
end LTF.CHOICE.Syntax
