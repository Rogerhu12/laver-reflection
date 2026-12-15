import LTF.RULES.KeyTruthCompletion

/-! Original signs for the self-instantiating masks are sound in one
global value-key reading. The structural induction discharges every
leaf collision and every body obligation used by the joint table. -/
namespace LTF.RULES.KeyTruth
open LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open Key (Graph Inside)
variable {M : Type} [Ops M] [IsPA M]
variable {h r u E e f a b d p s cut : M}

theorem sound (h r : M) : Sound h r := by
  apply strong_induction_on r (soundDefined h)
  intro r smaller u E e a d wf measure admitted same graph
  have family : Key.Family u r a := ⟨wf,r,measure,le_refl r⟩
  constructor
  · intro yes
    obtain ⟨p,s,live,forced⟩ := SelfInner.positiveIff.mp yes
    obtain ⟨w,table,reads⟩ := compatible smaller live admitted same (S a)
    exact (reads a d (lt_succ_self a) family graph).mp
      ((forced w table).mpr trivial)
  · intro no trueKey
    obtain ⟨p,s,live,forced⟩ := SelfInner.negativeIff.mp no
    obtain ⟨w,table,reads⟩ := compatible smaller live admitted same (S a)
    exact (forced w table).mp
      ((reads a d (lt_succ_self a) family graph).mpr trueKey)

theorem positive (wf : WF a) (admitted : Assignment.Admissible (names h) e)
    (same : Inside u E e) (graph : Graph u e a d)
    (yes : SelfInner.Positive (names h) (chart selector) a e) : Truth h u E d := by
  obtain ⟨rank,measure⟩ := Norm.total (num 0) a u
  exact (sound h rank u E e a d wf measure admitted same graph).1 yes

theorem negative (wf : WF a) (admitted : Assignment.Admissible (names h) e)
    (same : Inside u E e) (graph : Graph u e a d)
    (no : SelfInner.Negative (names h) (chart selector) a e) : ¬ Truth h u E d := by
  obtain ⟨rank,measure⟩ := Norm.total (num 0) a u
  exact (sound h rank u E e a d wf measure admitted same graph).2 no

theorem noOpposite (wa : WF a) (wb : WF b)
    (ae : Assignment.Admissible (names h) e)
    (af : Assignment.Admissible (names h) f) (same : Inside u e f)
    (left : Graph u e a d) (right : Graph u f b d)
    (yes : SelfInner.Positive (names h) (chart selector) a e)
    (no : SelfInner.Negative (names h) (chart selector) b f) : False :=
  negative wb af same right no
    (positive wa ae (Key.Inside.refl u e) left yes)

/-- Every internally finite prefix has one compatible table agreeing
with the same global key reading on all its well-formed codes. The
original support is preserved at every assignment. -/
theorem complete
    (live : SelfInner.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (same : Inside u E e)
    (cut : M) :
    ∃ w, SelfInner.Compatible p s cut e w ∧
      ∀ a d, lt a cut → WF a → Graph u e a d →
        (bit w a ↔ Truth h u E d) := by
  obtain ⟨w,table,reads⟩ := compatible (r := cut)
    (fun q _ => sound h q) live admitted same cut
  refine ⟨w,table,?_⟩
  intro a d low wf graph
  obtain ⟨rank,measure⟩ := Norm.total (num 0) a u
  have family : Key.Family u cut a :=
    ⟨wf,rank,measure,.inl (lt_of_le_of_lt (Key.normNonincrease wf measure) low)⟩
  exact reads a d low family graph

#print axioms sound
#print axioms noOpposite
#print axioms complete
end LTF.RULES.KeyTruth
