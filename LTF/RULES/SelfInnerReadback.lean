import LTF.RULES.SelfInnerRealize
import LTF.RULES.SelfInnerCounter

/-! Soundness of the corrected reading on each fixed set formula.
Only the external standard syntax is inducted here; the model,
assignment, challenge and every finite table remain internal and
unrestricted. The admissibility premise is explicit throughout. -/
namespace LTF.RULES.SelfInner.Sound
open LTF.A.Model LTF.H6
open Readback (binary unary Matches)
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M] {h e : M}

theorem updateMatches {i : Nat} {v : M} {θ : Nat → Obj h} {z : Obj h}
    (matching : Matches e θ) (changed : Assignment.Change e (num i) z.val v) :
    Matches v (B.Fm.setAt θ i z) := by
  intro j
  by_cases eq : j = i
  · subst j
    simpa [B.Fm.setAt] using changed.1
  · simpa [B.Fm.setAt,eq] using
      changed.2 (num j) (fun same => eq (num_inj.mp same)) _ (matching j)

theorem readings (a : B.Fm) {θ : Nat → Obj h}
    (admitted : Assignment.Admissible (names h) e) (matching : Matches e θ) :
    ∀ q ∈ rich a, Reflects q θ e := by
  induction a generalizing θ e with
  | eq i j =>
    intro q hit
    obtain rfl := List.mem_singleton.mp hit
    unfold Reflects
    rw [B.Fm.code,binary,B.Fm.Holds]
    have actual := SelfInner.equality admitted (matching i) (matching j)
    exact ⟨fun positive => Subtype.ext (actual.1.mp positive),
      fun negative eq => actual.2.mp negative (congrArg Subtype.val eq)⟩
  | mem i j =>
    intro q hit
    obtain rfl := List.mem_singleton.mp hit
    unfold Reflects
    rw [B.Fm.code,binary,B.Fm.Holds]
    have actual := SelfInner.membership admitted (matching i) (matching j)
    exact ⟨actual.1.mp,actual.2.mp⟩
  | neg a ih => exact ih admitted matching
  | imp a d ih jh =>
    intro q hit
    exact (List.mem_append.mp hit).elim
      (fun l => ih admitted matching q l)
      (fun r => jh admitted matching q r)
  | all i a ih =>
    intro q hit
    rcases List.mem_cons.mp hit with rfl | below
    · unfold Reflects
      rw [B.Fm.code,binary,B.Fm.Holds]
      constructor
      · intro positive z
        obtain ⟨v,next⟩ := Choice.nextExists e (num i) z.val
        have updated := Assignment.preserves admitted z.property next.1
        have body := fromReadings a (B.Fm.setAt θ i z) updated
          (ih updated (updateMatches (z := z) matching next.1))
        exact body.1 (positiveInstance admitted positive z.property next)
      · intro negative every
        obtain ⟨x,domain,_,v,changed,bad⟩ := counterChange admitted negative
        let z : Obj h := ⟨x,domain⟩
        have updated := Assignment.preserves admitted domain changed
        have body := fromReadings a (B.Fm.setAt θ i z) updated
          (ih updated (updateMatches (z := z) matching changed))
        exact body.2 bad (every z)
    · exact ih admitted matching q below

theorem soundBoth (a : B.Fm) {θ : Nat → Obj h}
    (admitted : Assignment.Admissible (names h) e) (matching : Matches e θ) :
    Reflects a θ e :=
  fromReadings a θ admitted (readings a admitted matching)

theorem interpret {j : Nat} (t : Laver.Arith.Term 8) (a : B.Fm)
    (ρ : Fin (8+j) → M) (f : Nat → Fin (8+j)) (θ : Nat → Obj h)
    (height : S (val (L1.Rows.env j ρ) t) = h)
    (labels : ∀ i, ρ (f i) = (θ i).val)
    (admitted : Assignment.Admissible (names h) e) (matching : Matches e θ)
    (positive : Positive (names h) (chart selector) (num a.code) e) :
    sat ρ (L1.Top.interpret (adjacent t) j f a) :=
  (Semantics.interpret t a ρ f θ height labels).mpr
    ((soundBoth a admitted matching).1 positive)

#print axioms updateMatches
#print axioms soundBoth
#print axioms interpret
end LTF.RULES.SelfInner.Sound
