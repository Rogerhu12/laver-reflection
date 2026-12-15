import LTF.Integration.Compare

/-! Strengthening the allowed alternatives of a row test preserves
the original tape, including all its earlier-reference addresses. -/
namespace LTF.CHOICE.Tape
open LaverReflection
open LTF.A.Model (Ops sat sat_and sat_ex ext)

/-- Semantic inclusion at every binder depth. -/
def Expands (p q : F) : Prop :=
  ∀ {M : Type} [Ops M] {n : Nat} (ρ : Fin n → M), sat ρ (p n) → sat ρ (q n)

variable {p q r : F}

theorem orLeft (h : Expands p q) : Expands (eitherF p r) (eitherF q r) := by
  intro M ops n ρ
  change (¬ sat ρ (p n) → sat ρ (r n)) → (¬ sat ρ (q n) → sat ρ (r n))
  exact fun old hn => old (fun hp => hn (h ρ hp))

theorem orRight (h : Expands p q) : Expands (eitherF r p) (eitherF r q) := by
  intro M ops n ρ
  change (¬ sat ρ (r n) → sat ρ (p n)) → (¬ sat ρ (r n) → sat ρ (q n))
  exact fun old hn => h ρ (old hn)

theorem insertLeft : Expands p (eitherF q p) := by
  intro M ops n ρ
  change sat ρ (p n) → (¬ sat ρ (q n) → sat ρ (p n))
  exact fun hp _ => hp

theorem insertRight : Expands p (eitherF p q) := by
  intro M ops n ρ
  change sat ρ (p n) → (¬ sat ρ (p n) → sat ρ (q n))
  exact fun hp hn => (hn hp).elim

theorem andRight (h : Expands p q) : Expands (both r p) (both r q) := by
  intro M ops n ρ old
  obtain ⟨hr,hp⟩ := (sat_and ρ (r n) (p n)).mp old
  exact (sat_and ρ (r n) (q n)).mpr ⟨hr,h ρ hp⟩

theorem existsMono {f g : T → F} (h : ∀ x, Expands (f x) (g x)) :
    Expands (someF f) (someF g) := by
  intro M ops n ρ old
  obtain ⟨a,ha⟩ := (sat_ex ρ (f (slot n) (n+1))).mp old
  exact (sat_ex ρ (g (slot n) (n+1))).mpr ⟨a,h (slot n) (ext a ρ) ha⟩

theorem everyMono {f g : T → F} {b : T} (h : ∀ x, Expands (f x) (g x)) :
    Expands (everyLt b f) (everyLt b g) := by
  intro M ops n ρ
  let guard := less (slot n) b (n+1)
  change (∀ a, sat (ext a ρ) guard → sat (ext a ρ) (f (slot n) (n+1))) →
    (∀ a, sat (ext a ρ) guard → sat (ext a ρ) (g (slot n) (n+1)))
  exact fun old a low => h (slot n) (ext a ρ) (old a low)

theorem someMono {f g : T → F} {b : T} (h : ∀ x, Expands (f x) (g x)) :
    Expands (someLt b f) (someLt b g) :=
  existsMono (f := fun x => both (less x b) (f x))
    (g := fun x => both (less x b) (g x)) (fun x => andRight (h x))

theorem tapeMono {s t : Rule} (h : ∀ H x, Expands (s H x) (t H x)) (d goal : T) :
    Expands (tape s d goal) (tape t d goal) := by
  unfold tape three two
  apply existsMono
  intro B
  apply existsMono
  intro l
  apply existsMono
  intro c
  apply andRight
  apply andRight
  apply andRight
  apply andRight
  apply everyMono
  intro i
  apply someMono
  intro x
  exact andRight (h _ x)

theorem proofMono {s : Rule}
    (h : ∀ H x, Expands (theoremRow H x) (s H x)) (H : Prior) (r : T) :
    Expands (proofRule H r) (eitherF (wfRule H r)
      (eitherF (absentRule H r) (eitherF (replaceRule H r)
        (eitherF (closureRule H r) (eitherF (numeralRule H r) (s H r)))))) := by
  unfold proofRule
  apply orRight
  apply orRight
  apply orRight
  apply orRight
  apply orRight
  exact h H r

#print axioms tapeMono
#print axioms proofMono
end LTF.CHOICE.Tape
