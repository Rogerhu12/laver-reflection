import LTF.TOP3.CommandDelay

/-! Eliminate the positive existential and positive conjunction
by refuting the relevant body with its actual cost. -/
namespace LTF.TOP3.Command.Heredity.Unique
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {f : M → Sign F} {R : M → W → W → Prop} {A B : Test F}
  {d i a b x : M} {n : Nat}

theorem rightOnly (g : Logic d (Test.top _) f R)
    (low : lt (conj a b) d) (cl : Closes (num n) (A.both (f b).pos)) :
    Closes (num (n+3)) (A.both (f (conj a b)).pos) := by
  rintro w v step ⟨q,yes⟩
  obtain ⟨u,e,l⟩ := Frame.parts (i := n+1) (j := 2) step
  rw [numeral n] at e
  have no := (f b).reject.abstracted cl e q
  exact (f _).reject.clash ((f _).pos.stable step yes) (g.andNo low l (.inr no))

theorem everyEdit (g : Logic d (Test.top _) f R)
    (low : lt (existsC i a) d)
    (pass : ∀ {w u}, R i w u → A w → A u)
    (cl : Closes (num n) (A.both (f a).pos)) :
    Closes (num (n+3)) (A.both (f (existsC i a)).pos) := by
  rintro w v step ⟨q,yes⟩
  rw [numeral (n+2),numeral (n+1),numeral n] at step
  apply (f _).reject.clash ((f _).pos.stable step yes)
  apply g.exNoAt low step q
  intro w u v e test change
  exact (f _).reject.abstracted cl e (pass change test)

#print axioms rightOnly
#print axioms everyEdit
end LTF.TOP3.Command.Heredity.Unique
