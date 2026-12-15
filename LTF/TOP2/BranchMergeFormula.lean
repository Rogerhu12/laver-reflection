import LTF.TOP2.BranchMerge
import LTF.TOP2.LanguageComprehension

/-!
# Two first-order tests for the least equality

The relation variables in the semantic definition range over
objects coding graphs. Matching inspects all members of each
endpoint and uses the same graph in both directions.
-/
namespace LTF.TOP2.Branch.Merge
open LTF.B.ArithGraph (u u₂ fresh)
open LTF.G (MatchRow Reads)
variable {m : Nat}

def pairTest {R : (A : Type) → (A → A → Prop) → (Fin m → A) → A → A → Prop}
    (x y : Fin m)
    (test : ∀ a b : Fin (m+2),
      Describes (m+2) (fun A r v => R A r (v ∘ u₂) (v a) (v b))) :
    Describes m (fun A r v => MatchRow r (R A r v) (v x) (v y)) := by
  unfold MatchRow
  apply Describes.both
  · apply Describes.all
    apply Describes.imp
    · exact .mem (fresh m) (u x)
    apply Describes.ex
    exact .both (.mem (fresh (m+1)) (u₂ y)) (test (u (fresh m)) (fresh (m+1)))
  apply Describes.all
  apply Describes.imp
  · exact .mem (fresh m) (u y)
  apply Describes.ex
  exact .both (.mem (fresh (m+1)) (u₂ x)) (test (fresh (m+1)) (u (fresh m)))

def closedTest (t : Fin m) : Describes m (fun _ r v => G.Closed r (v t)) := by
  unfold G.Closed
  apply Describes.all
  apply Describes.imp
  · exact .mem (fresh m) (u t)
  apply Describes.all
  exact .imp (.mem (fresh (m+1)) (u (fresh m))) (.mem (fresh (m+1)) (u₂ t))

def stepTest (t p : Fin m) : Describes m (fun _ r v => Progressive r (v t) (v p)) := by
  unfold Progressive
  let a := u (fresh m)
  let b := fresh (m+1)
  let q := u₂ p
  have test : Describes (m+2) (fun _ r v => MatchRow r (Reads r (v q)) (v a) (v b)) :=
    pairTest (R := fun _ r v => Reads r (v q)) a b
      (fun x y => .entry (u₂ q) x y)
  apply Describes.all
  apply Describes.all
  exact .imp (.mem a (u₂ t)) (.imp (.mem b (u₂ t))
    (.imp (.either (.eq a b) test) (.entry q a b)))

def sameTest (x y : Fin m) : Describes m (fun _ r v => Same r (v x) (v y)) := by
  unfold Same
  let t := u (fresh m)
  let p := fresh (m+1)
  apply Describes.all
  apply Describes.all
  exact .imp (closedTest t) (.imp (.mem (u₂ x) t) (.imp (.mem (u₂ y) t)
    (.imp (stepTest t p) (.entry p (u₂ x) (u₂ y)))))

def throughTest (x y : Fin m) :
    Describes m (fun _ r v => ∃ z, r z (v y) ∧ Same r (v x) z) := by
  apply Describes.ex
  exact .both (.mem (fresh m) (u y)) (sameTest (u x) (fresh m))

#print axioms sameTest
#print axioms throughTest
end LTF.TOP2.Branch.Merge
