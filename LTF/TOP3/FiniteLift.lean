import LTF.TOP3.FiniteSteps
import LTF.TOP3.SevenTransfer

/-!
Only forward preservation on the selected parameters is required.
The raw membership test is used only between names in the target
cut. There is no condition on pairs of arbitrary off-cut names.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.B.ArithGraph (Entry entry)
open LTF.B.EmbeddingFormula (tarski)
open LTF.TOP2.Quotient (Names evaluate)
open LTF.G (W Sim Level)
variable {M : Type} [Ops M] {A : Family M} {i : M}

def Push (A : Family M) (i : M) (p : B.Fm) :=
  ∀ θ η : Nat → A.Tag (S i), (∀ k, A.cut i (θ k).val) →
    (∀ k, (η k).val = A.h (θ k).val) →
    LTF.B.Fm.Holds (A.rel (S i)) θ p → LTF.B.Fm.Holds (A.rel (S i)) η p

structure Forward (A : Family M) (i : M) : Prop where
  rise : ∀ x, A.cut i x → A.cut (S i) x
  low : ∀ x, A.cut i x → A.cut (S i) (A.h x)
  edge : ∀ x y, A.cut i x → A.cut i y → A.edge x y → A.edge (A.h x) (A.h y)
  good : A.Push i goodTest
  same : A.Push i (TOP2.Quotient.Code.similar (m := 2) 0 1).body
  truth : A.Push i (mirror (tarski (m := 4) 0 1 2 3).body)
  read : A.Push i (mirror (entry (m := 3) 0 1 2).body)

namespace Forward
variable (g : A.Forward i)

def inc (x : A.Tag i) : A.Tag (S i) := ⟨x.val,g.rise _ x.property⟩
def jump (x : A.Tag i) : A.Tag (S i) := ⟨A.h x.val,g.low _ x.property⟩

theorem across {p : B.Fm} (test : A.Push i p) (θ : Nat → A.Tag i) :
    LTF.B.Fm.Holds (A.rel (S i)) (g.inc ∘ θ) p →
    LTF.B.Fm.Holds (A.rel (S i)) (g.jump ∘ θ) p :=
  test _ _ (fun k => (θ k).property) (fun _ => rfl)

theorem moveGood (x : A.Tag i) :
    W (A.rel (S i)) (g.inc x) → W (A.rel (S i)) (g.jump x) := by
  have w := g.across g.good (fun _ => x)
  unfold goodTest at w
  rw [TOP2.Quotient.Code.holds_good,TOP2.Quotient.Code.holds_good] at w
  exact w

theorem moveSame (x y : A.Tag i) :
    Sim (A.rel (S i)) (g.inc x) (g.inc y) → Sim (A.rel (S i)) (g.jump x) (g.jump y) := by
  have w := g.across g.same (fun k => if k = 0 then x else y)
  rw [TOP2.Quotient.Code.holds_similar,TOP2.Quotient.Code.holds_similar] at w
  exact w

variable (L : Level (A.rel (S i)))

def Acts (f : L.World → L.World) :=
  ∀ (x : A.Tag i) (a : W (A.rel (S i)) (g.inc x)),
    f (L.cls (g.inc x) a) = L.cls (g.jump x) (g.moveGood x a)

def Reached (X : L.World) :=
  ∃ x : A.Tag i, ∃ a : W (A.rel (S i)) (g.inc x), L.cls (g.inc x) a = X

theorem action : ∃ f, g.Acts L f := by
  classical
  have each (X : L.World) : ∃ Y : L.World, ∀ (x : A.Tag i)
      (a : W (A.rel (S i)) (g.inc x)), L.cls (g.inc x) a = X →
      Y = L.cls (g.jump x) (g.moveGood x a) := by
    by_cases h : g.Reached L X
    · obtain ⟨z,b,rfl⟩ := h
      exact ⟨L.cls (g.jump z) (g.moveGood z b),fun x a e =>
        (L.eq_cls.mpr (g.moveSame x z (L.eq_cls.mp e))).symm⟩
    · exact ⟨X,fun x a e => (h ⟨x,a,e⟩).elim⟩
  exact ⟨fun X => Classical.choose (each X),
    fun x a => Classical.choose_spec (each _) x a rfl⟩

theorem transfer {p : B.Fm} (test : A.Push i (mirror p))
    {f : L.World → L.World} (move : g.Acts L f)
    (θ : Nat → L.World) (old : ∀ j, g.Reached L (θ j)) :
    LTF.B.Fm.Holds L.mem θ p → LTF.B.Fm.Holds L.mem (f ∘ θ) p := by
  let u : Nat → A.Tag i := fun j => Classical.choose (old j)
  have name (j : Nat) : ∃ a, L.cls (g.inc (u j)) a = θ j := Classical.choose_spec (old j)
  have moved : Names L (g.jump ∘ u) (f ∘ θ) := by
    intro j
    obtain ⟨a,e⟩ := name j
    exact ⟨_,(move (u j) a).symm.trans (congrArg f e)⟩
  have names : Names L (g.inc ∘ u) θ := name
  exact fun a => (evaluate L moved p).mp (g.across test u ((evaluate L names p).mpr a))

theorem tests {f : L.World → L.World} (move : g.Acts L f) {Z : L.World}
    (down : ∀ x y, A.cut i y → A.edge x y → A.cut i x)
    (old : ∀ X, L.mem X Z → g.Reached L X) : Seven.Tests L.mem Z f := by
  constructor
  · intro X Y _ m e
    obtain ⟨y,hy,rfl⟩ := old Y m
    obtain ⟨w,a,b,rfl⟩ := L.mem_cls.mp e
    let x : A.Tag i := ⟨w.val,down _ _ y.property b⟩
    have first : f (L.cls w a) = L.cls (g.jump x) (g.moveGood x a) := move x a
    rw [first,move y hy]
    exact L.edge (g.edge _ _ x.property y.property b)
  · exact fun θ inside => g.transfer L g.truth move θ (fun k => old _ (inside k))
  · intro s j x hs hj hx
    let θ (k : Nat) := if k = 0 then s else if k = 1 then j else x
    have all (k : Nat) : L.mem (θ k) Z := by
      unfold θ
      split
      · exact hs
      split <;> assumption
    have a := g.transfer L (p := (entry (m := 3) 0 1 2).body) g.read move θ
      (fun k => old _ (all k))
    rw [B.ArithGraph.holds_entry,B.ArithGraph.holds_entry] at a
    exact a

#print axioms action
#print axioms tests
end Forward
end LTF.TOP3.Offset.Family
