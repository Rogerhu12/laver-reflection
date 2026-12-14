import LTF.TOP3.OffsetOrder
import LTF.TOP3.Staged
import LTF.TOP2.QuotientTransfer

/-!
# The fixed tests at an internally indexed pair of cuts

Only one quotient is used, on the larger cut. For each raw test the
three inputs are its bottom instance, the two-cut comparison shifted
through the internal interval, and its final instance. At the top the
inclusion and the raw shift therefore agree on that particular test.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.B.ZFHelpers (span)
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (language tarski)
open LTF.TOP2.Quotient (Names evaluate)
open LTF.TOP2.Quotient.Compile (finite atSlot)
open LTF.G (W Sim)
variable {M : Type} [Ops M] {A : Family M} {i : M}

/-- The two instances of the ordinary test and one comparison test. -/
structure Pass (A : Family M) (i : M) (p : B.Fm) : Prop where
  first : ∀ v, A.Moves (num 0) (G.TwoLevels.rel 0 (finite (span p) p)) (num 0) v
  compare : ∀ j, lt j i → A.Moves j (compareTest (finite (span p) p)) (num 0)
    (fun _ => num 0)
  last : ∀ v, A.Moves i (G.TwoLevels.rel 0 (finite (span p) p)) (num 0) v

def mirror (p : B.Fm) := (TOP2.Quotient.Code.formula p (TOP2.Quotient.Compile.slot (span p))).body

/-- Eight tests. The last one is bidirectional and hence also covers
the negated entry test. -/
structure Gates (A : Family M) (i : M) : Prop where
  rise : ∀ x, A.cut i x → A.cut (S i) x
  low : ∀ x, A.Moves i (.low 0 (0 : Fin 1)) (num 0) (fun _ => x)
  edge : ∀ x y, A.Moves i (.mem 0 1 : G.TwoLevels.Aux 2) (num 0)
    (fun j => if j = 0 then x else y)
  good : A.Pass i (TOP2.Quotient.Code.good (m := 1) 0).body
  same : A.Pass i (TOP2.Quotient.Code.similar (m := 2) 0 1).body
  zero : A.Pass i (mirror (numeral (m := 1) 0 0).body)
  step : A.Pass i (mirror (successor (m := 2) 0 1).body)
  lang : A.Pass i (mirror (language (m := 2) 0 1).body)
  truth : A.Pass i (mirror (tarski (m := 4) 0 1 2 3).body)
  pair : A.Pass i (mirror (orderedPair (m := 3) 0 1 2).body)
  read : A.Pass i (mirror (entry (m := 3) 0 1 2).body)

namespace Gates
variable [IsPA M] (g : A.Gates i)

def inc (x : A.Tag i) : A.Tag (S i) := ⟨x.val,g.rise _ x.property⟩
def jump (x : A.Tag i) : A.Tag (S i) := ⟨A.h x.val,(g.low x.val).mp x.property⟩

theorem compareAt {p : B.Fm} (test : A.Pass i p) (θ : Nat → A.Tag i) :
    (LTF.B.Fm.Holds (A.rel i) θ p ↔ LTF.B.Fm.Holds (A.rel (S i)) (g.inc ∘ θ) p) ∧
    (LTF.B.Fm.Holds (A.rel (S i)) (g.inc ∘ θ) p ↔ LTF.B.Fm.Holds (A.rel (S i)) (g.jump ∘ θ) p) := by
  let d := span p
  let v : Fin (d+1) → M := fun j => (θ j.val).val
  have old (k : Nat) (hk : k ≤ d) : v (TOP2.Quotient.Compile.slot d k) = (θ k).val := by
    unfold v
    rw [atSlot hk]
  have forward (k : Nat) (hk : k ≤ d) :
      (A.h ∘ v) (TOP2.Quotient.Compile.slot d k) = ((g.jump ∘ θ) k).val :=
    congrArg A.h (old k hk)
  have left := A.readFinite i p (Nat.le_refl d) v θ old
  have right := A.readFinite (S i) p (Nat.le_refl d) v (g.inc ∘ θ) old
  have final := A.readFinite (S i) p (Nat.le_refl d) (A.h ∘ v) (g.jump ∘ θ) forward
  have k := A.inclusion i (finite d p) test.first test.compare v
    (fun j => (θ j.val).property)
  exact ⟨left.symm.trans (k.trans right),
    right.symm.trans (k.symm.trans ((A.atMove _ v (test.last v)).trans final))⟩

theorem sourceGood (x : A.Tag i) : W (A.rel i) x ↔ W (A.rel (S i)) (g.inc x) := by
  have w := (g.compareAt g.good (fun _ => x)).1
  rw [TOP2.Quotient.Code.holds_good,TOP2.Quotient.Code.holds_good] at w
  exact w

theorem moveGood (x : A.Tag i) :
    W (A.rel (S i)) (g.inc x) ↔ W (A.rel (S i)) (g.jump x) := by
  have w := (g.compareAt g.good (fun _ => x)).2
  rw [TOP2.Quotient.Code.holds_good,TOP2.Quotient.Code.holds_good] at w
  exact w

theorem moveSame (x y : A.Tag i) :
    Sim (A.rel (S i)) (g.inc x) (g.inc y) ↔ Sim (A.rel (S i)) (g.jump x) (g.jump y) := by
  have w := (g.compareAt g.same (fun k => if k = 0 then x else y)).2
  rw [TOP2.Quotient.Code.holds_similar,TOP2.Quotient.Code.holds_similar] at w
  exact w

variable (L : G.Level (A.rel (S i)))

def Acts (f : L.World → L.World) :=
  ∀ (x : A.Tag i) (a : W (A.rel (S i)) (g.inc x)),
    f (L.cls (g.inc x) a) = L.cls (g.jump x) ((g.moveGood x).mp a)

def Reached (X : L.World) :=
  ∃ x : A.Tag i, ∃ a : W (A.rel (S i)) (g.inc x), L.cls (g.inc x) a = X

theorem action : ∃ f, g.Acts L f := by
  classical
  have each (X : L.World) : ∃ Y : L.World, ∀ (x : A.Tag i)
      (a : W (A.rel (S i)) (g.inc x)), L.cls (g.inc x) a = X →
      Y = L.cls (g.jump x) ((g.moveGood x).mp a) := by
    by_cases h : g.Reached L X
    · obtain ⟨z,b,rfl⟩ := h
      exact ⟨L.cls (g.jump z) ((g.moveGood z).mp b),fun x a e =>
        (L.eq_cls.mpr ((g.moveSame x z).mp (L.eq_cls.mp e))).symm⟩
    · exact ⟨X,fun x a e => (h ⟨x,a,e⟩).elim⟩
  exact ⟨fun X => Classical.choose (each X),
    fun x a => Classical.choose_spec (each _) x a rfl⟩

theorem transfer {p : B.Fm} (test : A.Pass i (mirror p))
    {f : L.World → L.World} (move : g.Acts L f)
    (θ : Nat → L.World) (old : ∀ j, g.Reached L (θ j)) :
    LTF.B.Fm.Holds L.mem θ p ↔ LTF.B.Fm.Holds L.mem (f ∘ θ) p := by
  let u : Nat → A.Tag i := fun j => Classical.choose (old j)
  have name (j : Nat) : ∃ a, L.cls (g.inc (u j)) a = θ j := Classical.choose_spec (old j)
  have moved : Names L (g.jump ∘ u) (f ∘ θ) := by
    intro j
    obtain ⟨a,e⟩ := name j
    exact ⟨_,(move (u j) a).symm.trans (congrArg f e)⟩
  have names : Names L (g.inc ∘ u) θ := name
  exact (evaluate L names p).symm.trans
    ((g.compareAt test u).2.trans (evaluate L moved p))

theorem tests {f : L.World → L.World} (move : g.Acts L f) {Z : L.World}
    (old : ∀ X, L.mem X Z → g.Reached L X) :
    Staged.Tests L.mem Z f := by
  have useTest {p : B.Fm} (test : A.Pass i (mirror p)) :
      TOP2.TableShift.Carries L.mem Z f p :=
    fun θ inside => (g.transfer L test move θ (fun j => old _ (inside j))).mp
  refine ⟨⟨useTest g.zero,useTest g.step,useTest g.lang,useTest g.truth⟩,useTest g.pair,?_⟩
  intro s j x hs hj hx
  let θ (k : Nat) := if k = 0 then s else if k = 1 then j else x
  have all (k : Nat) : L.mem (θ k) Z := by
    unfold θ
    split
    · exact hs
    split <;> assumption
  have r := g.transfer L (p := (entry (m := 3) 0 1 2).body) g.read move θ
    (fun k => old _ (all k))
  rw [holds_entry,holds_entry] at r
  exact r

#print axioms compareAt
#print axioms action
#print axioms tests
end Gates
end LTF.TOP3.Offset.Family
