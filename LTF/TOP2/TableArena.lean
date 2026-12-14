import LTF.TOP2.TableShift
import LTF.TOP2.QuotientTransfer

/-!
# The four ambient table tests on adjacent arena cuts

The ambient relation is membership in the upper quotient. Parameters
in the boundary of the inclusion have old representatives. We compare
the inclusion and the raw shift on precisely those representatives.
The cut number k here is an external index of G.Arena. The width of
a formula or table in either quotient is an arbitrary object.
-/
namespace LTF.TOP2
namespace TableArena
open LTF.B.ZFHelpers (span)
open LTF.TOP2.Quotient.Compile (slot atSlot finite correct)
variable {α τ : Type} (A : G.Arena α τ) (k : Nat)

/-- The shifted label lies in the next cut by the raw low test. -/
def push (x : A.Tag k) : A.Tag (k+1) :=
  ⟨A.h x.val,by
    obtain ⟨a,_⟩ := A.truth
    have low := A.shift (.low 0 (0 : Fin 1)) k a (fun _ => x.val)
    exact low.mp x.property⟩

theorem shifted : Quotient.Preserves (A.rel k) (A.rel (k+1)) (push A k) := by
  intro p θ
  let d := span p
  let v : Fin (d+1) → α := fun j => (θ j.val).val
  have agree (i : Nat) (hi : i ≤ d) : v (slot d i) = (θ i).val := by
    unfold v
    rw [atSlot hi]
  have moved (i : Nat) (hi : i ≤ d) :
      (A.h ∘ v) (slot d i) = ((push A k ∘ θ) i).val :=
    congrArg A.h (agree i hi)
  obtain ⟨a,_⟩ := A.truth
  exact (correct A p (Nat.le_refl d) v θ agree).symm.trans
    ((G.TwoLevels.shift A.source a k v (finite d p)).trans
      (correct A p (Nat.le_refl d) (A.h ∘ v) (push A k ∘ θ) moved))

variable {L : G.Level (A.rel k)} {M : G.Level (A.rel (k+1))}
    (adj : G.Adj L M (A.up k)) {W : M.World}

/-- The action on the inclusion of a lower class is read on its
actual shifted raw label. This condition contains no formula tests. -/
def Represents (inclusion : G.Adj L M (A.up k)) (h : M.World → M.World) :=
  ∀ x : A.Tag k, ∀ hx : G.W (A.rel k) x,
    ∃ y : A.Tag (k+1), ∃ hy : G.W (A.rel (k+1)) y,
      y.val = A.h x.val ∧ h (inclusion.inc (L.cls x hx)) = M.cls y hy

theorem tests {h : M.World → M.World} (range : adj.RangeSet W)
    (action : Represents A k adj h) : TableShift.Tests M.mem W h := by
  let J := Quotient.makeLift L M (shifted A k)
  have onOld (X : L.World) : h (adj.inc X) = J.map X := by
    obtain ⟨x,hx,rfl⟩ := L.rep X
    obtain ⟨y,hy,e,eq⟩ := action x hx
    have same : y = push A k x := Subtype.ext e
    subst y
    exact eq.trans (J.map_cls x hx).symm
  have carry (p : B.Fm) : TableShift.Carries M.mem W h p := by
    intro θ inside entry
    have old (i : Nat) := (range (θ i)).mp (inside i)
    let σ : Nat → L.World := fun i => Classical.choose (old i)
    have inc : adj.inc ∘ σ = θ := funext fun i => Classical.choose_spec (old i)
    have move : J.map ∘ σ = h ∘ θ := by
      funext i
      exact (onOld (σ i)).symm.trans (congrArg h (congrFun inc i))
    have src := Quotient.inclusion A k adj p σ
    have tgt := Quotient.liftPreserves J (shifted A k) p σ
    rw [inc] at src
    rw [move] at tgt
    exact tgt.mp (src.mpr entry)
  exact ⟨carry _,carry _,carry _,carry _⟩

/-- Extend the raw action to an ambient function for the four tests.
Only the values on W are constrained. The image of any chosen V in W
must still be identified by the hierarchy argument. -/
theorem existsTests (range : adj.RangeSet W) :
    ∃ h, Represents A k adj h ∧ TableShift.Tests M.mem W h := by
  let J := Quotient.makeLift L M (shifted A k)
  have chooseAt (Y : M.World) : ∃ Z, ∀ X, adj.inc X = Y → Z = J.map X := by
    by_cases inside : M.mem Y W
    · obtain ⟨X,eq⟩ := (range Y).mp inside
      exact ⟨J.map X,fun U e => congrArg J.map (adj.toLift.inj (eq.trans e.symm))⟩
    · exact ⟨Y,fun X e => (inside ((range Y).mpr ⟨X,e⟩)).elim⟩
  let h := fun Y => Classical.choose (chooseAt Y)
  have action : Represents A k adj h := by
    intro x hx
    exact ⟨push A k x,(J.good x).mp hx,rfl,
      (Classical.choose_spec (chooseAt (adj.inc (L.cls x hx))) (L.cls x hx) rfl).trans
        (J.map_cls x hx)⟩
  exact ⟨h,action,tests A k adj range action⟩

#print axioms tests
#print axioms existsTests
end TableArena
end LTF.TOP2
