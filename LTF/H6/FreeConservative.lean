import LTF.H6.FreeAtoms

/-!
# Agreement with the old reading on the internally Boolean fragment

Every decided instance has exactly its old truth value. The theorem
also covers arbitrary quantified instances admitting signed diagrams
at all challenges. The Boolean specialization uses a formation mask
inside PA, with no fixed bound on the depth or indices.
-/
namespace LTF.H6.Free
open Laver.Arith LTF.A.Model
open Choice (Choices chart negativeT)
open Diagonal (Lookup atom)
open BoolSigns (Boolean booleanF sat_boolean decideBoolean)
variable {M : Type} [Ops M] [IsPA M] {D : M → Prop} {W : Choices M}
variable {c e i j : M} {n : Nat}

theorem positiveEq :
    Positive D W (atom 0 i j) e ↔ ∀ x y, Lookup e i x → Lookup e j y → x = y :=
  ⟨fun h _ _ hx hy => (equality hx hy).1.mp h,fun k => ofChoice (Choice.positiveEq.mpr k)⟩

theorem positiveMem :
    Positive D W (atom 1 i j) e ↔ ∀ x y, Lookup e i x → Lookup e j y → Names.mem x y :=
  ⟨fun h _ _ hx hy => (membership hx hy).1.mp h,fun k => ofChoice (Choice.positiveMem.mpr k)⟩

theorem decided (g : BoolSigns.Decided D W e c) :
    (Positive D W c e ↔ Choice.Positive D W c e) ∧
    (Negative D W c e ↔ Choice.Negative D W c e) := by
  refine ⟨⟨?_,ofChoice⟩,⟨?_,ofNegative⟩⟩
  · exact fun k => g.resolve_right (fun m => exclude k (ofNegative m))
  · exact fun k => g.resolve_left (fun m => exclude (ofChoice m) k)

theorem visited (f : ∀ k, ∃ p s, mark p c e ∧ Choice.Mask D W k p s) :
    (Positive D W c e ↔ Choice.Positive D W c e) ∧
    (Negative D W c e ↔ Choice.Negative D W c e) :=
  decided (BoolSigns.ofVisits f)

theorem boolean (w : Form 4) (h e c : M) (f : Boolean c) :
    (Positive (Tower.names h) (chart w) c e ↔ Choice.Positive (Tower.names h) (chart w) c e) ∧
    (Negative (Tower.names h) (chart w) c e ↔ Choice.Negative (Tower.names h) (chart w) c e) :=
  decided (decideBoolean w h e c f)

theorem booleanPA (w : Form 4) (h c e : Term n) :
    Proof [] (.imp (booleanF c)
      (.and (.iff (positiveF w h c e) (Choice.positiveF w h c e))
        (.iff (negF w h c e) (Choice.positiveF w h (negativeT c) e)))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [sat,sat_boolean,sat_and,sat_iff,sat_positive,sat_neg,Choice.sat_positive,
    Choice.val_negative]
  intro f
  have a := boolean w (val ρ h) (val ρ e) (val ρ c) f
  exact ⟨a.1,a.2.trans Choice.negIff.symm⟩

theorem booleanValidPA (w : Form 4) (h c : Term n) :
    Proof [] (.imp (booleanF c) (.iff (validF w h c) (Choice.validF w h c))) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,sat_boolean,sat_iff,sat_valid,Choice.sat_valid]
  intro f
  refine ⟨?_,ofValid⟩
  exact fun k v hv => (boolean w (val ρ h) v _ f).1.mp (k v hv)

#print axioms visited
#print axioms booleanPA
#print axioms booleanValidPA
end LTF.H6.Free
