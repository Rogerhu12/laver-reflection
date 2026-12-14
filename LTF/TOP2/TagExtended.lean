import LTF.TOP2.TagInput
import LTF.TOP2.LanguageDiagonal

/-!
# The extension matrix also sees the two range masks

On a singleton, adjoining the pair of its unique element with
itself gives exactly the trimmed diagonal. This uses the added
pair directly, without any equivalence laws for similarity.
-/
namespace LTF.TOP2.TagExtended
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path)
open LTF.TOP2.Intersections (code)

theorem singleton {α : Type} {r : α → α → Prop}
    (more : TagBisim.ExtensionCut r) (t u : α) (one : G.Double r u u t) :
    G.Slice r (G.Scan r (G.Trim r t Eq)) := by
  have only (x : α) (h : r x t) : x = u := ((one x).mp h).elim id id
  have eq : G.Trim r t Eq = G.Trim r t (G.Extra r u u) := by
    funext x y
    apply propext
    constructor
    · rintro ⟨xt,yt,_⟩
      exact ⟨xt,yt,.inr ⟨only x xt,only y yt⟩⟩
    · rintro ⟨xt,yt,_⟩
      exact ⟨xt,yt,(only x xt).trans (only y yt).symm⟩
  rw [eq]
  exact more t u u

variable (f P : Form 10) {M : Type} [Ops M] [IsPA M] (ρ : Fin 8 → M)
  (tr : sat ρ trial5.lift.lift.lift) (p : M) (hp : sat (ext p ρ) (first path))
  (blind : ∀ m t b r s i : M,
    sat (ext (code m t b r) (ext i ρ)) P ↔ sat (ext (code m t b s) (ext i ρ)) P)

include tr hp blind in
theorem noExtension : ¬ TagBisim.ExtensionCut (TagLevel.relation f P ρ) := by
  intro more
  have pos := TagRecord.pathPositive ρ tr p ((G.UnitPA.first_spec path ρ p).mp hp).1
  obtain ⟨m,b,d,distinguish⟩ :=
    Diagonal.requiredOfSingleton f P ρ p hp pos tr (singleton more)
  obtain ⟨r,s,i,_,_,_,_,diff⟩ := distinguish d
  exact diff (blind m _ b r s i)

include tr hp blind in
theorem noSeven : ¬ TagInput.Seven (TagLevel.relation f P ρ) :=
  fun tests => noExtension f P ρ tr p hp blind (TagInput.extensionOf tests)

#print axioms singleton
#print axioms noExtension
#print axioms noSeven
end LTF.TOP2.TagExtended
