import LTF.HUGE.Collapse.Skolem
import LTF.HUGE.Collapse.Power
import LTF.HUGE.Collapse.Mostowski

/-! At almost every coordinate the set-coded hull simultaneously
reflects distinctness, records ranks and realizes every bounded trace. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {L M g l : X}

structure Geometry (r : X → X → Prop) (t x M : X) : Prop where
  Z : Kit r
  top : Ordinal r t
  sub : Sub r x t
  carrier : Sub r M (Z.B.stage t)
  ext : ExtensionalOn r M
  points : ∀ i, r i t → (r i x ↔ r i M)
  ranks : ∀ z, r z M → r (Z.B.rank z) x
  copy : ∀ i, r i x → ∀ A, Sub r A (Z.B.stage i) →
    ∃ B, r B M ∧ Sub r B (Z.B.stage i) ∧ ∀ z, r z M → (r z A ↔ r z B)

theorem geometry (S : Seed r I U k t) (C : Catalogue r t L) :
    Large r U (fun x => ∃ M, (∀ z, r z M ↔ Hull r L x z) ∧ Geometry r t x M) := by
  have g := (distinct S C).both (ordinalTrace S C) S.F
  have h := (rankTrace S C).both (allPowers S C) S.F
  apply (g.both h S.F).cut S.F
  rintro x m ⟨⟨d,o⟩,a,p⟩
  obtain ⟨M,j⟩ := C.hullSet (S.sub m)
  refine ⟨M,j,C.Z,C.lim.1,S.sub m,fun z u => C.sub (S.sub m) ((j z).mp u),?_,?_,?_,?_⟩
  · intro y u z v e
    exact d y ((j y).mp u) z ((j z).mp v) (fun i h => e i ((j i).mpr h))
  · exact fun i l => (o i l).trans (j i).symm
  · exact fun z u => a z ((j z).mp u)
  intro i l A u
  obtain ⟨B,q,v,w⟩ := p i l A u
  exact ⟨B,(j B).mpr q,v,fun z e => w z ((j z).mp e)⟩

namespace Geometry
variable (H : Geometry r t x M)
include H

theorem collapse : ∃ f, Mostowski r M f :=
  H.Z.mostowski H.carrier (H.Z.B.stageClosed H.top) H.ext

theorem member (a : r i x) : r i M := (H.points i (H.sub i a)).mp a

theorem ordinals (C : Mostowski r M f) (E : Curve r x t l g) :
    ∀ i, r i l → ∀ y, Reads r g i y → Reads r f y i := by
  let P := fun i => ∀ y, Reads r g i y → Reads r f y i
  have p : D1 r P := by
    intro Γ sc i v
    unfold P
    apply TypedPure.all
    exact .imp (.reads (par g) (.wk v) .top) (.reads (par f) .top (.wk v))
  apply H.Z.inductionOn l p
  intro i il ih y gy
  obtain ⟨yx,yt⟩ := E.out i il y gy
  have ym := H.member yx
  have D := E.lower il gy
  obtain ⟨v,fv,_⟩ := C.total y ym
  have eq : v = i := by
    apply H.Z.ext
    intro z
    rw [C.law y ym v fv z]
    constructor
    · rintro ⟨w,wy,wm,fw⟩
      have wx := (H.points w (H.top.1 y yt w wy)).mpr wm
      obtain ⟨j,ji,gj⟩ := D.onto w wx wy
      have e := C.same wm (ih j ji (E.dom.1 i il j ji) w gj) fw
      exact e ▸ ji
    intro zi
    obtain ⟨w,gw,_⟩ := D.total z zi
    obtain ⟨wx,wy⟩ := D.out z zi w gw
    exact ⟨w,wy,H.member wx,ih z zi (E.dom.1 i il z zi) w gw⟩
  exact eq ▸ fv

end Geometry
#print axioms geometry
#print axioms Geometry.ordinals
end LTF.HUGE.Standard.Collapse
