import LTF.RULES.LivePadding

/-! Literal Boolean forcing follows the exact padding images.
For a lower-degree family, pullFamily supplies the irrelevant source
bits.  The persistent target obtained by LivePadding then gives actual
mask certificates at every challenge, so this use of forcing is
nonvacuous. -/
namespace LTF.RULES.PaddingForces
open LTF.A.Model LTF.H6
open Choice (Next chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s j z q r c e f n t bound : M} {P : Prop}

theorem compatible
    (left : KeyPadding.Image (KeyPadding.Eligible h) p j z q)
    (right : KeyPadding.Image (KeyPadding.Eligible h) s j z r)
    (formed : ∀ a, mark p a e ∨ mark s a e → WF a)
    (admitted : Assignment.Admissible (names h) e) (next : Next e j z f)
    (target : Free.Compatible q r n f t) : Free.Compatible p s n e t := by
  refine ⟨target.1,?_⟩
  intro a low
  exact ⟨fun hit => (target.2 a low).1
      ((left a f).mpr ⟨e,hit,⟨formed a (.inl hit),admitted⟩,next⟩),
    fun hit => (target.2 a low).2
      ((right a f).mpr ⟨e,hit,⟨formed a (.inr hit),admitted⟩,next⟩)⟩

theorem forces
    (left : KeyPadding.Image (KeyPadding.Eligible h) p j z q)
    (right : KeyPadding.Image (KeyPadding.Eligible h) s j z r)
    (formed : ∀ a, mark p a e ∨ mark s a e → WF a)
    (admitted : Assignment.Admissible (names h) e) (next : Next e j z f)
    (source : Free.Forces p s c e P) : Free.Forces q r c f P :=
  fun t target => source t (compatible left right formed admitted next target)

private theorem identityDefined : Definable₂ (fun a d : M => a = d) := by
  unfold Definable₂
  exact dp_eq (dt_var 0) (dt_var 1)

private def identityMap : CodeMap.Morphism (fun a d : M => a = d) where
  total a := ⟨a,rfl⟩
  unique left right := left.symm.trans right
  negative h := ⟨_,h.symm,rfl⟩
  implication h := ⟨_,_,h.symm,rfl,rfl⟩

/-- The original support can contain other codes and other degrees.
Only the actual lower family is copied to the target. -/
theorem ranked
    (live : Stable.Live (names h) (chart selector) p s)
    (left : RankPadding.Image h p bound j z q)
    (right : RankPadding.Image h s bound j z r)
    (member : RankSlice.Family bound c)
    (admitted : Assignment.Admissible (names h) e) (next : Next e j z f)
    (source : Free.Forces p s c e P) : Free.Forces q r c f P := by
  intro t target
  obtain ⟨w,original,reads⟩ := CodeMap.pullFamily
    (R := fun a d : M => a = d)
    identityDefined (RankSlice.familyDefined bound) identityMap
    (fun _ family => family.negative) (fun _ _ family => family.implication)
    (fun _ hit => live.leaf hit)
    (fun _ _ yes no => live.separate yes no)
    (fun _ _ low _ eq => eq ▸ low) target.1
    (fun a d low family _ eq => by
      subst d
      exact ⟨fun hit => (target.2 a low).1
          ((left a f).mpr ⟨e,hit,family,admitted,next⟩),
        fun hit => (target.2 a low).2
          ((right a f).mpr ⟨e,hit,family,admitted,next⟩)⟩)
  exact (reads c c (lt_succ_self c) member rfl).symm.trans (source w original)

/-- The transferred forcing is witnessed by an actual lower-family
mask at each challenge. No claim that the image itself is a mask
is required. -/
theorem certificate
    (live : Stable.Live (names h) (chart selector) p s)
    (left : RankPadding.Image h p bound j z q)
    (right : RankPadding.Image h s bound j z r)
    (target : RankPersistent.RankedLive (names h) (chart selector) bound q r)
    (member : RankSlice.Family bound c)
    (admitted : Assignment.Admissible (names h) e) (next : Next e j z f)
    (source : Free.Forces p s c e P) (b : M) :
    ∃ u v, Free.Mask (names h) (chart selector) b u v ∧
      Free.Includes q r u v ∧ RankPersistent.Closed bound u v ∧
      Free.Forces u v c f P := by
  obtain ⟨u,v,mask,keep,family⟩ := target b
  exact ⟨u,v,mask,keep,family,
    (ranked live left right member admitted next source).mono keep⟩

#print axioms compatible
#print axioms forces
#print axioms ranked
#print axioms certificate
end LTF.RULES.PaddingForces
