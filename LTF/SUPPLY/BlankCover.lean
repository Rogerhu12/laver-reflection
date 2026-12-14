import LTF.SUPPLY.BlankPath

/-! Construct the masks, numeral list and empty-name path together on
the failing trial selected for the requested prefix. -/
namespace LTF.SUPPLY.Blank
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open LTF.F.Live

variable {M : Type} [Ops M] [IsPA M]

theorem bundle (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (t m : M) (hb : ρ 2 = pair t m)
    (negative : ¬ sat (ext (num 0) (ext m (ext t ρ))) H6.block.selected)
    (stop : ∀ i r z u, noChild H6.block (frame ρ i r z u t m))
    (i : M) : Bundle H6.test ρ i := by
  obtain ⟨r,hf⟩ := failureAt ρ ctx i
  obtain ⟨z,B,p,q,t',m',b,_,_,neg,allJ⟩ :=
    arithmeticGroups ρ (ctx _ (.tail _ (.head _))) i r hf
  obtain ⟨et,em⟩ := pair_inj (b.symm.trans hb)
  subst t'
  subst m'
  obtain ⟨w,entries⟩ := blankPath (S t)
  let u := aux B p q w
  have field : Gets u (num 3) w := fieldThree B p q w
  have no := noStamp ρ r i z t m u B p q ⟨pair w (num 0),rfl⟩ neg
  have compat := compatible H6.block rfl (frame ρ i r z u t m) w field entries
    (stop i r z u) (fun h =>
      negative ((signAtEnd H6.block ρ i r z u t m (num 0)).mp h)) no
  refine ⟨r,u,z,hf,?_⟩
  intro j _
  have h : sat (env ρ i r u z j) (groups trialGroup) := allJ (pair w (num 0)) j
  rw [groups,Group.test,sat_and,sat_and] at h
  change sat (env ρ i r u z j) (groups (linked H6.extra H6.block))
  rw [groups,Group.test,sat_and,sat_and,linked,sat_and]
  exact ⟨⟨h.1.1,blockTestAt _ ρ i r u z j t m hb compat,
    extraOfBlank ρ i r u z j w field ((entries _ _).mpr ⟨zero_lt_succ _,rfl⟩)⟩,h.2⟩

/-- Both premises concern the accepted input before any prefix,
trial, mask, assignment list or path is selected. -/
theorem coverOfBlank
    (neg : Proof I.Schedule.bad (emptySign H6.block))
    (stop : Proof I.Schedule.bad (noOpening H6.block)) :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) := by
  apply completeCtx
  intro N o a ρ ctx
  have acc : sat ρ I.datum.accepted := ctx _ (.tail _ (.head _))
  have shape : sat ρ (A.Outer.shape (.var 2) (.var 1)) := ((sat_and ..).mp acc).1
  obtain ⟨_,_,h⟩ := (sat_shape ..).mp shape
  obtain ⟨t,_,m,_,tag,_⟩ := Grammar.formed_iff.mp h
  rw [sat]
  intro i
  exact (coverAt H6.candidate H6.test ρ i).mpr
    (bundle ρ ctx t m tag (negativeOfEmptySign ρ ctx t m tag neg)
      (stopOfNoOpening ρ ctx t m tag stop) i)

#check coverOfBlank
#print axioms bundle
#print axioms coverOfBlank
end LTF.SUPPLY.Blank
