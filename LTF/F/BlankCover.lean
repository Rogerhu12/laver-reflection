import LTF.F.BlankPath

namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
variable {M : Type} [Ops M] [IsPA M]

/-- The same r, z, u and complete masks serve simultaneously at every
index. If the path stays empty, H5.extra is vacuous at its last list. -/
theorem blankBundle (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (t m : M) (hb : ρ 2 = pair t m)
    (negative : ¬ sat (ext (num 0) (ext m (ext t ρ))) LTF.Endpoint.block.selected)
    (stop : ∀ i r z u, noChild LTF.Endpoint.block (frame ρ i r z u t m))
    (i : M) : Bundle LTF.Endpoint.test ρ i := by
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
  have compat := blankCompatible (frame ρ i r z u t m) w field entries
    (stop i r z u) (fun h =>
      negative ((signAtEnd LTF.Endpoint.block ρ i r z u t m (num 0)).mp h)) no
  refine ⟨r,u,z,hf,?_⟩
  intro j _
  have h : sat (env ρ i r u z j) (groups trialGroup) := allJ (pair w (num 0)) j
  rw [groups,Group.test,sat_and,sat_and] at h
  change sat (env ρ i r u z j) (groups (linked LTF.Endpoint.extra LTF.Endpoint.block))
  rw [groups,Group.test,sat_and,sat_and,linked,sat_and]
  exact ⟨⟨h.1.1,blockTestAt _ ρ i r u z j t m hb compat,
    extraOfBlank ρ i r u z j w field ((entries _ _).mpr ⟨zero_lt_succ _,rfl⟩)⟩,h.2⟩

/-- No quantifier, hence no semantic obligation concerning children.
The remaining obstruction is exactly the fixed sign at the empty list. -/
theorem zeroBlock_iff (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (m : M) (hb : ρ 2 = pair (num 0) m) :
    (∀ i, Bundle LTF.Endpoint.test ρ i) ↔
    ¬ sat (ext (num 0) (ext m (ext (num 0) ρ))) LTF.Endpoint.block.selected := by
  constructor
  · intro h
    let i := S (add (ρ 2) (ρ 1))
    obtain ⟨r,z,u,_,top,_,last⟩ := terminalNegative LTF.Endpoint.extra LTF.Endpoint.block
      ρ i (num 0) m rfl hb (h i)
    rw [Block.top,sat_inst,atCount] at top
    apply last (num 0)
    rw [Block.last,atCount]
    exact top
  · intro h
    exact blankBundle ρ ctx _ _ hb h (fun _ _ _ _ k hk => (not_lt_zero k hk).elim)

def emptyHeader : Form 3 :=
  .ex (.eq (.var 3) (Triple.Component.cons (.num 0) (.var 0)))

theorem emptyCover_iff :
    Proof I.Schedule.bad (.imp emptyHeader (.all (.ex LTF.Endpoint.r.plan.schedule.batch.cover))) ↔
    Proof I.Schedule.bad (emptySign LTF.Endpoint.block) := by
  constructor
  · intro h
    apply completeCtx
    intro N o a ρ ctx
    have cov := soundCtx h ρ ctx
    rw [sat,emptyHeader,sat_ex] at cov
    rw [emptySign,sat]
    intro t
    rw [sat]
    intro m
    rw [sat]
    intro tag
    rw [sat]
    intro zero
    have ht : t = num 0 := zero
    subst t
    rw [sat,sat_inst]
    have hb : ρ 2 = pair (num 0) m := tag
    have out := cov ⟨m,hb⟩
    rw [sat] at out
    exact (zeroBlock_iff ρ ctx m hb).mp fun i =>
      (coverAt LTF.Endpoint.candidate LTF.Endpoint.test ρ i).mp (out i)
  · intro h
    apply completeCtx
    intro N o a ρ ctx
    have no := soundCtx h ρ ctx
    rw [emptySign,sat] at no
    rw [sat,emptyHeader,sat_ex]
    rintro ⟨m,hb⟩
    have h0 := no (num 0)
    rw [sat] at h0
    have neg := h0 m
    have out := neg hb rfl
    rw [sat,sat_inst] at out
    rw [sat]
    intro i
    exact (coverAt LTF.Endpoint.candidate LTF.Endpoint.test ρ i).mpr
      ((zeroBlock_iff ρ ctx m hb).mpr out i)

#check emptyCover_iff
#print axioms blankBundle
#print axioms zeroBlock_iff
#print axioms emptyCover_iff
end LTF.F.Live
