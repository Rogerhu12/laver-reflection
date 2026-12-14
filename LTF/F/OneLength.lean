import LTF.F.KeepPath
import LTF.F.OneBinder

/-! A single trial at the length used for readback suffices for all
lengths. Only the path is transported. The numerical list, histories,
trial, bound and masks are rebuilt for the requested length. -/
namespace LTF.F.Live.Names
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open LTF.G.UnitPA.Coded (sat_read)

variable {M : Type} [Ops M] [IsPA M]

def Fits (ρ : Fin 3 → M) (t m w : M) : Prop :=
  Gets w t (num 0) ∧ Gets w (num 0) (num 0) ∧ Retains ρ t m w ∧
    ¬ sat (ext (num 0) (ext m (ext t ρ))) LTF.Endpoint.block.selected

theorem pathOfBundle (ρ : Fin 3 → M) (t m : M) (hb : ρ 2 = pair t m)
    (bundle : Bundle LTF.Endpoint.test ρ (S (add (ρ 2) (ρ 1)))) :
    ∃ w, Fits ρ t m w := by
  let i := S (add (ρ 2) (ρ 1))
  have pos : lt (num 0) i := zero_lt_succ _
  obtain ⟨r,u,z,hf,allJ⟩ := bundle
  let σ := frame ρ i r z u t m
  have hu := loadAll LTF.Endpoint.test ρ i r u z allJ
  have compat : sat σ (Block.compatible LTF.Endpoint.block graphs) :=
    linkAt LTF.Endpoint.extra LTF.Endpoint.block _ u t m hu pos hb
  rw [Block.compatible,sat_and,sat_and] at compat
  have top := compat.1
  rw [Block.top,sat_inst,atCount] at top
  have path : sat (ext (num 0) (ext t σ)) LTF.Endpoint.block.path := top
  obtain ⟨w,hw⟩ := (sat_ex ..).mp path
  have field : Gets u (num 3) w := (sat_read ..).mp ((sat_and ..).mp hw).1
  have p := (pathAt σ w t (num 0) field).mp path
  have last : Gets w (num 0) (num 0) := by
    rcases zero_or_succ t with rfl | ⟨k,rfl⟩
    · exact p
    · have hk := zero_lt_succ k
      obtain ⟨_,_,hw'⟩ := p
      obtain ⟨e,he⟩ := get_of_drop hw' hk
      rcases H.zero_or_pair e with rfl | ⟨x,y,eq⟩
      · exact he
      · apply False.elim
        apply noHead ρ i r u z _ m w e x allJ pos hb hk field he
        rw [eq]
        exact gets_first _ _
  refine ⟨w,p,last,(keepAt ρ i r z u t m w field).mp compat.2.1,?_⟩
  intro sign
  have endAt := compat.2.2
  rw [sat] at endAt
  have atNil := endAt (num 0)
  rw [sat,Block.last,atCount,pathAt σ w _ _ field,sat_iff,sat_lift] at atNil
  exact loadedNegative LTF.Endpoint.test ρ i r u z t m rfl hf hb hu
    ((atNil last).mp ((signAtEnd LTF.Endpoint.block ρ i r z u t m (num 0)).mpr sign))

theorem bundleOfPath (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (t m w : M) (hb : ρ 2 = pair t m) (fit : Fits ρ t m w)
    (i : M) : Bundle LTF.Endpoint.test ρ i := by
  obtain ⟨top,last,keep,negative⟩ := fit
  obtain ⟨r,hf⟩ := failureAt ρ ctx i
  obtain ⟨z,B,p,q,t',m',b,_,_,neg,allJ⟩ :=
    arithmeticGroups ρ (ctx _ (.tail _ (.head _))) i r hf
  obtain ⟨et,em⟩ := pair_inj (b.symm.trans hb)
  subst t'
  subst m'
  let u := aux B p q w
  let σ := frame ρ i r z u t m
  have field : Gets u (num 3) w := fieldThree B p q w
  have no := noStamp ρ r i z t m u B p q ⟨pair w (num 0),rfl⟩ neg
  have compat : sat σ (Block.compatible LTF.Endpoint.block graphs) := by
    rw [Block.compatible,sat_and,sat_and]
    refine ⟨?_,(keepAt ρ i r z u t m w field).mpr keep,?_⟩
    · rw [Block.top,sat_inst,atCount,pathAt σ w _ _ field]
      exact top
    · rw [sat]
      intro e
      rw [sat,Block.last,atCount,pathAt σ w _ _ field,sat_iff,sat_lift]
      intro he
      have eq := gets_unique he last
      subst e
      rw [signAtEnd LTF.Endpoint.block ρ i r z u t m (num 0)]
      exact ⟨fun h => (negative h).elim,fun h => (no h).elim⟩
  refine ⟨r,u,z,hf,?_⟩
  intro j _
  have h : sat (env ρ i r u z j) (groups trialGroup) := allJ (pair w (num 0)) j
  rw [groups,Group.test,sat_and,sat_and] at h
  change sat (env ρ i r u z j) (groups (linked LTF.Endpoint.extra LTF.Endpoint.block))
  rw [groups,Group.test,sat_and,sat_and,linked,sat_and]
  exact ⟨⟨h.1.1,blockTestAt _ ρ i r u z j t m hb compat,
    extraOfBlank ρ i r u z j w field last⟩,h.2⟩

def once : Form 3 :=
  (Form.ex LTF.Endpoint.r.plan.schedule.batch.cover).inst
    (Laver.Arith.next (.add (.var 2) (.var 1)))

theorem onceAt (ρ : Fin 3 → M) :
    sat ρ once ↔ Bundle LTF.Endpoint.test ρ (S (add (ρ 2) (ρ 1))) := by
  rw [once,sat_inst]
  exact coverAt LTF.Endpoint.candidate LTF.Endpoint.test ρ _

theorem missed_iff_once :
    Proof I.Schedule.bad
      (Stages.missed (offer LTF.Endpoint.test) (run LTF.Endpoint.test) LTF.Endpoint.r.plan.test) ↔
    Proof I.Schedule.bad once := by
  constructor
  · intro h
    exact (linkedMissed_iff.mp h).spec (Laver.Arith.next (.add (.var 2) (.var 1)))
  · intro h
    apply noMiss LTF.Endpoint.test
    intro N o a ρ ctx
    have acc : sat ρ I.datum.accepted := ctx _ (.tail _ (.head _))
    have shape : sat ρ (A.Outer.shape (.var 2) (.var 1)) := ((sat_and ..).mp acc).1
    obtain ⟨_,_,f⟩ := (sat_shape ..).mp shape
    obtain ⟨t,_,m,_,tag,_⟩ := Grammar.formed_iff.mp f
    obtain ⟨w,fit⟩ := pathOfBundle ρ t m tag ((onceAt ρ).mp (soundCtx h ρ ctx))
    exact bundleOfPath ρ ctx t m w tag fit

#check missed_iff_once
#print axioms missed_iff_once
end LTF.F.Live.Names
