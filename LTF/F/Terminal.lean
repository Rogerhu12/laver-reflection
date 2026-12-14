import LTF.F.TrialVisits
import LTF.F.FixedVisits

/-! At the length used by the endpoint the path must have a
negative terminal sign. This conclusion uses no semantic line rules. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode

variable {M : Type} [Ops M] [IsPA M]

theorem loadAll (test : Form 8) (ρ : Fin 3 → M) (i r u z : M)
    (g : ∀ j, lt j i → sat (env ρ i r u z j) (groups test)) :
    Loaded (groups test) (ext z (ext r (ext i ρ))) u := by
  rw [Loaded,sat_sub]
  have e : (fun j => val (ext u (ext z (ext r (ext i ρ)))) (Valuation.exchange 5 j)) =
      ext z (ext u (ext r (ext i ρ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e,Valuation.passes,sat]
  intro j
  rw [sat]
  exact g j

theorem loadedNegative (test : Form 8) (ρ : Fin 3 → M) (i r u z t m : M)
    (len : i = S (add (ρ 2) (ρ 1))) (hf : sat (ext r (ext i ρ)) failed)
    (hb : ρ 2 = pair t m) (hu : Loaded (groups test) (ext z (ext r (ext i ρ))) u) :
    ¬ sat (ext m (ext t (ext u (ext z (ext r (ext i ρ)))))) (Block.stamp graphs) := by
  let σ := ext z (ext r (ext i ρ))
  have pos : lt (num 0) i := by rw [len]; exact zero_lt_succ _
  obtain ⟨B,p,q,t',m',mask,b,hc,hz,seen,ok⟩ := profile test σ u hu pos
  have e : pair t' m' = pair t m := b.symm.trans hb
  obtain ⟨e₁,e₂⟩ := pair_inj e
  subst t'
  subst m'
  intro st
  have yes := bitAt σ u t m B p q mask st
  have ev : sat σ (Cells.evidence graphs) := by
    simp only [Cells.evidence,sat_ex,sat_and,signAt,sat,Paths.get,sat_sub,tableAt,val]
    exact ⟨B,p,q,t,m,hb,hc,hz,seen,yes,ok⟩
  have obs : sat σ observations := by
    rw [observations,Packet.reads,sat_and,sat_and,historiesAt]
    exact ⟨ev,historyOf test σ u hu len,labelsOf test σ u hu len⟩
  have h := sound (Proof.intro (Proof.intro readSame)) σ
  rw [sat,sat] at h
  have tr : sat σ I.datum.trial.lift := by
    change sat (ext z (ext r (ext i ρ))) I.datum.trial.lift
    rw [sat_lift]
    exact ((sat_and ..).mp hf).1
  have miss : sat (ext r (ext i ρ)) (.neg I.datum.hit) := ((sat_and ..).mp hf).2
  rw [sat,Triple.hit,sat_ex] at miss
  exact miss ⟨z,h tr obs⟩

def frame (ρ : Fin 3 → M) (i r z u t m : M) :=
  ext m (ext t (ext u (ext z (ext r (ext i ρ)))))

theorem signAtEnd (D : Block.Data) (ρ : Fin 3 → M) (i r z u t m e : M) :
    sat (ext e (frame ρ i r z u t m)) (Block.sign D) ↔
      sat (ext e (ext m (ext t ρ))) D.selected := by
  rw [Block.sign,sat_sub]
  have f : (fun j => val (ext e (frame ρ i r z u t m)) (Block.fields.up j)) =
      ext e (ext m (ext t ρ)) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [f]

theorem atCount (path : Form 11) (σ : Fin 9 → M) (k : Term 9) (e : M) :
    sat (ext e σ) (Block.atCount path k) ↔ sat (ext e (ext (val σ k) σ)) path := by
  rw [Block.atCount,sat_sub]
  have f : (fun j => val (ext e σ) ((Sub.plug k).up j)) = ext e (ext (val σ k) σ) := by
    apply coordinate
    · rfl
    apply coordinate
    · exact val_lift ..
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [f]

theorem terminalNegative (test : Form 8) (D : Block.Data) (ρ : Fin 3 → M)
    (i t m : M) (len : i = S (add (ρ 2) (ρ 1))) (hb : ρ 2 = pair t m)
    (bundle : Bundle (linked test D) ρ i) :
    ∃ r z u, sat (ext r (ext i ρ)) failed ∧
      sat (frame ρ i r z u t m) (Block.top D.path) ∧
      sat (frame ρ i r z u t m) (Chase.keep (Block.body D) D.path (Block.domain D)) ∧
      ∀ e, sat (ext e (frame ρ i r z u t m)) (Block.last D.path) →
        ¬ sat (ext e (ext m (ext t ρ))) D.selected := by
  obtain ⟨r,u,z,hf,g⟩ := bundle
  have hu := loadAll (linked test D) ρ i r u z g
  have pos : lt (num 0) i := by rw [len]; exact zero_lt_succ _
  have compat := linkAt test D (ext z (ext r (ext i ρ))) u t m hu pos hb
  have no := loadedNegative (linked test D) ρ i r u z t m len hf hb hu
  rw [Block.compatible,sat_and,sat_and] at compat
  refine ⟨r,z,u,hf,compat.1,compat.2.1,?_⟩
  intro e he h
  have a := compat.2.2
  rw [sat] at a
  have b := a e
  rw [sat,sat_iff,sat_lift] at b
  exact no ((b he).mp ((signAtEnd D ρ i r z u t m e).mpr h))

/-- Slots m,t,d,a,b. This is a test of the actual block data
without a realization, mask or trial in the conclusion. -/
def emptySign (D : Block.Data) : Form 3 :=
  .all (.all (.imp (.eq (.var 4) (Triple.Component.cons (.var 1) (.var 0)))
    (.imp (.eq (.var 1) (.num 0)) (.neg (D.selected.inst (.num 0))))))

theorem emptyNecessary (item : Form 5) (test : Form 8) (D : Block.Data)
    (h : Proof I.Schedule.bad
      (.all (.ex (groupPlan item (linked test D)).schedule.batch.cover))) :
    Proof I.Schedule.bad (emptySign D) := by
  apply completeCtx
  intro N o a ρ ctx
  rw [emptySign,sat]
  intro t
  rw [sat]
  intro m
  rw [sat]
  intro hb
  rw [sat]
  intro zero
  have ht : t = num 0 := zero
  subst t
  rw [sat,sat_inst]
  let i := S (add (ρ 2) (ρ 1))
  have allI := soundCtx h ρ ctx
  rw [sat] at allI
  obtain ⟨r,z,u,_,top,_,last⟩ := terminalNegative test D ρ i (num 0) m rfl hb
    ((coverAt item (linked test D) ρ i).mp (allI i))
  rw [Block.top,sat_inst,atCount] at top
  apply last (num 0)
  rw [Block.last,atCount]
  exact top

theorem fixedEmptyNecessary
    (h : Proof I.Schedule.bad (.all (.ex LTF.Endpoint.r.plan.schedule.batch.cover))) :
    Proof I.Schedule.bad (emptySign LTF.Endpoint.block) :=
  emptyNecessary LTF.Endpoint.candidate LTF.Endpoint.extra LTF.Endpoint.block h

#check fixedEmptyNecessary
#print axioms terminalNegative
#print axioms fixedEmptyNecessary
end LTF.F.Live
