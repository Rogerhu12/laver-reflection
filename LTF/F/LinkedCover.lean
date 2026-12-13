import LTF.F.ResidualLength

/-! A sufficient condition for the empty path construction at H5.
The two arithmetic sequents contain only the input and the block data.
They are not assumed to follow from the schedule. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint.Decode

/-- Under x,v,e,k,m,t,d,a,b, exclude a successful opening from the
empty list with exactly one binder removed. This stronger sufficient
condition does not require a choice of trial, assignment, mask or path. -/
def noOpening (D : Block.Data) : Form 3 :=
  .all (.all (.imp (.eq (.var 4) (Triple.Component.cons (.var 1) (.var 0)))
    (.all (.imp (.eq (.var 2) (Laver.Arith.next (.var 0)))
      (.all (.imp (.eq (.var 0) (.num 0))
        (.all (.all (.imp (.eq (.var 1) (Triple.Component.cons (.var 0) (.var 2)))
          (.imp D.number (.neg ((Chase.childAt D.continuation).lift))))))))))))

theorem openAt {M : Type} [Ops M] (D : Block.Data) (ρ : Fin 3 → M) (t m k v x : M)
    (no : sat ρ (noOpening D)) (tag : ρ 2 = pair t m) (ht : t = S k)
    (eq : v = pair x (num 0))
    (numX : sat (ext x (ext v (ext (num 0) (ext k (ext m (ext t ρ)))))) D.number) :
    ¬ sat (ext v (ext k (ext m (ext t ρ)))) D.continuation := by
  rw [noOpening,sat] at no
  have u := no t
  rw [sat] at u
  have a := u m
  rw [sat] at a
  have b := a tag
  rw [sat] at b
  have c := b k
  rw [sat] at c
  have d := c ht
  rw [sat] at d
  have g := d (num 0)
  rw [sat] at g
  have h := g rfl
  rw [sat] at h
  have j := h v
  rw [sat] at j
  have l := j x
  rw [sat,sat,sat,sat_lift] at l
  have out := l eq numX
  rw [Chase.childAt,sat_sub] at out
  have f : (fun j => val (ext v (ext (num 0) (ext k (ext m (ext t ρ)))))
      ((Sub.shift 6).up j)) = ext v (ext k (ext m (ext t ρ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [f] at out
  exact out

theorem linkedMissedOfBlank
    (neg : Proof I.Schedule.bad (emptySign LTF.Endpoint.block))
    (stop : Proof I.Schedule.bad (noOpening LTF.Endpoint.block)) :
    Proof I.Schedule.bad
      (Stages.missed (offer LTF.Endpoint.test) (run LTF.Endpoint.test) LTF.Endpoint.r.plan.test) := by
  apply noMiss LTF.Endpoint.test
  intro N o a ρ ctx
  have acc : sat ρ I.datum.accepted := ctx _ (.tail _ (.head _))
  have shape : sat ρ (A.Outer.shape (.var 2) (.var 1)) := ((sat_and ..).mp acc).1
  obtain ⟨_,_,h⟩ := (sat_shape ..).mp shape
  obtain ⟨t,_,m,_,tag,_⟩ := Grammar.formed_iff.mp h
  refine blankBundle ρ ctx t m tag ?_ ?_
  · intro yes
    have ht := nilLength (signLength ρ ctx m t (num 0) yes)
    have q := soundCtx neg ρ ctx
    rw [emptySign,sat] at q
    have b := q t
    rw [sat] at b
    have c := b m
    rw [sat,sat,sat,sat_inst] at c
    exact c tag ht yes
  · intro i r z u k _ v hv
    obtain ⟨ht,x,e,n,body⟩ := chosenChild ρ ctx i r z u t m k v hv
    exact openAt LTF.Endpoint.block ρ t m k v x (soundCtx stop ρ ctx) tag ht e n body

theorem linkedCoverOfBlank
    (neg : Proof I.Schedule.bad (emptySign LTF.Endpoint.block))
    (stop : Proof I.Schedule.bad (noOpening LTF.Endpoint.block)) :
    Proof I.Schedule.bad (.all (.ex LTF.Endpoint.r.plan.schedule.batch.cover)) :=
  linkedMissed_iff.mp (linkedMissedOfBlank neg stop)

#check linkedMissedOfBlank
#check linkedCoverOfBlank
#print axioms linkedMissedOfBlank
#print axioms linkedCoverOfBlank
end LTF.F.Live
