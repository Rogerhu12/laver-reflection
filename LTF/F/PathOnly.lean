import LTF.F.OneLength

/-! Test just the path in the original block. The four trial fields of
the frame are filled by constants and the single quantified path. -/
namespace LTF.F.Live.Names
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open LTF.G.UnitPA.Coded (sat_read)
open Triple.Component (cons)

private def pathFrame : Sub 9 6 := fun j =>
  match j.val with
  | 0 => .var 1
  | 1 => .var 2
  | 2 => cons (.num 0) (cons (.num 0) (cons (.num 0) (cons (.var 0) (.num 0))))
  | 6 => .var 3
  | 7 => .var 4
  | 8 => .var 5
  | _ => .num 0

/-- Slots w,m,t,d,a,b. The word goes from the empty list at t to the
empty list at zero. Only a successful least child has to be retained. -/
def pathTest : Form 6 :=
  let D := LTF.Endpoint.block
  .and (I.Trial.read (.var 0) (.var 2) (.num 0))
    (.and (I.Trial.read (.var 0) (.num 0) (.num 0))
      (.and ((Chase.keep (Block.body D) D.path (Block.domain D)).sub pathFrame)
        (.neg (D.selected.inst (.num 0)).lift)))

def pathOnly : Form 3 :=
  .all (.all (.imp (.eq (.var 4) (cons (.var 1) (.var 0))) (.ex pathTest)))

variable {M : Type} [Ops M] [IsPA M]

theorem testAt (ρ : Fin 3 → M) (t m w : M) :
    sat (ext w (ext m (ext t ρ))) pathTest ↔ Fits ρ t m w := by
  let z : M := num 0
  let u := aux z z z w
  have eq : (fun j => val (ext w (ext m (ext t ρ))) (pathFrame j)) =
      frame ρ z z z u t m := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [pathTest,sat_and,sat_and,sat_and,sat_read,sat_read,sat_sub,eq,
    keepAt ρ z z z u t m w (fieldThree z z z w),sat,sat_lift,sat_inst]
  rfl

theorem pathOnlyAt (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) :
    sat ρ pathOnly ↔ sat ρ once := by
  rw [pathOnly,sat,onceAt]
  constructor
  · intro h
    have acc : sat ρ I.datum.accepted := ctx _ (.tail _ (.head _))
    have shape : sat ρ (A.Outer.shape (.var 2) (.var 1)) := ((sat_and ..).mp acc).1
    obtain ⟨_,_,f⟩ := (sat_shape ..).mp shape
    obtain ⟨t,_,m,_,tag,_⟩ := Grammar.formed_iff.mp f
    have ht := h t
    rw [sat] at ht
    have hm := ht m
    rw [sat,sat_ex] at hm
    obtain ⟨w,hw⟩ := hm tag
    exact bundleOfPath ρ ctx t m w tag ((testAt ρ t m w).mp hw) _
  · intro h t
    rw [sat]
    intro m
    rw [sat,sat_ex]
    intro tag
    obtain ⟨w,fit⟩ := pathOfBundle ρ t m tag h
    exact ⟨w,(testAt ρ t m w).mpr fit⟩

theorem missed_iff_path :
    Proof I.Schedule.bad
      (Stages.missed (offer LTF.Endpoint.test) (run LTF.Endpoint.test) LTF.Endpoint.r.plan.test) ↔
    Proof I.Schedule.bad pathOnly := by
  rw [missed_iff_once]
  constructor
  · intro h
    exact completeCtx fun _ _ _ ρ ctx => (pathOnlyAt ρ ctx).mpr (soundCtx h ρ ctx)
  · intro h
    exact completeCtx fun _ _ _ ρ ctx => (pathOnlyAt ρ ctx).mp (soundCtx h ρ ctx)

theorem oneBlock_iff (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (m : M) (hb : ρ 2 = pair (S (num 0)) m) :
    (∀ i, Bundle LTF.Endpoint.test ρ i) ↔
    ¬ ∃ v, Success ρ (S (num 0)) m (num 0) (num 0) v := by
  let t : M := S (num 0)
  constructor
  · rintro every ⟨v,hv⟩
    obtain ⟨w,top,last,keep,_⟩ := pathOfBundle ρ t m hb (every _)
    obtain ⟨y,hy⟩ := forcedOfSuccess ρ t m _ _ v hv
    have eq := gets_unique (keep (num 0) (num 0) top y hy) last
    obtain ⟨x,ey,_⟩ := hy.1.1
    have pos := pair_pos x (num 0)
    rw [← ey,eq] at pos
    exact not_lt_zero _ pos
  · intro no
    refine blankBundle ρ ctx t m hb ?_ ?_
    · intro yes
      exact succ_ne_zero _ (nilLength (signLength ρ ctx m t (num 0) yes))
    · intro i r z u k _ v hv
      have ht := (chosenChild ρ ctx i r z u t m k v hv).1
      have eq : num 0 = k := succ_inj ht
      subst k
      exact no ⟨v,((forceAt ρ i r z u t m (num 0) (num 0) v).mp hv).1⟩

#print axioms oneBlock_iff
#check missed_iff_path
#print axioms missed_iff_path
end LTF.F.Live.Names
