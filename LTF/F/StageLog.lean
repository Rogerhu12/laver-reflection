import LTF.Integration.Readback

/-! A reverse list of condition codes. The top reads the present condition,
and the last entry is zero. A step uses the least viable extension when
one exists and repeats the old code exactly when the search is empty. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode

variable {M : Type} [Ops M] [IsPA M]

/-- Slots v,c,t,d,a,b. -/
def transition (p : Form 6) : Form 6 :=
  .imp (.neg (Code.first p))
    (.and (.neg (Form.ex p).lift) (.eq (.var 0) (.var 1)))

/-- In v,x,t,j,h,c,k,d,a,b retain v,x,t,d,a,b. -/
def edgeSlots : Sub 6 10 := fun i =>
  .var ⟨if i.val < 3 then i.val else i.val + 4, by split <;> omega⟩

/-- Slots t,j,h,c,k,d,a,b. Position j is the destination of step t. -/
def logEdge (p : Form 6) : Form 8 :=
  .imp (.eq (.add (.var 1) (Laver.Arith.next (.var 0))) (.var 4))
    (.ex (.ex (.and (Paths.get digit (.var 4) (Laver.Arith.next (.var 3)) (.var 1))
      (.and (Paths.get digit (.var 4) (.var 3) (.var 0))
        ((transition p).sub edgeSlots)))))

/-- Slots c,k,d,a,b. The end marker and both endpoints are checked. -/
def logAt (p : Form 6) : Form 5 :=
  .ex (.and (Paths.get digit (.var 0) (.num 0) (.var 1))
    (.and (Paths.get digit (.var 0) (.var 2) (.num 0))
      (.and (Paths.get del (.var 0) (Laver.Arith.next (.var 2)) (.num 0))
        (.all (.all (logEdge p))))))

def Edges (p : Form 6) (ρ : Fin 3 → M) (h k : M) : Prop :=
  ∀ j t, add j (S t) = k → ∃ x v, Gets h (S j) x ∧ Gets h j v ∧
    sat (ext v (ext x (ext t ρ))) (transition p)

def Recorded (p : Form 6) (ρ : Fin 3 → M) (c k : M) : Prop :=
  ∃ h, Gets h (num 0) c ∧ Gets h k (num 0) ∧ Drops h (S k) (num 0) ∧
    Edges p ρ h k

theorem edge_iff (p : Form 6) (ρ : Fin 3 → M) (c k h j t : M) :
    sat (ext t (ext j (ext h (ext c (ext k ρ))))) (logEdge p) ↔
      (add j (S t) = k → ∃ x v, Gets h (S j) x ∧ Gets h j v ∧
        sat (ext v (ext x (ext t ρ))) (transition p)) := by
  have reindex (x v : M) :
      sat (ext v (ext x (ext t (ext j (ext h (ext c (ext k ρ)))))))
        ((transition p).sub edgeSlots) ↔ sat (ext v (ext x (ext t ρ))) (transition p) := by
    rw [sat_sub]
    have e : (fun i => val (ext v (ext x (ext t (ext j (ext h (ext c (ext k ρ)))))))
        (edgeSlots i)) = ext v (ext x (ext t ρ)) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    rw [e]
  simp only [logEdge, sat, sat_ex, sat_and, getAt, reindex, Laver.Arith.next, val, S] <;> rfl

theorem log_iff (p : Form 6) (ρ : Fin 3 → M) (c k : M) :
    sat (ext c (ext k ρ)) (logAt p) ↔ Recorded p ρ c k := by
  simp only [logAt, sat_ex, sat_and, sat, getAt, dropAt, edge_iff,
    Recorded, Edges, Laver.Arith.next, val, S] <;> rfl

theorem startLog (p : Form 6) (ρ : Fin 3 → M) : Recorded p ρ (num 0) (num 0) := by
  refine ⟨pair (num 0) (num 0), gets_first _ _, gets_first _ _,
    drops_next _ (drops_start _), ?_⟩
  intro j t e
  rw [add_succ] at e
  exact (succ_ne_zero _ e).elim

theorem pushLog {p : Form 6} {ρ : Fin 3 → M} {c k v : M}
    (old : Recorded p ρ c k) (step : sat (ext v (ext c (ext k ρ))) (transition p)) :
    Recorded p ρ v (S k) := by
  obtain ⟨h, head, last, stop, steps⟩ := old
  refine ⟨pair v h, gets_first _ _, gets_next v last, drops_next v stop, ?_⟩
  intro j t e
  rcases zero_or_succ j with rfl | ⟨l,rfl⟩
  · rw [zero_add] at e
    have et := succ_inj e
    rw [et]
    exact ⟨c,v,gets_next v head,gets_first v h,step⟩
  · rw [succ_add] at e
    obtain ⟨x,y,hx,hy,move⟩ := steps l t (succ_inj e)
    exact ⟨x,y,gets_next v hx,gets_next v hy,move⟩

theorem parent_iff (q : Form 5) (ρ : Fin 3 → M) (c k : M) :
    sat (ext c (ext k ρ)) (Chase.parentAt q) ↔ sat (ext c (ext (S k) ρ)) q := by
  rw [Chase.parentAt,sat_sub]
  have e : (fun i => val (ext c (ext k ρ)) ((succSub 3).up i)) =
      ext c (ext (S k) ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e]

theorem originLog (p : Form 6) : Proof I.Schedule.bad (origin (logAt p)) := by
  apply completeCtx
  intro N o a ρ _
  let z : N := num 0
  rw [origin,sat_inst,sat_sub]
  have e : (fun i => val (ext z ρ) ((Sub.plug (.num 0 : Term 3)).up i)) =
      ext z (ext z ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  change sat (fun i => val (ext z ρ) ((Sub.plug (.num 0 : Term 3)).up i)) (logAt p)
  rw [e,log_iff]
  exact startLog p ρ

theorem advanceLog (realized : Form 5) (legal : Form 6) :
    Proof I.Schedule.bad
      (Sweep.advance (logAt (Sweep.candidate realized legal)) realized legal) := by
  apply completeCtx
  intro N o a ρ _
  let p := Sweep.candidate realized legal
  rw [Sweep.advance,sat]
  intro k
  rw [sat]
  intro c
  rw [sat]
  intro g
  have old := (log_iff p ρ c k).mp ((sat_and ..).mp g).1
  rw [sat]
  intro v
  rw [sat]
  intro hv
  have step : sat (ext v (ext c (ext k ρ))) (transition p) := by
    rw [transition,sat,sat]
    exact fun hn => (hn hv).elim
  exact (I.sat_skip (ext k ρ) c v (Chase.parentAt (logAt p))).mpr
    ((parent_iff (logAt p) ρ v k).mpr ((log_iff p ρ v (S k)).mpr (pushLog old step)))

theorem deferLog (realized : Form 5) (legal : Form 6) :
    Proof I.Schedule.bad
      (Sweep.defer (logAt (Sweep.candidate realized legal)) realized legal) := by
  apply completeCtx
  intro N o a ρ _
  let p := Sweep.candidate realized legal
  rw [Sweep.defer,sat]
  intro k
  rw [sat]
  intro c
  rw [sat]
  intro g
  have old := (log_iff p ρ c k).mp ((sat_and ..).mp g).1
  rw [sat,sat]
  intro miss
  have step : sat (ext c (ext c (ext k ρ))) (transition p) := by
    rw [transition,sat]
    intro _
    refine (sat_and ..).mpr ⟨?_,rfl⟩
    rw [sat,sat_lift]
    exact miss
  exact (parent_iff (logAt p) ρ c k).mpr ((log_iff p ρ c (S k)).mpr (pushLog old step))

end LTF.F.Live
