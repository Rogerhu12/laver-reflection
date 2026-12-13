import LTF.F.Live

/-! A successful visit makes its group permanent. The condition
history can be nonstandard in length. Agreement is by induction
on a definable predicate in each model of the shared PA rules. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open Triple.Component (cons)
variable {M : Type} [Ops M] [IsPA M]

theorem nextExists (p : Form 6) (ρ : Fin 5 → M) :
    ∃ v, sat (ext v ρ) (transition p) := by
  by_cases h : sat ρ (Form.ex p)
  · have m := sound (Code.minimum Joint.order p) ρ
    rw [sat] at m
    obtain ⟨v,hv⟩ := (sat_ex ..).mp (m h)
    refine ⟨v,?_⟩
    rw [transition,sat,sat]
    exact fun hn => (hn hv).elim
  · refine ⟨ρ 0,?_⟩
    rw [transition,sat]
    intro _
    refine (sat_and ..).mpr ⟨?_,rfl⟩
    rw [sat,sat_lift]
    exact h

theorem outcome (p : Form 6) (ρ : Fin 5 → M) (v : M)
    (hv : sat (ext v ρ) (transition p)) :
    sat (ext v ρ) p ∨ ((¬ sat ρ (Form.ex p)) ∧ v = ρ 0) := by
  by_cases h : sat (ext v ρ) (Code.first p)
  · exact .inl ((sat_and ..).mp h).1
  · rw [transition,sat,sat] at hv
    have both := (sat_and ..).mp (hv h)
    have miss := both.1
    rw [sat,sat_lift] at miss
    exact .inr ⟨miss,both.2⟩

theorem moves (test : Form 8) (ρ : Fin 3 → M) (k c v : M)
    (h : sat (ext v (ext c (ext k ρ))) (proposal test)) :
    ∃ l j, k = pair l j ∧ v = pair j c := by
  have g : sat (ext v (ext c (ext k ρ))) legal := ((sat_and ..).mp h).1
  simp only [legal, sat_ex, sat_and, sat, val, cons, pair, S] at g
  exact g

theorem uniqueProposal (test : Form 8) (ρ : Fin 3 → M) (k c v w : M)
    (a : sat (ext v (ext c (ext k ρ))) (proposal test))
    (b : sat (ext w (ext c (ext k ρ))) (proposal test)) : v = w := by
  obtain ⟨l,j,h,rfl⟩ := moves test ρ k c v a
  obtain ⟨l',j',g,rfl⟩ := moves test ρ k c w b
  rw [(pair_inj (h.symm.trans g)).2]

theorem uniqueStep (test : Form 8) (ρ : Fin 3 → M) (k c v w : M)
    (a : sat (ext v (ext c (ext k ρ))) (transition (proposal test)))
    (b : sat (ext w (ext c (ext k ρ))) (transition (proposal test))) : v = w := by
  rcases outcome _ _ _ a with u | ⟨h,e⟩ <;>
    rcases outcome _ _ _ b with t | ⟨g,f⟩
  · exact uniqueProposal test ρ k c v w u t
  · exact (g ((sat_ex ..).mpr ⟨v,u⟩)).elim
  · exact (h ((sat_ex ..).mpr ⟨w,t⟩)).elim
  · exact e.trans f.symm

theorem uniqueCode (test : Form 8) (ρ : Fin 3 → M) (k c d : M)
    (hc : Recorded (proposal test) ρ c k)
    (hd : Recorded (proposal test) ρ d k) : c = d := by
  obtain ⟨h,head,last,_,left⟩ := hc
  obtain ⟨g,head',last',_,right⟩ := hd
  have dh := gets_def h
  have dg := gets_def g
  let P := fun t => ∀ j, add j t = k → ∀ x y, Gets h j x → Gets g j y → x = y
  have dp : Definable P := by
    unfold P
    definable
  have z : P (num 0) := by
    intro j e x y hx hy
    rw [add_zero] at e
    subst j
    exact (gets_unique hx last).trans (gets_unique hy last').symm
  have step : ∀ t, P t → P (S t) := by
    intro t ih j e x y hx hy
    obtain ⟨a,v,ha,hv,m⟩ := left j t e
    obtain ⟨b,w,hb,hw,n⟩ := right j t e
    have prev : add (S j) t = k := by rw [succ_add,← add_succ]; exact e
    have eq := ih (S j) prev a b ha hb
    subst b
    exact (gets_unique hx hv).trans
      ((uniqueStep test ρ t a v w m n).trans (gets_unique hw hy))
  exact induction_on k dp z step (num 0) (zero_add _) c d head head'

theorem recordedAt (test : Form 8) (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) (k : M) :
    ∃ c, Recorded (proposal test) ρ c k := by
  have h := soundCtx (stages test) ρ ctx
  rw [sat] at h
  obtain ⟨c,hc⟩ := (sat_ex ..).mp (h k)
  exact ⟨c,(log_iff _ ρ c k).mp ((sat_and ..).mp hc).1⟩

/-- For any chosen code (including one obtained from a different history
certificate), run is exactly failure and the active checks for that code. -/
theorem exactRun (test : Form 8) (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (k c : M) (hc : Recorded (proposal test) ρ c k) (i r u z : M) :
    sat (ext z (ext u (ext r (ext k (ext i ρ))))) (run test) ↔
      sat (ext r (ext i ρ)) failed ∧ Checked test ρ i c r u z := by
  rw [run_iff]
  refine and_congr Iff.rfl ?_
  have same (d : M) (hd : sat (ext d (ext k ρ)) (stage (chosen test) (realize test))) :
      d = c := by
    have recD := (log_iff (proposal test) ρ d k).mp ((sat_and ..).mp hd).1
    exact uniqueCode test ρ k d c recD hc
  constructor
  · rintro ⟨d,hd,q⟩
    rw [same d hd] at q
    exact q
  · intro q
    have h := soundCtx (stages test) ρ ctx
    rw [sat] at h
    obtain ⟨d,hd⟩ := (sat_ex ..).mp (h k)
    refine ⟨d,hd,?_⟩
    rw [same d hd]
    exact q

theorem keep (test : Form 8) : Proof I.Schedule.bad (Fair.persists (doneAt test)) := by
  apply completeCtx
  intro N o a ρ ctx
  rw [Fair.persists,Fair.atEach,sat]
  intro i
  rw [sat]
  intro j
  rw [sat]
  intro _
  rw [sat]
  intro k
  rw [sat,flipAt,done_iff,sat_sub]
  have e : (fun t => val (ext k (ext j (ext i ρ))) (Fair.advance t)) =
      ext j (ext (S k) (ext i ρ)) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e,done_iff]
  intro prior d hd
  obtain ⟨c,hc⟩ := recordedAt test ρ ctx k
  obtain ⟨n,g⟩ := prior c hc
  obtain ⟨v,hv⟩ := nextExists (proposal test) (ext c (ext k ρ))
  have eq := uniqueCode test ρ (S k) d v hd (pushLog hc hv)
  rw [eq]
  rcases outcome _ _ _ hv with x | ⟨_,f⟩
  · obtain ⟨l,t,_,rfl⟩ := moves test ρ k c v x
    exact ⟨S n,gets_next t g⟩
  · have eqv : v = c := f
    rw [eqv]
    exact ⟨n,g⟩

/-- At c,l,j,d,a,b query the condition at k = pair l j. -/
def visitSlots : Sub 5 6 := fun i =>
  match i.val with
  | 0 => .var 0
  | 1 => cons (.var 1) (.var 2)
  | 2 => .var 3
  | 3 => .var 4
  | _ => .var 5

/-- At the same visit, test the actual proposed code pair j c. -/
def trySlots : Sub 6 6 := fun i =>
  match i.val with
  | 0 => cons (.var 2) (.var 0)
  | 1 => .var 0
  | 2 => cons (.var 1) (.var 2)
  | 3 => .var 3
  | 4 => .var 4
  | _ => .var 5

/-- Search over rounds l at group j, independently of the requested length. -/
def offer (test : Form 8) : Form 5 :=
  .ex (.and ((chosen test).sub visitSlots) ((proposal test).sub trySlots))

theorem offer_iff (test : Form 8) (ρ : Fin 3 → M) (l j : M) :
    sat (ext l (ext j ρ)) (offer test) ↔
      ∃ c, Recorded (proposal test) ρ c (pair l j) ∧
        sat (ext (pair j c) (ext c (ext (pair l j) ρ))) (proposal test) := by
  rw [offer,sat_ex]
  apply exists_congr
  intro c
  have e : (fun t => val (ext c (ext l (ext j ρ))) (visitSlots t)) =
      ext c (ext (pair l j) ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  have f : (fun t => val (ext c (ext l (ext j ρ))) (trySlots t)) =
      ext (pair j c) (ext c (ext (pair l j) ρ)) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [sat_and,sat_sub,sat_sub,e,f,chosen,log_iff]

/-- A visit asks about realizability of the enlarged list at every
length, using a single failing trial per length. -/
theorem visit_iff (test : Form 8) (ρ : Fin 3 → M) (l j c : M) :
    sat (ext (pair j c) (ext c (ext (pair l j) ρ))) (proposal test) ↔
      ∀ i, ∃ r u z, sat (ext r (ext i ρ)) failed ∧ Checked test ρ i (pair j c) r u z := by
  let env := ext (pair j c) (ext c (ext (pair l j) ρ))
  have ok : sat env legal := by
    rw [legal,sat_ex]
    exact ⟨l,(sat_ex ..).mpr ⟨j,(sat_and ..).mpr ⟨rfl,rfl⟩⟩⟩
  have dropLegal (P : Prop) : (sat env legal ∧ P) ↔ P :=
    ⟨fun h => h.2, fun h => ⟨ok,h⟩⟩
  change sat env (proposal test) ↔ _
  rw [proposal,Sweep.candidate,sat_and,Sweep.unchanged,dropLegal]
  change sat (ext (pair j c) (ext c (ext (pair l j) ρ)))
    (skip (skip (Form.all (feasible test)))) ↔ _
  rw [I.sat_skip,I.sat_skip,sat]
  exact forall_congr' fun i => feasible_iff test ρ i (pair j c)

theorem accepted (test : Form 8) (ρ : Fin 3 → M) (i j l : M)
    (ok : sat (ext l (ext j ρ)) (offer test)) :
    sat (ext j (ext (S (pair l j)) (ext i ρ))) (doneAt test) := by
  obtain ⟨c,hc,p⟩ := (offer_iff test ρ l j).mp ok
  obtain ⟨v,hv⟩ := nextExists (proposal test) (ext c (ext (pair l j) ρ))
  have eq : v = pair j c := by
    rcases outcome _ _ _ hv with yes | ⟨no,_⟩
    · exact uniqueProposal test ρ (pair l j) c v (pair j c) yes p
    · exact (no ((sat_ex ..).mpr ⟨pair j c,p⟩)).elim
  rw [done_iff]
  intro d hd
  have e := uniqueCode test ρ _ d v hd (pushLog hc hv)
  rw [e,eq]
  exact ⟨num 0,gets_first _ _⟩

theorem search_iff (test : Form 8) (ρ : Fin 3 → M) (i j l : M) :
    sat (ext l (ext j (ext i ρ))) (Stages.search (offer test)) ↔
      sat (ext l (ext j ρ)) (offer test) := by
  rw [Stages.search,sat_sub]
  have e : (fun t => val (ext l (ext j (ext i ρ))) ((Sub.shift 3).up.up t)) =
      ext l (ext j ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e]

/-- The first successful round supplies a cutoff for every later realization. -/
theorem selected (test : Form 8) :
    Proof I.Schedule.bad (Stages.selected (offer test) (run test) (groups test)) := by
  apply completeCtx
  intro N o a ρ ctx
  have persist := soundCtx (keep test) ρ ctx
  have read := soundCtx (checks test) ρ ctx
  rw [Stages.selected,sat]
  intro i
  rw [sat]
  intro j
  rw [sat]
  intro hj
  rw [sat]
  intro l
  rw [sat,sat_lift]
  intro first
  have found := (search_iff test ρ i j l).mp ((sat_and ..).mp first).1
  have membership := accepted test ρ i j l found
  have stableStep := specializeGroup _ ρ persist i j hj
  have verify := specializeGroup _ ρ read i j hj
  let b := S (pair l j)
  rw [Stages.stable,sat_ex]
  refine ⟨b,?_⟩
  rw [sat]
  intro k
  rw [sat]
  intro hk
  have mem := past (doneAt test) (ext i ρ) j b stableStep membership k hk
  rw [sat] at verify
  have now := verify k
  rw [sat,flipAt,flipAt] at now
  rw [sat_sub]
  have e : (fun t => val (ext k (ext b (ext j (ext i ρ)))) (Stages.stageAt t)) =
      ext j (ext k (ext i ρ)) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e]
  exact now mem

end LTF.F.Live
