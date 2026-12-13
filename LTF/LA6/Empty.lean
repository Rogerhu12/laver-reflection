import LTF.Endpoint.Fixed

/-! In the fixed raw relation every nonempty row contains the numeral
zero, whose own row is empty. This prevents a Kuratowski pair of raw
labels, and hence prevents any witness of the proposed similarity.
The argument is local and applies before assuming a trial is valid. -/
namespace LTF.LA6
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (visit truthTag reading cellBelow number_below sat_read)
open LTF.D.Internal.Supply (hide)
open LaverReflection (slot both someF N)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {M : Type} [Ops M] {n : Nat}

/-- Check that the visit computation does not read the input label. -/
private def skipsT (j : Nat) : Term n → Bool
  | .num _ => true
  | .var i => i.val != j
  | .add a b | .mul a b | .pow a b => skipsT j a && skipsT j b

private def skips {n : Nat} (j : Nat) : Form n → Bool
  | .eq a b | .lt a b => skipsT j a && skipsT j b
  | .neg p => skips j p
  | .imp p q => skips j p && skips j q
  | .all p => skips (j+1) p

private theorem val_change (ρ σ : Fin n → M) (j : Nat)
    (same : ∀ i : Fin n, i.val ≠ j → ρ i = σ i) (t : Term n)
    (h : skipsT j t = true) : val ρ t = val σ t := by
  induction t with
  | num => rfl
  | var i => exact same i (bne_iff_ne.mp h)
  | add x y h₁ h₂ | mul x y h₁ h₂ | pow x y h₁ h₂ =>
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp h
    simp only [val,h₁ f,h₂ g]

private theorem sat_change (ρ σ : Fin n → M) (j : Nat)
    (same : ∀ i : Fin n, i.val ≠ j → ρ i = σ i) (p : Form n)
    (h : skips j p = true) : sat ρ p ↔ sat σ p := by
  induction p generalizing j with
  | eq x y | lt x y =>
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp h
    simp only [sat,val_change ρ σ j same x f,val_change ρ σ j same y g]
  | neg p ih => exact not_congr (ih ρ σ j same h)
  | imp p q hp hq =>
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp h
    rw [sat,sat,hp ρ σ j same f,hq ρ σ j same g]
  | all p ih =>
    rw [sat,sat]
    refine forall_congr' fun x => ih (ext x ρ) (ext x σ) (j+1) ?_ h
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact fun _ => rfl
    · exact fun ne => same k (fun e => ne (congrArg Nat.succ e))

private theorem visit_skip : skips 1 visit = true := by rfl

private theorem visit_move (ρ : Fin 8 → M) (z k x y b t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) visit) :
    sat (ext t (ext b (ext x (ext k (ext z ρ))))) visit := by
  refine (sat_change _ _ 1 ?_ _ visit_skip).mp h
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact fun _ => rfl
  refine Fin.cases ?_ (fun _ => ?_) j
  · exact fun ne => (ne rfl).elim
  · exact fun _ => rfl

private def botName : M := pair (num 0) (num 0)

private theorem from_other (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) E.Coded.readAt) :
    sat (ext z ρ) q.record := by
  simp only [E.Coded.readAt,E.Coded.usingZ,E.Coded.lookup,hide,sat_ex,sat_and] at h
  obtain ⟨s,H,m,B,p,X,l,r,trial,recEq,_⟩ := h
  change sat _ E.Coded.record
  rw [E.Coded.record,sat_sub,sat_sub,sat_sub,E.Coded.onTriple,sat_sub,sat_sub,sat_sub]
  simp only [E.Coded.rawRecord,hide,sat_ex,E.Coded.Data.equations,sat_and]
  exact ⟨s,H,m,B,p,X,l,r,trial,recEq⟩

variable [IsPA M]

private theorem zero_not_record (ρ : Fin 8 → M) : ¬ sat (ext botName ρ) q.record := by
  intro h
  change sat _ E.Coded.record at h
  rw [E.Coded.record,sat_sub,sat_sub,sat_sub,E.Coded.onTriple,sat_sub,sat_sub,sat_sub] at h
  simp only [E.Coded.rawRecord,hide,sat_ex,E.Coded.Data.equations,sat_and] at h
  obtain ⟨s,H,m,B,p,X,l,r,_,e⟩ := h
  have outer : ∃ tail, (botName : M) = pair s (pair H tail) :=
    ⟨pair m (pair B (pair X (pair (num 3) (pair (num 4) (pair p
      (pair l (pair (num 1) (pair (num 2) (num 0)))))))),e⟩
  obtain ⟨tail,eq⟩ := outer
  have bad : num 0 = pair H tail := (pair_inj eq).2
  exact (lt_irrefl (num 0 : M)) (bad.symm ▸ pair_pos H tail)

private theorem read_range (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) source.visit)
    (no : ¬sat (ext z ρ) q.record) :
    sat (ext t (ext botName (ext x (ext k (ext z ρ))))) source.visit := by
  change sat _ (reading E.Coded.readAt) at h ⊢
  simp only [reading,sat_and,sat,sat_lift] at h ⊢
  have tag : sat (ext z ρ) truthTag := Classical.byContradiction fun hn =>
    no (from_other ρ z k x y t (h.2 hn))
  exact ⟨fun _ => visit_move ρ z k x y botName t (h.1 tag), fun hn => (hn tag).elim⟩

private theorem nonnumeric (ρ : Fin 8 → M) (y z : M)
    (no : ¬sat (ext z ρ) q.record)
    (h : sat (ext y (ext z ρ)) (source.query.read.sub source.args)) :
    z ≠ botName ∧ sat (ext botName (ext z ρ)) (source.query.read.sub source.args) := by
  rw [source.apply_args] at h
  let x := val ρ G.UnitPA.Data.zero
  let k := val ρ source.start
  obtain ⟨p,hp,_⟩ := (source.range_spec ρ y z).mp (source.answer_domain ρ k x y z h)
  constructor
  · obtain ⟨u,v,eq⟩ := (positive_spec ..).mp hp
    intro hz
    have bad : num 0 = pair p u := (pair_inj (hz.symm.trans eq)).1
    exact (lt_irrefl (num 0 : M)) (bad.symm ▸ pair_pos p u)
  rw [source.apply_args,I.Query.read,sat_inst]
  rw [I.Query.read,sat_inst] at h
  let t := val (ext y (ext x (ext k (ext z ρ)))) source.query.answer
  change sat (ext t (ext y (ext x (ext k (ext z ρ)))))
    (.and source.query.inRange.lift source.visit) at h
  change sat (ext t (ext botName (ext x (ext k (ext z ρ)))))
    (.and source.query.inRange.lift source.visit)
  rw [sat_and,sat_lift] at h ⊢
  refine ⟨?_,read_range ρ z k x y t h.2 no⟩
  change sat _ (.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
    (F.Internal.skip (F.Internal.skip source.range)))
  rw [sat_and,I.sat_skip,I.sat_skip]
  refine ⟨rfl,(source.range_spec ..).mpr ⟨p,hp,?_⟩⟩
  exact number_below (ext botName (ext p ρ)) (.var 0) (.var 1) (num 0) rfl

private theorem cut_bot (ρ : Fin 8 → M) (y z : M)
    (h : sat (ext y (ext z ρ)) cut) : sat (ext botName (ext z ρ)) cut := by
  simp only [cut,sat_ex,sat_and,I.sat_skip] at h ⊢
  obtain ⟨p,hp,_⟩ := h
  refine ⟨p,hp,?_⟩
  rw [sat_sub,sat_sub]
  apply number_below _ _ _ (num 0)
  rfl

/-- Numeral rows are initial segments. The other two branches, whenever
nonempty, contain every numerical label. -/
theorem edge_zero (ρ : Fin 8 → M) (y z : M)
    (h : sat (ext y (ext z ρ)) edge) :
    z ≠ botName ∧ sat (ext botName (ext z ρ)) edge := by
  simp only [edge,sat_and,sat,sat_lift] at h ⊢
  by_cases hz : sat (ext z ρ) q.record
  · obtain ⟨hc,hf⟩ := h.1 hz
    exact ⟨fun eq => zero_not_record ρ (eq ▸ hz),
      fun _ => ⟨cut_bot ρ y z hc,hf⟩,fun hn => (hn hz).elim⟩
  have o : sat (ext y (ext z ρ)) source.edge := h.2 hz
  rw [G.UnitPA.Data.edge,sat,sat] at o
  by_cases a : sat (ext y (ext z ρ)) numeric
  · obtain ⟨u,v,_,ez,ltuv⟩ := (numeric_spec ..).mp a
    have hv := lt_of_le_of_lt (zero_le u) ltuv
    have nb : sat (ext botName (ext z ρ)) numeric :=
      (numeric_spec ..).mpr ⟨num 0,v,rfl,ez,hv⟩
    refine ⟨?_,fun hr => (hz hr).elim,fun _ hn => (hn nb).elim⟩
    intro eq
    have h0 : v = num 0 := (pair_inj (ez.symm.trans eq)).2
    rw [h0] at hv
    exact lt_irrefl _ hv
  obtain ⟨ne,ok⟩ := nonnumeric ρ y z hz (o a)
  exact ⟨ne,fun hr => (hz hr).elim,fun _ _ => ok⟩

private def left : Form 10 := Signs.below (slot 4) (slot 6) (slot 9) 10
private def right : Form 10 := Signs.below (slot 4) (slot 6) (slot 8) 10

private theorem right_skip : skips 0 right = true := by rfl
private def orbitAt : Form 16 :=
  G.UnitPA.Coded.orbit (.var 5) (.var 4) (.var 3) (.var 9) (.var 1) (.var 0)
private theorem orbit_skip : skips 6 orbitAt = true := by rfl

private theorem left_bot (ρ : Fin 8 → M) (y z : M)
    (h : sat (ext y (ext z ρ)) left) : sat (ext botName (ext z ρ)) left := by
  simp only [left,Signs.below,someF,both,Signs.get,sat_ex,sat_and,sat_read] at h ⊢
  obtain ⟨s,t,p,l,c,d,hs,ht,hp,hl,hc,ho,_⟩ := h
  refine ⟨s,t,p,l,c,d,hs,ht,hp,hl,hc,?_,?_⟩
  · let ctx (w : M) := ext d (ext c (ext l (ext p (ext t (ext s (ext w (ext z ρ)))))))
    refine (sat_change (ctx y) (ctx botName) 6 ?_ orbitAt orbit_skip).mp ho
    intro i
    refine Fin.cases (fun _ => rfl) (fun i => ?_) i
    refine Fin.cases (fun _ => rfl) (fun i => ?_) i
    refine Fin.cases (fun _ => rfl) (fun i => ?_) i
    refine Fin.cases (fun _ => rfl) (fun i => ?_) i
    refine Fin.cases (fun _ => rfl) (fun i => ?_) i
    refine Fin.cases (fun _ => rfl) (fun i => ?_) i
    exact Fin.cases (fun ne => (ne rfl).elim) (fun _ _ => rfl) i
  · apply number_below _ _ _ (num 0)
    rfl

private def lastEdge : Form 10 :=
  Signs.binary Signs.ambient edge (slot 9) (slot 8) 10

private theorem read_edge (ρ : Fin 10 → M) : sat ρ lastEdge ↔ sat ρ edge := by
  rw [lastEdge, Signs.binary, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ edge)
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem interior_zero (ρ : Fin 8 → M) (y z : M)
    (h : sat (ext y (ext z ρ)) Signs.interior) :
    z ≠ botName ∧ sat (ext botName (ext z ρ)) Signs.interior := by
  change sat _ (.and left (.and right lastEdge)) at h
  change _ ∧ sat _ (.and left (.and right lastEdge))
  simp only [sat_and,read_edge] at h ⊢
  obtain ⟨ne,ok⟩ := edge_zero ρ y z h.2.2
  refine ⟨ne,left_bot ρ y z h.1,?_,ok⟩
  refine (sat_change _ _ 0 ?_ right right_skip).mp h.2.1
  intro i
  exact Fin.cases (fun ne => (ne rfl).elim) (fun _ _ => rfl) i

private def env (k : Nat) (σ : Fin (8+k) → M) (i : Fin 8) := σ (param k i)
omit [Ops M] [IsPA M] in
private theorem pop (k : Nat) (σ : Fin (8+k) → M) (x : M) :
    env (k+1) (ext x σ) = env k σ := rfl

omit [IsPA M] in
private theorem two_at (k : Nat) (σ : Fin (8+k) → M) (s : Form 10) (x y : Fin (8+k)) :
    sat σ (Raw.two k s x y) ↔ sat (ext (σ x) (ext (σ y) (env k σ))) s := by
  rw [Raw.two,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun v => sat v s)
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun _ => rfl) j

omit [IsPA M] in
private theorem double_at (s : Form 10) (k : Nat) (σ : Fin (8+k) → M)
    (x y z : Fin (8+k)) :
    sat σ (Raw.double s k x y z) ↔
      ∀ v, sat (ext v (ext (σ z) (env k σ))) s ↔ (¬ v = σ x → v = σ y) := by
  simp only [Raw.double,sat,sat_iff,two_at (k+1),pop k]
  <;> rfl

/-- No graph row can contain a Kuratowski pair. Both of the pair's
members have nonempty rows, but one of them would have to be zero. -/
theorem noSim (ρ : Fin 10 → M) : ¬ sat ρ (Raw.sim Signs.interior) := by
  intro h
  rw [Raw.sim,sat_ex] at h
  obtain ⟨z,hz⟩ := h
  have hread := ((sat_and ..).mp hz).2
  simp only [Raw.reads,sat_ex,sat_and,double_at  _ 6] at hread
  obtain ⟨p,_,u,v,hu,hv,hp⟩ := hread
  let σ := env 6 (ext v (ext u (ext p (ext z ρ))))
  have nu := (interior_zero σ (ρ 1) u ((hu (ρ 1)).mpr (fun ne => (ne rfl).elim))).1
  have nv := (interior_zero σ (ρ 1) v ((hv (ρ 1)).mpr (fun ne => (ne rfl).elim))).1
  have bp := (interior_zero σ u p ((hp u).mpr (fun ne => (ne rfl).elim))).2
  exact nv ((hp botName).mp bp (Ne.symm nu)).symm

#print axioms noSim
end LTF.LA6
