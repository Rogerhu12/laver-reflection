import LTF.LA6.Erase

/-! In the fixed raw relation every nonempty row contains the numeral
zero, whose own row is empty. This prevents a Kuratowski pair of raw
labels, and hence prevents any witness of the proposed similarity.
The argument is local and applies before assuming a trial is valid.
The two slot erasures follow LA5.Edge, keeping this branch independent. -/
namespace LTF.LA6
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (visit truthTag reading cellBelow orbit number_below sat_read)
open LTF.D.Internal.Supply (hide)
open LaverReflection (slot both someF N)

set_option maxRecDepth 2048
set_option maxHeartbeats 240000
set_option pp.proofs false
variable {M : Type} [Ops M] {n : Nat}

/-- The constant-test visit does not inspect its second argument. -/
private theorem sameVisit (ρ : Fin 11 → M) (t x y : M) :
    sat (ext t (ext x ρ)) visit → sat (ext t (ext y ρ)) visit := by
  let del : Laver.Arith.Sub 13 13 := Fin.cases (.var 0)
    (Fin.cases (.num 0) (fun i => .var i.succ.succ))
  have fixed : visit = visit.sub del := Erase.fixed
  rw [fixed, sat_sub, sat_sub]
  have e : (fun i => val (ext t (ext x ρ)) (del i)) =
      (fun i => val (ext t (ext y ρ)) (del i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [e]
  exact id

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
      (pair l (pair (num 1) (pair (num 2) (num 0))))))))),e⟩
  obtain ⟨tail,eq⟩ := outer
  have bad : num 0 = pair H tail := (pair_inj eq).2
  have hpos := pair_pos H tail
  rw [← bad] at hpos
  exact lt_irrefl _ hpos

omit [IsPA M] in
private theorem read_range (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) source.visit)
    (no : ¬sat (ext z ρ) q.record) :
    sat (ext t (ext botName (ext x (ext k (ext z ρ))))) source.visit := by
  change sat (ext t (ext y (ext x (ext k (ext z ρ))))) (reading E.Coded.readAt) at h
  change sat (ext t (ext botName (ext x (ext k (ext z ρ))))) (reading E.Coded.readAt)
  simp only [reading,sat_and,sat,sat_lift] at h ⊢
  have tag : sat (ext z ρ) truthTag := Classical.byContradiction fun hn =>
    no (from_other ρ z k x y t (h.2 hn))
  exact ⟨fun _ => sameVisit _ t y botName (h.1 tag), fun hn => (hn tag).elim⟩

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
    have hpos := pair_pos p u
    rw [← bad] at hpos
    exact lt_irrefl _ hpos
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

open LTF.F.Joint.Decode (coordinate emptyEq)

private def trajectory (s t p j x y : M) : Prop :=
  sat (ext s (ext t (ext p (ext j (ext x (ext y Fin.elim0))))))
    (orbit (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))

omit [IsPA M] in
private theorem pathAt (ρ : Fin n → M) (s t p j x y : Term n) :
    sat ρ (orbit s t p j x y) ↔
      trajectory (val ρ s) (val ρ t) (val ρ p) (val ρ j) (val ρ x) (val ρ y) := by
  let σ : Laver.Arith.Sub 6 n :=
    Fin.cases s (Fin.cases t (Fin.cases p (Fin.cases j (Fin.cases x (Fin.cases y Fin.elim0)))))
  have h := sat_sub ρ σ (orbit (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
  rw [Erase.path] at h
  have eq : (fun i => val ρ (σ i)) = ext (val ρ s) (ext (val ρ t) (ext (val ρ p)
      (ext (val ρ j) (ext (val ρ x) (ext (val ρ y) Fin.elim0))))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [eq] at h
  exact h

private def under (x y : M) :=
  sat (ext x (ext y Fin.elim0)) (cellBelow (.var 0) (.var 1))

omit [IsPA M] in
private theorem cellAt (ρ : Fin n → M) (x y : Term n) :
    sat ρ (cellBelow x y) ↔ under (val ρ x) (val ρ y) := by
  let σ : Laver.Arith.Sub 2 n := Fin.cases x (Fin.cases y Fin.elim0)
  have h := sat_sub ρ σ (cellBelow (.var 0) (.var 1))
  rw [Erase.cell] at h
  have eq : (fun i => val ρ (σ i)) = ext (val ρ x) (ext (val ρ y) Fin.elim0) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [eq] at h
  exact h

private def left : Form 10 := Signs.below (slot 4) (slot 6) (slot 9) 10
private def right : Form 10 := Signs.below (slot 4) (slot 6) (slot 8) 10

private def body (r j x : Term 16) : Form 16 :=
  .and (I.Trial.read r (.num 0) (.var 5))
    (.and (I.Trial.read r (.num 2) (.var 4))
    (.and (I.Trial.read r (.num 4) (.var 3))
    (.and (I.Trial.read r (.num 6) (.var 2))
    (.and (I.Trial.read (.var 2) (.num 0) (.var 1))
    (.and (orbit (.var 5) (.var 4) (.var 3) j (.var 1) (.var 0))
      (cellBelow x (.var 0)))))))

private def line (r j x s t p l u v : M) :=
  Gets r (num 0) s ∧ Gets r (num 2) t ∧ Gets r (num 4) p ∧ Gets r (num 6) l ∧
    Gets l (num 0) u ∧ trajectory s t p j u v ∧ under x v

private theorem bodyAt (ρ : Fin 16 → M) (r j x : Term 16) :
    sat ρ (body r j x) ↔
      line (val ρ r) (val ρ j) (val ρ x) (ρ 5) (ρ 4) (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [body,sat_and,sat_read,pathAt,cellAt] <;> rfl

omit [IsPA M] in
private theorem six (ρ : Fin 10 → M) (f : Form 16) :
    sat ρ (.ex (.ex (.ex (.ex (.ex (.ex f)))))) ↔
    ∃ s t p l u v, sat (ext v (ext u (ext l (ext p (ext t (ext s ρ)))))) f := by
  simp only [sat_ex]

private def below (r j x : M) := ∃ s t p l u v, line r j x s t p l u v

private theorem belowAt (ρ : Fin 10 → M) (i : Fin 10) :
    sat ρ (.ex (.ex (.ex (.ex (.ex (.ex
      (body (.var 11) (.var 9) (.var i.succ.succ.succ.succ.succ.succ)))))))) ↔
      below (ρ 5) (ρ 3) (ρ i) := by
  rw [six]
  simp only [bodyAt] <;> rfl

private theorem leftRoot (ρ : Fin 8 → M) (x y : M)
    (h : sat (ext x (ext y ρ)) left) : sat (ext botName (ext y ρ)) left := by
  have b := (belowAt (ext x (ext y ρ)) 0).mp h
  obtain ⟨s,t,p,l,u,v,gs,gt,gp,gl,gu,path,_⟩ := b
  refine (belowAt (ext botName (ext y ρ)) 0).mpr ⟨s,t,p,l,u,v,gs,gt,gp,gl,gu,path,?_⟩
  exact number_below (ext botName (ext v Fin.elim0)) (.var 0) (.var 1) (num 0) rfl

private theorem rightRoot (ρ : Fin 8 → M) (x y : M)
    (h : sat (ext x (ext y ρ)) right) : sat (ext botName (ext y ρ)) right :=
  (belowAt (ext botName (ext y ρ)) 1).mpr ((belowAt (ext x (ext y ρ)) 1).mp h)

private def lastEdge : Form 10 :=
  Signs.binary Signs.ambient edge (slot 9) (slot 8) 10

omit [IsPA M] in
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
  exact ⟨ne,leftRoot ρ y z h.1,rightRoot ρ y z h.2.1,ok⟩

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
  simp only [Raw.reads,sat_ex,sat_and,double_at Signs.interior (3+3)] at hread
  obtain ⟨p,_,u,v,hu,hv,hp⟩ := hread
  let σ := env 6 (ext v (ext u (ext p (ext z ρ))))
  have nu := (interior_zero σ (ρ 0) u ((hu (ρ 0)).mpr (fun ne => (ne rfl).elim))).1
  have nv := (interior_zero σ (ρ 0) v ((hv (ρ 0)).mpr (fun ne => (ne rfl).elim))).1
  have bp := (interior_zero σ u p ((hp u).mpr (fun ne => (ne rfl).elim))).2
  exact nv ((hp botName).mp bp (Ne.symm nu)).symm

#print axioms noSim
end LTF.LA6
