import LTF.Endpoint.Fixed

/-! Discharge the row obligations for the fixed PA formulas. In every
model the single witness of the restriction law supplies both the
marker used in the cut and the answer used to read the row. -/
namespace LTF.Endpoint
open Laver.Arith LTF.A.Model
open LTF.F.Internal (skip)
open LTF.G.UnitPA.Coded (sat_read tests)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

/-- The grouped prefix determines the index in the very environment
in which the record is read. Its successor is the length in E. -/
theorem trialLength : Proof r.selected
    (.eq q.len (Laver.Arith.next (Laver.Arith.next (.add (.var 7) (.var 6))))) := by
  have h : Proof r.plan.localCtx (I.datum.finalAt r.plan.schedule.diagram).lift :=
    .hyp (.tail _ (.head _))
  have prefixAt : Proof r.plan.localCtx F.Internal.Prefix.enough.lift.lift := h.fst
  have line : Proof r.context F.Internal.Prefix.enough.lift.lift.lift :=
    (A.Outer.wk prefixAt).more _
  have active : Proof r.selected (.eq (.var 4) (Laver.Arith.next (.add (.var 7) (.var 6)))) :=
    (A.Outer.wk (line.more I.Lines.active)).more _
  exact A.Outer.Order.congrS active

/-- In order, m+2+162 ≤ k, 165 ≤ k and lastIndex k 8 ≤ len.
Legality and range at that very k remain part of permitted. -/
def timing : Form 9 :=
  .and (.neg (.lt (.var 0) G.UnitPA.Coded.start.lift))
    (.and (.neg (.lt (.var 0) (.num 165)))
      (.neg (.lt q.len.lift (I.Query.lastIndex (.var 0) (.num 8)))))

theorem timingNeeded (window : Proof r.selected available) :
    Proof r.selected (.ex timing) := by
  apply Proof.exE window
  have h := Proof.here permitted (raiseCtx r.selected)
  have keep : Proof (permitted :: raiseCtx r.selected) timing := .pair h.fst h.snd.fst
  exact D.Internal.repack keep

private def env (k : Nat) (σ : Fin (8+k) → M) (i : Fin 8) := σ (param k i)

omit [Ops M] in
private theorem pop (k : Nat) (σ : Fin (8+k) → M) (v : M) :
    env (k+1) (ext v σ) = env k σ := rfl

private theorem unaryAt (k : Nat) (σ : Fin (8+k) → M) (s : Form 9) (i : Fin (8+k)) :
    sat σ (Raw.one k s i) ↔ sat (ext (σ i) (env k σ)) s := by
  rw [Raw.one, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun v => sat v s)
  funext l
  refine Fin.cases ?_ (fun _ => ?_) l <;> rfl

private theorem binaryAt (k : Nat) (σ : Fin (8+k) → M) (s : Form 10) (i j : Fin (8+k)) :
    sat σ (Raw.two k s i j) ↔ sat (ext (σ i) (ext (σ j) (env k σ))) s := by
  rw [Raw.two, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun v => sat v s)
  funext l
  refine Fin.cases ?_ (fun t => ?_) l
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) t <;> rfl

/-- One falling row through x would also be a falling row through
one of its predecessors. All row quantifiers are internal. -/
private theorem closedUnderPredecessors (s : Form 10) (Γ : Context 8) :
    Proof Γ (.all (.imp (.all (.imp (Raw.two 2 s 0 1) (Raw.one 2 (Raw.well s) 0)))
      (Raw.one 1 (Raw.well s) 0))) := by
  apply I.consequence
  intro N ops pa ρ _
  simp only [sat, unaryAt 1, unaryAt 2, binaryAt 2, pop 0, pop 1]
  simp only [Raw.well, sat, sat_ex, sat_and, binaryAt 2, binaryAt 3, binaryAt 4,
    pop 0, pop 1, pop 2, pop 3]
  intro x h bad
  obtain ⟨z,hx,step⟩ := bad
  obtain ⟨y,hy,e⟩ := step x hx
  exact h y e ⟨z,hy,step⟩

theorem upward : a.WellFounded (r.qualified q) :=
  closedUnderPredecessors edge _

private theorem testCons {n : Nat} (σ : Fin n → M) (b : Form n) (bs : List (Form n)) :
    sat σ (tests (b :: bs)) ↔ sat σ b ∧ sat σ (tests bs) :=
  sat_and σ b (tests bs)

variable [IsPA M]

/-- Two lookups of one component have the same graph. -/
private theorem address {t z i j x : M} (u : Gets z i x) (v : Gets t j x) (y : M) :
    Gets z i y ↔ Gets t j y := by
  exact ⟨fun g => (gets_unique u g) ▸ v, fun g => (gets_unique v g) ▸ u⟩

private theorem pathAt (ρ : Fin 8 → M) (z : M) (hz : sat (ext z ρ) q.record) (b : M) :
    sat (ext b (ext z ρ)) route ↔ sat (ext b ρ) source.path := by
  change sat _ E.Coded.record at hz
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at hz
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at hz
  obtain ⟨s,h,n,d,p,x,l,v,u,w⟩ := hz
  let t : Fin 8 → M := ext s (ext h (ext n (ext d (ext p (ext x (ext l (ext v Fin.elim0)))))))
  let f : Fin 11 → M := ext s (ext h (ext n (ext d (ext x (ext (num 3) (ext (num 4)
    (ext p (ext l (ext (num 1) (ext (num 2) Fin.elim0))))))))))
  have trial : ρ 3 = A.Model.pack t := u
  have recEq : z = A.Model.pack f := w
  have eq (i : Fin 11) (j : Fin 8) (e : f i = t j) :
      ∀ y, Gets z (num i.val) y ↔ Gets (ρ 3) (num j.val) y := by
    rw [trial,recEq]
    have g := gets_pack f i
    rw [e] at g
    exact address g (gets_pack t j)
  change _ ↔ sat (ext b ρ) G.UnitPA.Coded.path
  simp only [route, G.UnitPA.Coded.path, hide, sat_ex, testCons, sat_read]
  refine exists_congr fun S => exists_congr fun N => exists_congr fun P =>
    exists_congr fun L => exists_congr fun y => ?_
  refine and_congr (eq 0 0 rfl S) (and_congr (eq 2 2 rfl N) (and_congr
    (eq 7 4 rfl P) (and_congr (eq 8 6 rfl L) (and_congr Iff.rfl (and_congr ?_ ?_)))))
  · rw [sat_sub]
    apply Iff.of_eq
    apply congrArg (fun σ => sat σ
      (G.UnitPA.Coded.orbit (.var 4) (.var 3) (.var 2)
        (G.UnitPA.Coded.index (.var 6)) (.var 0) (.var 5) : Form 14))
    funext i
    refine Fin.cases ?_ (fun i1 => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i2 => ?_) i1
    · rfl
    refine Fin.cases ?_ (fun i3 => ?_) i2
    · rfl
    refine Fin.cases ?_ (fun i4 => ?_) i3
    · rfl
    refine Fin.cases ?_ (fun i5 => ?_) i4
    · rfl
    refine Fin.cases ?_ (fun i6 => ?_) i5 <;> rfl
  · exact iff_of_true (Eq.refl _) (Eq.refl _)

private theorem cutAt (ρ : Fin 8 → M) (z : M) (hz : sat (ext z ρ) q.record) (y : M) :
    sat (ext y (ext z ρ)) cut ↔ sat (ext y ρ) source.old := by
  rw [cut, sat_ex, source.old_spec]
  refine exists_congr fun b => ?_
  rw [sat_and, I.sat_skip, G.UnitPA.first_spec, G.UnitPA.first_spec]
  refine and_congr (and_congr (pathAt ρ z hz b) ?_) ?_
  · constructor
    · exact fun u t ht g => u t ht ((pathAt ρ z hz t).mpr g)
    · exact fun u t ht g => u t ht ((pathAt ρ z hz t).mp g)
  · rw [← source.swap_spec ρ b y, sat_sub]
    apply Iff.of_eq
    apply congrArg (fun σ => sat σ (source.below.sub G.UnitPA.Data.swap))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

omit [IsPA M] in
private theorem zeroPair {n : Nat} (σ : Fin n → M) (p : Form (n+2)) :
    sat σ ((p.inst (.num 0)).inst (.num 0)) ↔
      sat (ext (num 0) (ext (num 0) σ)) p := by
  rw [sat_inst,sat_inst] <;> rfl

omit [IsPA M] in
private theorem zeroTest (σ : Fin 13 → M) (hx : σ 2 = num 0) (hy : σ 1 = num 0)
    (h : sat σ E.Coded.gate) : sat σ E.Coded.compareAt := by
  simp only [E.Coded.gate, E.Coded.compareAt, E.Coded.usingZ, E.Coded.lookup,
    hide, sat_ex, sat_and] at h ⊢
  obtain ⟨S,H,N,B,P,X,L,R,trial,recEq,_⟩ := h
  refine ⟨S,H,N,B,P,X,L,R,trial,recEq,?_⟩
  intro neg
  have bots : sat (ext R (ext L (ext X (ext P (ext B (ext N (ext H (ext S σ))))))))
      (.and (.eq (.var 10) (.num 0)) (.eq (.var 9) (.num 0))) :=
    (sat_and ..).mpr ⟨hx,hy⟩
  exact (neg bots).elim

def replies : Form 9 :=
  .all (.all (.all (.imp (I.Query.insertRecord q.scope) (.iff q.read q.guard))))

private theorem response {Γ : Context 8} (domain : q.Domain Γ)
    (ρ : Fin 8 → M) (ctx : SatCtx ρ Γ) (z k : M)
    (hz : sat (ext z ρ) q.record) (ans : sat (ext z ρ) replies)
    (hk : sat (ext k ρ) permitted) : sat (ext z ρ) found := by
  let o : M := num 0
  let σ := ext o (ext o (ext k (ext z ρ)))
  have sc : sat σ (I.Query.insertRecord q.scope) :=
    (G.UnitPA.Data.insert q.scope ρ k o o z).mpr
      ((zeroPair (ext k ρ) q.scope).mp ((sat_and ..).mp hk).2)
  have start := ((raise_iff z).mpr ctx).cons hz
  have qry : SatCtx σ (q.queryCtx Γ) :=
    ((raise_iff o).mpr ((raise_iff o).mpr ((raise_iff k).mpr start))).cons sc
  have inp := soundCtx domain σ (qry.cons (soundCtx (E.Coded.time Γ) σ qry))
  have test : sat σ (E.Coded.gate.inst (Laver.Arith.next (.var 2))) :=
    ((sat_and ..).mp ((sat_and ..).mp inp).2).2
  have yes : sat σ q.guard := by
    have g := (sat_inst ..).mp test
    change sat σ ((Form.and E.Coded.gate E.Coded.compareAt).inst (Laver.Arith.next (.var 2)))
    exact (sat_inst ..).mpr ((sat_and ..).mpr ⟨g,zeroTest _ rfl rfl g⟩)
  have read : sat σ q.read := ((sat_iff ..).mp (ans k o o sc)).mpr yes
  exact (sat_ex ..).mpr ⟨k,(sat_and ..).mpr
    ⟨(I.sat_skip ρ z k permitted).mpr hk,(zeroPair _ q.read).mpr read⟩⟩

def row : Form 9 :=
  .all (.iff (Raw.two 2 a.edge 0 1) (.ex (Raw.two 3 a.copy 0 1)))

private theorem rowAt (ρ : Fin 8 → M) (z : M) (hz : sat (ext z ρ) q.record)
    (ok : sat (ext z ρ) found) : sat (ext z ρ) row := by
  simp only [row, sat, sat_iff, sat_ex, binaryAt 2, binaryAt 3, pop 0, pop 1, pop 2]
  intro y
  change sat (ext y (ext z ρ)) edge ↔ ∃ x, sat (ext x (ext y ρ)) source.copy
  have recAt := (sat_lift (ext z ρ) y q.record).mpr hz
  rw [edge, sat_and]
  constructor
  · intro h
    have old := (cutAt ρ z hz y).mp ((sat_and ..).mp (h.1 recAt)).1
    exact ⟨y,(source.copy_spec ..).mpr ⟨old,rfl⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨old,eq⟩ := (source.copy_spec ρ x y).mp hx
    subst x
    have cutHere := (cutAt ρ z hz y).mpr old
    have foundHere := (sat_lift (ext z ρ) y found).mpr ok
    exact ⟨fun _ => (sat_and (ext y (ext z ρ)) cut found.lift).mpr
      ⟨cutHere,foundHere⟩,fun h => (h recAt).elim⟩

def certificate : Form 8 := .ex (.and q.record (.and replies (.and found row)))

/-- The original record, all its answers, the successful read and the
full image equation are certified under a single existential. -/
theorem sameRecord (domain : q.Domain r.selected) (window : Proof r.selected available) :
    Proof (r.qualified q) certificate := by
  apply I.consequence
  intro N ops pa ρ ctx
  have sel : SatCtx ρ r.selected := fun _ h => ctx _ (.tail _ h)
  have law : sat ρ (.ex (.and q.record replies)) := ctx _ (.head _)
  obtain ⟨z,hz⟩ := (sat_ex ..).mp law
  obtain ⟨recEq,ans⟩ := (sat_and ..).mp hz
  obtain ⟨k,hk⟩ := (sat_ex ρ permitted).mp (soundCtx window ρ sel)
  have read := response domain ρ sel z k recEq ans hk
  exact (sat_ex ..).mpr ⟨z,(sat_and ..).mpr ⟨recEq,(sat_and ..).mpr
    ⟨ans,(sat_and ..).mpr ⟨read,rowAt ρ z recEq read⟩⟩⟩⟩

theorem unitRow (domain : q.Domain r.selected) (window : Proof r.selected available) :
    a.Unit (r.qualified q) := by
  have h := sameRecord domain window
  change Proof _ (.ex row)
  apply Proof.exE h
  exact D.Internal.repack (Proof.here (.and q.record (.and replies (.and found row))) _).snd.snd.snd

end LTF.Endpoint
