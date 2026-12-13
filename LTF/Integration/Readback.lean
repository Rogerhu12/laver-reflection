import LTF.F.Fair
import LTF.F.Sweep
import LTF.F.Finite
import LTF.F.Block
import LTF.F.Group
import LTF.F.Packet
import LTF.F.Stages
import LTF.A.TruthEquation
import LTF.A.TruthPA
import LTF.F.Spine
import LTF.F.Selection
import LTF.F.Paths
import LTF.A.Decompose
import LTF.I.Dispatch
import LTF.F.Marks
import LTF.A.Order

/-! Joint test against the fixed scanner, trial and arithmetic payload. -/
namespace LTF.F.Joint
open Laver.Arith
open LTF.F.Internal
set_option maxRecDepth 4096

def entry : Form 12 := I.Trial.read (.var 6) (.var 1) (.var 0)
theorem reflectionSlots : I.datum.rfn = A.Outer.RFN I.fixedBackend := rfl
theorem payload : I.datum.payload = I.pieces.body := rfl
theorem level : Proof [] (.imp I.datum.trial Triple.Component.header) :=
  I.Trial.hasLevel
theorem code : Proof [] (.imp (Payload.widen I.pieces.header) Triple.Component.blockEq) := by
  apply Proof.intro
  exact A.Outer.Order.trans
    (Proof.here (Payload.widen I.pieces.header) [])
    (A.Outer.Unpack.adjust (.var 1) (.var 0))
theorem bound : I.datum.bound = Triple.Component.bound entry := rfl
theorem supply : PA (.imp D.Internal.Supply.dataSentence I.datum.supply) :=
  D.Internal.Supply.packTriple

def parameter : Form 8 := I.Trial.read (.var 6) (.var 1) (.var 0)

def digit : Form 3 := (A.getG (.var 0) (.var 1) (.var 2) : A.Bd 3).out.toForm
def cell : Form 9 := Paths.cells digit

def schedule (item : Form 5) (test : Form 8) : I.Schedule :=
  ⟨Selection.item item, Valuation.allNames test, Prefix.enough, Valuation.numeric test,
    Valuation.chain parameter cell⟩

variable (item : Form 5) (test : Form 8)

theorem length : (schedule item test).Length := Prefix.length

theorem order : OrderRules where
  wk := fun {_} {_} {_} h => A.Outer.wk h
  ltZ := fun {_} {_} t => A.Outer.ltZ t
  ltSplit := fun {_} {_} {_} {_} {_} h a b => A.Outer.ltSplit h a b

theorem items : (schedule item test).Items := Selection.items order item

theorem start : (schedule item test).Start :=
  Valuation.start I.datum (Selection.item item) test I.pieces
    (fun {_} {_} t => A.Outer.ltZ t)
    (Proof.here I.datum.fails [I.datum.accepted])

theorem readList : (schedule item test).ReadList :=
  Valuation.readList I.datum (Selection.item item) test I.pieces

theorem down : (schedule item test).Down :=
  Valuation.down parameter cell (fun {_} {_} {_} {_} h => A.Outer.ltStep h)

theorem zero : (schedule item test).Zero := Paths.zero parameter digit

theorem move : (schedule item test).Move :=
  Paths.move parameter digit (fun {_} {_} {_} {_} h => A.Outer.ltStep h)
    (fun {_} {_} t => A.Outer.ltSelf t)

namespace Decode
open LTF.A.Model

theorem completeOpen {n : Nat} {p : Form n}
    (h : ∀ (M : Type) [Ops M] [IsPA M] (e : Fin n → M), sat e p) :
    Proof [] p := by
  induction n with
  | zero =>
    apply LTF.A.Model.completeness
    intro M o a
    exact @h M o a Fin.elim0
  | succ n ih =>
    have d : Proof [] (Form.all p) := by
      apply ih
      intro M o a e
      rw [sat]
      intro x
      exact @h M o a (LTF.A.Model.ext x e)
    exact d.fresh

theorem completeCtx {n : Nat} {Γ : Context n} {p : Form n}
    (h : ∀ (M : Type) [Ops M] [IsPA M] (e : Fin n → M), SatCtx e Γ → sat e p) :
    Proof Γ p := by
  induction Γ generalizing p with
  | nil =>
    apply completeOpen
    intro M o a e
    exact @h M o a e (by simp [SatCtx])
  | cons q Γ ih =>
    have d : Proof Γ (Form.imp q p) := by
      apply ih
      intro M o a e he
      rw [sat]
      intro hq
      exact @h M o a e (he.cons hq)
    exact (d.more q).mp (Proof.here q Γ)

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

def lists (M : Type) [Ops M] [IsPA M] : Spine M where
  z := num 0
  s := S
  lt := lt
  add := add
  pair := pair
  drop := Drops
  get := Gets
  plusZero := add_zero
  zeroPlus := zero_add
  plusSucc := fun i k => (add_succ i k).trans (succ_add i k).symm
  noZero := not_lt_zero
  split := fun {_} {_} h => lt_succ.mp h
  root := fun {_} {_} h => drops_zero.mp h
  previous := by
    intro a i y h
    obtain ⟨x,_,_,hy,_,hd⟩ := drops_pair.mp h
    exact ⟨x,hd,y,hy,hd⟩
  unique := fun {_} {_} {_} {_} h k => gets_unique h k

theorem indexInd (a : M) : (lists M).Inducts ((lists M).positions a) := by
  have d := drops_def a
  have g := gets_def a
  have dp : Definable (fun t => ∀ u, Drops a t u →
      ∀ j, lt j t → ∃ v, Gets a j v) := by definable
  exact fun z s i => induction_on i dp z s

theorem reverseInd (a c l : M) : (lists M).Inducts ((lists M).back a c l) := by
  have d := drops_def a
  have g := drops_def c
  have dp : Definable (fun k => ∀ i, add i k = l →
      ∃ u, Drops a i u ∧ Drops c i u) := by definable
  exact fun z s i => induction_on i dp z s

theorem getAt (ρ : Fin n → M) (h k v : Term n) :
    sat ρ (Paths.get digit h k v) ↔ Gets (val ρ h) (val ρ k) (val ρ v) := by
  rw [Paths.get, digit, ← A.Bd.out_toFm, sat_sub, ← bv, bv_get]
  rfl

def ChainAt (h x : M) : Prop :=
  Gets h (num 0) (num 0) ∧
    ∀ i, lt i x → ∀ y, Gets h i y → Gets h (S i) (S y)

theorem history (ρ : Fin n → M) (h k : Term n) :
    sat ρ (Paths.path digit h k) ↔ ChainAt (val ρ h) (val ρ k) := by
  simp only [Paths.path, sat_and, getAt, Paths.edge, sat, Laver.Arith.next,
    val_lift, val, ChainAt, S, ext_zero] <;> rfl

theorem readParameter (ρ : Fin 6 → M) (j x : M) (got : Gets (ρ 4) j x)
    (p : sat ρ (.all (.all (Valuation.chain parameter cell).correct))) :
    ∀ h, ChainAt h x → Gets h x x := by
  rw [sat] at p
  have r := p j
  rw [sat] at r
  have atX := r x
  change sat (ext x (ext j ρ)) (.imp (Valuation.active parameter) (Trace.diag cell)) at atX
  rw [sat] at atX
  have a : sat (ext x (ext j ρ)) (Valuation.active parameter) := by
    rw [Valuation.active, sat]
    intro y
    rw [sat]
    have e : sat (ext y (ext x (ext j ρ))) (skip parameter) ↔ Gets (ρ 4) j y := by
      change sat (ext y (ext x (ext j ρ))) ((Paths.get digit (.var 6) (.var 1) (.var 0) (n := 8)).sub
        (Sub.shift 7).up) ↔ _
      rw [Paths.get_sub, getAt]
      rfl
    intro hy
    change ¬lt y x
    rw [gets_unique (e.mp hy) got]
    exact lt_irrefl _
  have final := atX a
  rw [Trace.diag, cell, sat_inst, Paths.cells, Paths.track, sat] at final
  intro h ph
  have f := final h
  rw [sat, history, getAt] at f
  exact f ph

/-- Data from local numeral and list readings. The suffix c is a new
variable. Neither the history endpoints nor c are identified in advance. -/
def HistoryData (ρ : Fin 6 → M) (t : M) : Prop :=
  ∃ c l, Drops (ρ 0) t c ∧ Drops (ρ 4) l (num 0) ∧ Drops c l (num 0) ∧
    ∀ j x, Gets (ρ 4) j x → ∃ v h, Gets c j v ∧ ChainAt h x ∧ Gets h x v

theorem recover (ρ : Fin 6 → M) (t : M) (h : HistoryData ρ t)
    (p : sat ρ (.all (.all (Valuation.chain parameter cell).correct))) :
    Drops (ρ 0) t (ρ 4) := by
  obtain ⟨c,l,w,a,b,ends⟩ := h
  exact (lists M).suffix (reverseInd _ _ _) a b w ChainAt ends
    (fun j x hx => readParameter ρ j x hx p)

theorem headAt (ρ : Fin 8 → M) :
    sat ρ (Payload.widen I.pieces.header) ↔ ρ 7 = pair (ρ 1) (ρ 0) := by
  change sat ρ (.eq (.var 7) (A.Outer.Unpack.rawPair (.var 1) (.var 0))) ↔ _
  rw [sat]
  have e := sound (A.Outer.Unpack.adjust (Γ := []) (.var 1) (.var 0)) ρ
  rw [sat] at e
  rw [e]
  rfl

theorem suffixAt (ρ : Fin 8 → M) :
    sat ρ (Payload.widen I.pieces.suffix) ↔ Drops (ρ 2) (ρ 1) (ρ 6) := by
  let p : A.Bd 5 := A.dropG (.var 4) (.var 1) (.var 3)
  let s : Sub 5 6 := (A.Outer.three (.var 3) (.var 2) (.var 0) : Sub 3 4).up.up
  change sat ρ (Payload.widen (p.toFm.out.sub s)) ↔ _
  rw [Payload.widen, sat_sub, sat_sub, sat_sub, ← bv]
  unfold p
  rw [bv_drop]
  rfl

theorem matrixAt (ρ : Fin 8 → M) :
    sat ρ (Payload.widen I.pieces.matrix) ↔ A.Model.Holds (ρ 0) (ρ 2) := by
  let p : A.Fm 5 := A.truthBdG (.var 0) (.var 4)
  let s : Sub 5 6 := (A.Outer.three (.var 3) (.var 2) (.var 0) : Sub 3 4).up.up
  change sat ρ (Payload.widen (p.out.sub s)) ↔ _
  rw [Payload.widen, sat_sub, sat_sub, sat_sub]
  unfold p
  rw [sat_truthBdG]
  rfl

def Histories : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N),
    SatCtx ρ (schedule item test).atList → ∀ t m, ρ 5 = pair t m → HistoryData ρ t

theorem tail (h : Histories item test) : (schedule item test).Tail := by
  apply completeCtx
  intro N o a ρ ctx
  change sat ρ (.imp (.all (.all (Valuation.chain parameter cell).correct))
    I.pieces.suffixes)
  rw [sat, Payload.Pieces.suffixes, sat]
  intro p t
  rw [sat]
  intro m
  rw [sat, headAt, suffixAt]
  intro eq
  exact recover ρ t (@h N o a ρ ctx t m eq) p

open D.Internal.Supply (hide slots trial trial3 trial4 trial5 pad)

theorem unpack (n k : Nat) (p : Form (n+k)) (ρ : Fin n → M)
    (h : sat ρ (hide n k p)) :
    ∃ η : Fin (n+k) → M, sat η p ∧
      ∀ i, val η (D.Internal.Supply.raise n k i) = ρ i := by
  induction k with
  | zero => exact ⟨ρ,h,fun _ => rfl⟩
  | succ k ih =>
    rw [hide] at h
    obtain ⟨η,hη,e⟩ := ih (.ex p) h
    obtain ⟨x,hx⟩ := (sat_ex ..).mp hη
    refine ⟨ext x η,hx,fun i => ?_⟩
    rw [D.Internal.Supply.raise, val_lift, e]

/-- The trial code and its length parameter both survive elimination
of D's field binders. No application of standard-model soundness. -/
theorem trialFields (s : I.Schedule) (ρ : Fin 6 → M) (h : SatCtx ρ s.atList) :
    ∃ η : Fin 33 → M, sat η slots.checked ∧ η 31 = ρ 1 ∧ η 32 = ρ 2 := by
  have pr : Proof s.atList I.datum.trial.lift :=
    ((Proof.here (I.datum.finalAt s.diagram).lift _).more _).snd.fst.fst
  have p := soundCtx pr ρ h
  change sat ρ trial5.lift at p
  rw [Form.lift, sat_sub, trial5, sat_sub, trial4, sat_sub, trial3, pad, sat_sub,
    trial] at p
  obtain ⟨η,hη,e⟩ := unpack 2 31 slots.checked _ p
  exact ⟨η,hη,e 0,e 1⟩

theorem cap (η : Fin 33 → M) (h : sat η slots.checked) :
    ∃ rest, η 31 = pair (η 26) rest ∧ lt (η 23) (η 26) := by
  have facts := (sat_and ..).mp h
  have out := (sat_and ..).mp facts.1
  have w := (sat_and ..).mp facts.2
  have lim := ((sat_and ..).mp ((sat_and ..).mp ((sat_and ..).mp w.2).2).2).2
  let f := slots
  let rest := D.Internal.consT f.w.H (D.Internal.consT f.w.M
    (D.Internal.consT f.B (D.Internal.consT f.w.P (D.Internal.consT f.X f.w.pairCode))))
  exact ⟨val η rest,out.1,lim⟩

/-- A local eligibility check uses the initial column head. The 31
hidden fields are from the trial evaluated at r and the requested i. -/
def Eligible : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N),
    SatCtx ρ (schedule item test).atList →
    ∀ η : Fin 33 → N, sat η slots.checked → η 31 = ρ 1 → η 32 = ρ 2 →
    ∀ t m, ρ 5 = pair t m → ∀ j v, lt j t → Gets (ρ 0) j v → lt v (η 23)

theorem bounded (ρ : Fin 6 → M) (s rest t m : M)
    (r : ρ 1 = pair s rest) (b : ρ 5 = pair t m)
    (g : ∀ j, lt j t → ∃ v, lt v s ∧ Gets (ρ 0) j v) :
    sat ρ I.witnessBound := by
  change sat ρ (Triple.Component.bound entry)
  rw [Triple.Component.bound, sat_ex]
  refine ⟨s,(sat_ex ..).mpr ⟨rest,(sat_ex ..).mpr ⟨t,(sat_ex ..).mpr
    ⟨m,(sat_and ..).mpr ⟨r,(sat_and ..).mpr ⟨b,?_⟩⟩⟩⟩⟩⟩
  rw [Triple.Component.entries, sat]
  intro j
  rw [sat]
  intro hj
  obtain ⟨v,hv,gv⟩ := g j hj
  rw [sat_ex]
  refine ⟨v,(sat_and ..).mpr ⟨hv,?_⟩⟩
  exact (getAt _ (.var 6) (.var 1) (.var 0) (n := 12)).mpr gv

theorem small (hist : Histories item test) (elig : Eligible item test)
    (body : (schedule item test).Matrix) : (schedule item test).Small := by
  apply completeCtx
  intro N o a ρ ctx
  obtain ⟨η,ok,hr,hi⟩ := trialFields (schedule item test) ρ ctx
  obtain ⟨rest,e,hlt⟩ := cap η ok
  have parsed : sat ρ I.pieces.reading := soundCtx body ρ ctx
  rw [Payload.Pieces.reading, sat_ex] at parsed
  obtain ⟨t,ht⟩ := parsed
  rw [sat_ex] at ht
  obtain ⟨m,hm⟩ := ht
  rw [sat_and, headAt] at hm
  have eq : ρ 5 = pair t m := hm.1
  obtain ⟨c,_,drop,_,_,_⟩ := @hist N o a ρ ctx t m eq
  exact bounded ρ (η 26) rest t m (hr.symm.trans e) eq
    ((lists N).prefixBound (indexInd _) drop
      (@elig N o a ρ ctx η ok hr hi t m eq) (fun _ hv => lt_trans hv hlt))

theorem hidden (n k : Nat) (p : Form (n+k)) (ρ : Fin n → M) :
    sat ρ (hide n k p) ↔ ∃ η : Fin k → M, sat (join ρ η) p := by
  induction k with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ k ih =>
    rw [hide, ih]
    constructor
    · rintro ⟨η,h⟩
      obtain ⟨x,hx⟩ := (sat_ex ..).mp h
      exact ⟨ext x η,hx⟩
    · rintro ⟨η,h⟩
      exact ⟨fun i => η i.succ,(sat_ex ..).mpr ⟨η 0,h⟩⟩

/-- Open the actual fields locally, identify both live coordinates
and check the numerical label against the first column head. -/
def qualifies : Form 12 :=
  hide 12 33 (.and (slots.checked.sub (fun i => .var (slot (k := 12) i)))
    (.and (.eq (.var 31) (.var 40)) (.and (.eq (.var 32) (.var 41))
      (.lt (.var 33) (.var 23)))))

theorem qualifies_iff (ρ : Fin 12 → M) :
    sat ρ qualifies ↔ ∃ η : Fin 33 → M, sat η slots.checked ∧
      η 31 = ρ 7 ∧ η 32 = ρ 8 ∧ lt (ρ 0) (η 23) := by
  rw [qualifies, hidden]
  apply exists_congr
  intro η
  have e : (fun i : Fin 33 => val (join ρ η) (.var (slot (k := 12) i))) = η :=
    funext (fun i => join_slot ρ η i)
  rw [sat_and, sat_sub, e, sat_and, sat_and]
  rfl

def plan : I.Plan := ⟨item,test,cell,qualifies⟩

theorem plan_eq : (plan item test).schedule = schedule item test := rfl

theorem pop {p : Form n} {Γ : Context n} {ρ : Fin n → M}
    (h : SatCtx ρ (p :: Γ)) : SatCtx ρ Γ :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem shrink {Γ : Context n} {ρ : Fin (n+1) → M}
    (h : SatCtx ρ (raiseCtx Γ)) : SatCtx (fun i => ρ i.succ) Γ := by
  intro p hp
  have a := h _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  rw [Form.lift,sat_sub] at a
  exact a

def outer (ρ : Fin 10 → M) : Fin 6 → M := fun i => ρ i.succ.succ.succ.succ

theorem fixedAt {Γ : Context 6} {ρ : Fin 10 → M}
    (h : SatCtx ρ (Triple.Component.fixed Γ)) :
    SatCtx (outer ρ) Γ ∧ ρ 5 = pair (ρ 3) (ρ 2) ∧ ρ 9 = pair (ρ 1) (ρ 0) := by
  unfold Triple.Component.fixed at h
  have inner := shrink (shrink (pop h))
  exact ⟨shrink (shrink (pop inner)),inner _ (List.mem_cons_self ..),
    h _ (List.mem_cons_self ..)⟩

theorem initial : (plan item test).Initial := by
  apply completeCtx
  intro N o a ρ ctx
  obtain ⟨_,hr,_⟩ := fixedAt ctx
  change sat ρ (.all (.all (.imp qualifies Triple.Component.range)))
  rw [sat]
  intro j
  rw [sat]
  intro v
  rw [sat, qualifies_iff]
  rintro ⟨η,ok,r,_,hv⟩
  obtain ⟨rest,eq,cut⟩ := cap η ok
  have e : η 26 = ρ 3 := (pair_inj (eq.symm.trans (r.trans hr))).1
  change lt v (ρ 3)
  rw [← e]
  exact lt_trans hv cut

theorem names (hist : Histories item test) (elig : Eligible item test) :
    (plan item test).Names := by
  apply completeCtx
  intro N o a ρ ctx
  obtain ⟨atVal,_,hb⟩ := fixedAt ctx
  obtain ⟨η,ok,hr,hi⟩ := trialFields (schedule item test) (outer ρ) atVal
  obtain ⟨_,_,d,_,_,_⟩ := @hist N o a (outer ρ) atVal (ρ 1) (ρ 0) hb
  change sat ρ (.all (.imp Triple.Component.requested (.ex (.and entry qualifies))))
  rw [sat]
  intro j
  rw [sat]
  intro hj
  obtain ⟨v,hv⟩ := (lists N).positionsOfDrop (indexInd _) _ _ d j hj
  have he := @elig N o a (outer ρ) atVal η ok hr hi (ρ 1) (ρ 0) hb j v hj hv
  rw [sat_ex]
  refine ⟨v,(sat_and ..).mpr ⟨?_,(qualifies_iff ..).mpr ⟨η,ok,hr,hi,he⟩⟩⟩
  exact (getAt (ext v (ext j ρ)) (.var 6) (.var 1) (.var 0)).mpr hv

def diagramBits (M : Type) [Ops M] [IsPA M] : Marks M where
  z := num 0
  succ := S
  lt := lt
  pair := pair
  node := node
  bit := mark
  term := TB
  trans := fun {_} {_} {_} h k => lt_trans h k
  weak := fun {_} {_} h => lt_succ.mpr (.inl h)
  left := node_left
  right := node_right

theorem rowInd (B p q s u : M) :
    (diagramBits M).BelowInduction ((diagramBits M).row B p q s u) := by
  have defRow : Definable (fun c => ∀ a, lt c B → lt a B → mark p c a →
      mark s c a ∧ (mark u c a ↔ mark q c a)) := by
    unfold Definable
    repeat' first
      | apply dp_mark
      | apply dt_var
      | apply dt_const
      | apply dp_lt
      | apply dp_and
      | apply dp_iff
      | apply dp_imp
      | apply dp_all
  exact fun step c => strong_induction_on c defRow step

theorem truth {B p q c z : M} (localChecks : (diagramBits M).checked B p q)
    (hc : lt c B) (hz : lt z B) (seen : mark p c z) (yes : mark q c z) :
    A.Model.Holds c z := by
  refine ⟨B,hc,hz,?_⟩
  intro s _ u _ cl
  have out := (diagramBits M).transfer localChecks (s := s) (u := u) cl
    (rowInd B p q s u) c z hc hz seen
  exact ⟨out.1,out.2.mpr yes⟩

/-- Read the two masks of the very same auxiliary assignment u.
The first three positions of u are reserved for B,p,q. -/
def Loaded (ρ : Fin 6 → M) (u : M) : Prop :=
  sat (ext u ρ) ((Valuation.passes test).sub (Valuation.exchange 5))

def Masks (u B p q : M) : Prop :=
  ∃ rest, u = pair B (pair p (pair q rest))

def Roots : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N),
    SatCtx ρ (schedule item test).atList → ∀ u, Loaded test ρ u →
    ∃ B p q t m, Masks u B p q ∧ ρ 5 = pair t m ∧
      lt m B ∧ lt (ρ 0) B ∧ mark p m (ρ 0) ∧ mark q m (ρ 0)

def Steps : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N),
    SatCtx ρ (schedule item test).atList → ∀ u, Loaded test ρ u →
    ∀ B p q, Masks u B p q → (diagramBits N).checked B p q

theorem matrix (root : Roots item test) (step : Steps item test) :
    (plan item test).Matrix := by
  apply completeCtx
  intro N o a ρ ctx
  have loaded : sat ρ (Valuation.numeric test) :=
    ctx _ (List.mem_cons_self ..)
  rw [Valuation.numeric, sat_ex] at loaded
  obtain ⟨u,hu⟩ := loaded
  obtain ⟨B,p,q,t,m,mask,b,hc,hz,visit,yes⟩ := @root N o a ρ ctx u hu
  have h := truth (@step N o a ρ ctx u hu B p q mask) hc hz visit yes
  change sat ρ I.pieces.reading
  rw [Payload.Pieces.reading, sat_ex]
  refine ⟨t,(sat_ex ..).mpr ⟨m,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩
  · exact (headAt _).mpr b
  · exact (matrixAt _).mpr h

/-- Extensionality by the first slot of a vector. -/
theorem coordinate {T : Type} {n : Nat} {f g : Fin (n+1) → T} (h : f 0 = g 0)
    (r : (fun j : Fin n => f j.succ) = (fun j : Fin n => g j.succ)) : f = g := by
  funext i
  refine Fin.cases h (fun j => ?_) i
  exact congrFun r j

theorem emptyEq {T : Type} {f g : Fin 0 → T} : f = g :=
  funext (fun i => Fin.elim0 i)

theorem stableAt (run test : Form 8) (ρ : Fin 4 → M) (j : M)
    (h : sat (ext j ρ) (Stages.stable run test)) :
    Cutoff.Large (fun k => sat (ext j (ext k ρ)) (Stages.check run test)) := by
  rw [Stages.stable, sat_ex] at h
  obtain ⟨l,q⟩ := h
  rw [sat] at q
  refine ⟨l,fun k hk => ?_⟩
  have r := q k
  rw [sat] at r
  have v := r hk
  rw [sat_sub] at v
  have e : (fun i => val (ext k (ext l (ext j ρ))) (Stages.stageAt i)) =
      ext j (ext k ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e] at v
  exact v

theorem collectAt (run test : Form 8) (ρ : Fin 4 → M)
    (each : ∀ j, lt j (ρ 0) → sat (ext j ρ) (Stages.stable run test)) :
    Cutoff.Large (fun k => ∀ j, lt j (ρ 0) →
      sat (ext j (ext k ρ)) (Stages.check run test)) := by
  let Q := fun j k => sat (ext j (ext k ρ)) (Stages.check run test)
  have d : Definable₂ Q := by
    apply Cutoff.dp_sat (n := 2) (Stages.check run test) (fun e => ext (e 0) (ext (e 1) ρ))
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact dt_var 0
    · refine Fin.cases ?_ (fun l => ?_) j
      · exact dt_var 1
      · exact dt_const (ρ l)
  let P := fun j k => lt j (ρ 0) → Q j k
  have dp : Definable₂ P := by
    change DP (n := 2) (fun e => lt (e 0) (ρ 0) → Q (e 0) (e 1))
    exact dp_imp (dp_lt (dt_var 0) (dt_const (ρ 0))) d
  have h : ∀ j, Cutoff.Large (P j) := by
    intro j
    by_cases hj : lt j (ρ 0)
    · exact (stableAt run test ρ j (each j hj)).map (fun _ q _ => q)
    · exact ⟨num 0,fun _ _ he => (hj he).elim⟩
  exact (Cutoff.collect (ρ 0) P dp h).map (fun _ a j hj => a j hj hj)

theorem atGroup (run test : Form 8) (ρ : Fin 4 → M) (j k r u z : M)
    (rule : sat (ext j (ext k ρ)) (Stages.check run test))
    (real : sat (ext z (ext u (ext r (ext k ρ)))) run) :
    sat (ext j (ext z (ext u (ext r ρ)))) test := by
  let env := ext z (ext u (ext r (ext j (ext k ρ))))
  have a : (fun i => val env (Stages.source i)) = ext z (ext u (ext r (ext k ρ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  have b : (fun i => val env (Stages.target i)) = ext j (ext z (ext u (ext r ρ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [Stages.check,sat] at rule
  have f := rule r
  rw [sat] at f
  have g := f u
  rw [sat] at g
  have h : sat env (.imp (run.sub Stages.source) (test.sub Stages.target)) := g z
  rw [sat, sat_sub, sat_sub, a, b] at h
  exact h real

/-- Choose one stage strictly after the common cutoff, and open
its three witnesses only once. -/
theorem simultaneous (run : Form 8)
    (live : Proof I.Schedule.bad (Stages.live I.datum run))
    (each : Proof I.Schedule.bad (Stages.points run test)) :
    Proof I.Schedule.bad (.all (.ex (schedule item test).batch.cover)) := by
  apply completeCtx
  intro N o a ρ ctx
  have l := soundCtx live ρ ctx
  have h := soundCtx each ρ ctx
  rw [Stages.live, sat] at l
  rw [Stages.points, sat] at h
  rw [sat]
  intro i
  let e := ext i ρ
  have one : ∀ j, lt j (e 0) → sat (ext j e) (Stages.stable run test) := by
    have hi := h i
    rw [sat] at hi
    intro j
    exact hi j
  obtain ⟨L,past⟩ := collectAt run test e one
  let k := S L
  have allAt := past k (lt_succ_self L)
  have atI := l i
  rw [sat] at atI
  have atK := atI k
  rw [sat_ex] at atK
  obtain ⟨r,hr⟩ := atK
  rw [sat_ex] at hr
  obtain ⟨u,hu⟩ := hr
  rw [sat_ex] at hu
  obtain ⟨z,hz⟩ := hu
  rw [sat_and] at hz
  have trialOK := hz.1
  rw [sat_sub] at trialOK
  have same : (fun j => val (ext z (ext u (ext r (ext k e)))) (Stages.oldSlots j)) =
      ext r e := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  change sat (fun j => val (ext z (ext u (ext r (ext k e)))) (Stages.oldSlots j))
    (.and I.datum.trial (.neg I.datum.hit)) at trialOK
  rw [same] at trialOK
  change sat e (.ex (.and (.and I.datum.trial (.neg I.datum.hit)) (Valuation.allNames test)))
  rw [sat_ex]
  refine ⟨r,(sat_and ..).mpr ⟨trialOK,?_⟩⟩
  rw [Valuation.allNames,sat_ex]
  refine ⟨u,(sat_ex ..).mpr ⟨z,?_⟩⟩
  rw [Valuation.passes,sat]
  intro j
  rw [sat]
  intro hj
  exact atGroup run test e j k r u z (allAt j hj) hz.2

theorem extend (run : Form 8)
    (live : Proof I.Schedule.bad (Stages.live I.datum run))
    (yes : Proof I.Schedule.bad (Stages.selected item run test))
    (no : Proof I.Schedule.bad (Stages.missed item run test)) :
    (plan item test).Extend :=
  Stages.merge (schedule item test).batch (simultaneous item test run live
    (Stages.every order item run test yes no))

def graphs : Cells.Graphs where
  bit := (A.Formation.markG (.var 0) (.var 1) (.var 2) : A.Bd 3).toFm.out
  term := (A.TEval.boundedG (.var 0) (.var 1) (.var 2) (.var 3) : A.Bd 4).toFm.out

theorem signAt (ρ : Fin n → M) (s c v : Term n) :
    sat ρ (Cells.bit graphs s c v) ↔ mark (val ρ s) (val ρ c) (val ρ v) := by
  change sat ρ ((A.Formation.markG (.var 0) (.var 1) (.var 2) : A.Bd 3).toFm.out.sub
    (Paths.args s c v)) ↔ _
  rw [sat_sub, ← bv, bv_mark]
  rfl

theorem termAt (ρ : Fin n → M) (b c a v : Term n) :
    sat ρ (Cells.term graphs b c a v) ↔ TB (val ρ b) (val ρ c) (val ρ a) (val ρ v) := by
  change sat ρ ((A.TEval.boundedG (.var 0) (.var 1) (.var 2) (.var 3) : A.Bd 4).toFm.out.sub
    (Cells.four b c a v)) ↔ _
  rw [sat_sub, ← bv, bv_tb]
  rfl

theorem eitherAt (ρ : Fin n → M) (p q : Form n) :
    sat ρ (Cells.either p q) ↔ sat ρ p ∨ sat ρ q := by
  rw [Cells.either,sat,sat]
  exact Classical.or_iff_not_imp_left.symm

theorem inspectAt (ρ : Fin 5 → M) :
    sat ρ (Cells.inspect graphs) ↔
      (diagramBits M).localStep (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) := by
  simp only [Cells.inspect, eitherAt, Cells.bottom, Cells.atomic, Cells.binary,
    Cells.quantify, Cells.child, Cells.ready, sat_and, sat_ex, sat_iff, signAt,
    termAt, sat, val, ext_zero] <;> rfl

theorem tableAt (ρ : Fin 3 → M) :
    sat ρ (Cells.table graphs) ↔ (diagramBits M).checked (ρ 0) (ρ 1) (ρ 2) := by
  simp only [Cells.table, sat, signAt, sat_sub, inspectAt, val] <;> rfl

/-- A proof over six arbitrary open slots. No stage, model or
reflection hypothesis is needed to justify the mask check. -/
theorem fromCells :
    Proof [] (.imp (Cells.evidence graphs) I.matrixOK) := by
  apply completeOpen
  intro N o a ρ
  rw [sat]
  intro h
  simp only [Cells.evidence, sat_ex, sat_and, signAt, sat, Paths.get, sat_sub,
    tableAt, val] at h
  obtain ⟨B,p,q,t,m,hb,hc,hz,seen,yes,ok⟩ := h
  have checked : (diagramBits N).checked B p q := ok
  have k : A.Model.Holds m (ρ 0) := truth checked hc hz seen yes
  change sat ρ I.pieces.reading
  rw [Payload.Pieces.reading,sat_ex]
  refine ⟨t,(sat_ex ..).mpr ⟨m,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩
  · exact (headAt _).mpr hb
  · exact (matrixAt _).mpr k

def del : Form 3 := (A.dropG (.var 0) (.var 1) (.var 2) : A.Bd 3).toFm.out

def observations : Form 6 := Packet.reads graphs digit del qualifies

theorem dropAt (ρ : Fin n → M) (z t c : Term n) :
    sat ρ (Paths.get del z t c) ↔ Drops (val ρ z) (val ρ t) (val ρ c) :=
  sat_suffix ρ z t c

theorem historiesAt (ρ : Fin 6 → M) :
    sat ρ (Packet.histories digit del) ↔
      ∀ t m, ρ 5 = pair t m → HistoryData ρ t := by
  simp only [Packet.histories, Triple.Component.blockEq, Packet.ends,
    sat_ex, sat_and, sat, dropAt, getAt, history, val, HistoryData] <;> rfl

/-- Even the qualification test opens its own witnesses. Pair
injectivity recovers the originally fixed level for every digit. -/
theorem labelAt (ρ : Fin 6 → M) (p : sat ρ (Packet.labels digit qualifies))
    (s rest t m : M) (r : ρ 1 = pair s rest) (b : ρ 5 = pair t m)
    (j v : M) (hj : lt j t) (hv : Gets (ρ 0) j v) : lt v s := by
  simp only [Packet.labels, sat, getAt, qualifies_iff, val] at p
  obtain ⟨η,hη,codeR,_,small⟩ := p s rest t m r b j v hj hv
  obtain ⟨a,ha,capU⟩ := cap η hη
  have eq : η 26 = s := (pair_inj (ha.symm.trans (codeR.trans r))).1
  rw [← eq]
  exact lt_trans small capU

theorem packetTail (ρ : Fin 6 → M) (h : sat ρ (Packet.histories digit del)) :
    sat ρ I.pieces.suffixes := by
  have allChains : Proof ([] : Context 6)
      (.all (.all (Valuation.chain parameter cell).correct)) :=
    Paths.all parameter digit (fun {_} {_} {_} {_} a => A.Outer.ltStep a)
      (fun {_} {_} t => A.Outer.ltSelf t)
  rw [Payload.Pieces.suffixes,sat]
  intro t
  rw [sat]
  intro m
  rw [sat,headAt,suffixAt]
  intro eq
  exact recover ρ t ((historiesAt ρ).mp h t m eq) (sound allChains ρ)

theorem packetBound (ρ : Fin 6 → M) (d : sat ρ I.datum.trial.lift)
    (h : sat ρ (Packet.histories digit del)) (p : sat ρ (Packet.labels digit qualifies))
    (body : sat ρ I.pieces.reading) : sat ρ I.witnessBound := by
  have first := sound (Triple.Component.up level) ρ
  change sat ρ (.imp I.datum.trial.lift Triple.Component.header.lift) at first
  rw [sat] at first
  have trialHead := first d
  change sat ρ (.ex (.and (.ex Triple.Component.trialEq) (.lt (.num 0) (.var 0)))) at trialHead
  rw [sat_ex] at trialHead
  obtain ⟨s,hs⟩ := trialHead
  rw [sat_and,sat_ex] at hs
  obtain ⟨rest,hr⟩ := hs.1
  rw [Payload.Pieces.reading,sat_ex] at body
  obtain ⟨t,ht⟩ := body
  rw [sat_ex] at ht
  obtain ⟨m,hm⟩ := ht
  rw [sat_and,headAt] at hm
  have hb : ρ 5 = pair t m := hm.1
  obtain ⟨_,_,drop,_,_,_⟩ := (historiesAt ρ).mp h t m hb
  apply bounded ρ s rest t m hr hb
  intro j hj
  obtain ⟨v,hv⟩ := (lists M).positionsOfDrop (indexInd _) _ _ drop j hj
  exact ⟨v,labelAt ρ p s rest t m hr hb j v hj hv,hv⟩

theorem readSame :
    Proof [observations,I.datum.trial.lift]
      (.and I.datum.bound (skip (skip I.datum.payload))) := by
  let Γ : Context 6 := [observations,I.datum.trial.lift]
  have h : Proof Γ (Packet.reads graphs digit del qualifies) := .here _ _
  have body : Proof Γ I.pieces.reading := fromCells.closed.mp h.fst
  have params : Proof Γ I.pieces.suffixes := by
    apply completeCtx
    intro N o a ρ ctx
    exact packetTail ρ (soundCtx h.snd.fst ρ ctx)
  have small : Proof Γ I.witnessBound := by
    apply completeCtx
    intro N o a ρ ctx
    have d : sat ρ I.datum.trial.lift := ctx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact packetBound ρ d (soundCtx h.snd.fst ρ ctx) (soundCtx h.snd.snd ρ ctx)
      (soundCtx body ρ ctx)
  have joinBody : Proof Γ (.imp I.pieces.suffixes
      (.imp I.pieces.reading (skip (skip I.datum.payload)))) :=
    Payload.assemble (Payload.widen I.pieces.header) (Payload.widen I.pieces.suffix)
      (Payload.widen I.pieces.matrix)
  exact .pair small ((joinBody.mp params).mp body)

/-- A closed, conditional arithmetic sentence. Its antecedent
asks for concrete observations in one trial. -/
theorem oneTrial : PA (Packet.result I.datum observations) :=
  Packet.close I.datum observations readSame

/-- A root sign is required only on a successful interpretation of
this instance of this translation. Slots x and q remain arbitrary. -/
def RootFor (r : I.Lines.Reading) : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N), SatCtx ρ r.plan.localCtx →
    ∀ x q,
      sat (ext q (ext x ρ)) (A.Outer.instanceGraph (.var 7) (.var 6) (.var 1)) →
      sat (ext q (ext x ρ)) (A.Outer.bin I.fixedBackend.translate (.var 1) (.var 0)) →
      sat (ext q ρ) r.truth →
      ∀ u, Loaded r.plan.test ρ u →
        ∃ B p v t m, Masks u B p v ∧ ρ 5 = pair t m ∧
          lt m B ∧ lt (ρ 0) B ∧ mark p m (ρ 0) ∧ mark v m (ρ 0)

/-- Each test concerns a single visited cell at a specified assignment.
Neither a satisfaction predicate nor a derivation is requested. -/
def CellFor (r : I.Lines.Reading) : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N), SatCtx ρ r.plan.localCtx →
    ∀ u, Loaded r.plan.test ρ u → ∀ B p v, Masks u B p v →
    ∀ c z, lt c B → lt z B → mark p c z → (diagramBits N).localStep B p v c z

theorem read (r : I.Lines.Reading) (head : RootFor r) (rules : CellFor r) :
    r.Read := by
  apply I.consequence
  intro N o a ρ ctx
  have atPlan : SatCtx ρ r.plan.localCtx := pop ctx
  have intp : sat ρ (I.Lines.interpreted r.truth) := ctx _ (List.mem_cons_self ..)
  rw [I.Lines.interpreted, sat_ex] at intp
  obtain ⟨x,hx⟩ := intp
  rw [sat_ex] at hx
  obtain ⟨q,hq⟩ := hx
  rw [sat_and,sat_and,I.sat_skip] at hq
  have ok : sat ρ (Valuation.numeric r.plan.test) := atPlan _ (List.mem_cons_self ..)
  rw [Valuation.numeric,sat_ex] at ok
  obtain ⟨u,hu⟩ := ok
  obtain ⟨B,p,v,t,m,mask,eq,hc,hz,seen,pos⟩ :=
    @head N o a ρ atPlan x q hq.1 hq.2.1 hq.2.2 u hu
  have value := truth (B := B) (p := p) (q := v)
    (@rules N o a ρ atPlan u hu B p v mask) hc hz seen pos
  change sat ρ I.pieces.reading
  rw [Payload.Pieces.reading,sat_ex]
  refine ⟨t,(sat_ex ..).mpr ⟨m,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩
  · exact (headAt _).mpr eq
  · exact (matrixAt _).mpr value

/-- The extra tests link arithmetic names with the interpretation of
the proof. The numerical part is independent of those tests. -/
def groups (extra : Form 8) : Form 8 :=
  Group.test digit del qualifies (.and (Group.masks graphs) extra)

def groupPlan : I.Plan := plan item (groups test)

def Assembled (ρ : Fin 6 → M) (t j : M) :=
  (j = num 0 → ∃ c l, Drops (ρ 0) t c ∧ Drops (ρ 4) l (num 0) ∧ Drops c l (num 0)) ∧
  (∀ c, Drops (ρ 0) t c → ∀ x, Gets (ρ 4) j x →
    ∃ v h, Gets c j v ∧ ChainAt h x ∧ Gets h x v) ∧
  (lt j t → ∀ v, Gets (ρ 0) j v → ∃ η : Fin 33 → M, sat η slots.checked ∧
    η 31 = ρ 1 ∧ η 32 = ρ 2 ∧ lt v (η 23))

theorem qualifiedAt (ρ : Fin 11 → M) :
    sat ρ (qualifies.sub Group.permute) ↔
      ∃ η : Fin 33 → M, sat η slots.checked ∧
        η 31 = ρ 6 ∧ η 32 = ρ 7 ∧ lt (ρ 0) (η 23) := by
  rw [sat_sub,qualifies_iff]
  rfl

theorem loadedAt (ρ : Fin 6 → M) (u j : M)
    (h : Loaded test ρ u) (hj : lt j (ρ 2)) :
    sat (ext j (ext (ρ 0) (ext u (fun k : Fin 5 => ρ k.succ)))) test := by
  rw [Loaded, sat_sub, Valuation.passes, sat] at h
  have go := h j
  rw [sat] at go
  have e : (fun i => val (ext u ρ) (Valuation.exchange 5 i)) =
      ext (ρ 0) (ext u (fun k : Fin 5 => ρ k.succ)) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e] at go
  exact go hj

theorem groupAt (ρ : Fin 6 → M) (u j : M)
    (h : Loaded (groups test) ρ u) (hj : lt j (ρ 2)) :
    ∀ t m, ρ 5 = pair t m → Assembled ρ t j := by
  have g := loadedAt (groups test) ρ u j h hj
  rw [groups, Group.test, sat_and] at g
  have ok := g.2
  simp only [Group.tagged, Group.layout, Group.parameter, Group.witness,
    sat_and, sat_ex, sat, dropAt, getAt, history, qualifiedAt, val] at ok
  exact ok

theorem profile (ρ : Fin 6 → M) (u : M)
    (h : Loaded (groups test) ρ u) (pos : lt (num 0) (ρ 2)) :
    ∃ B p q t m, Masks u B p q ∧ ρ 5 = pair t m ∧ lt m B ∧ lt (ρ 0) B ∧
      mark p m (ρ 0) ∧ (diagramBits M).checked B p q := by
  have g := loadedAt (groups test) ρ u (num 0) h pos
  rw [groups, Group.test, sat_and, sat_and] at g
  have a := g.1.1
  simp only [Group.masks, sat, sat_ex, sat_and, signAt, Paths.get, sat_sub,
    tableAt, val] at a
  obtain ⟨B,p,q,rest,t,m,eq,hb,hc,hz,hit,ok⟩ := a rfl
  exact ⟨B,p,q,t,m,⟨rest,eq⟩,hb,hc,hz,hit,ok⟩

theorem countAt (ρ : Fin 6 → M)
    (h : sat ρ (I.datum.finalAt (groupPlan item test).schedule.diagram).lift) :
    ρ 2 = S (add (ρ 5) (ρ 4)) := by
  change sat ρ (.and Prefix.enough.lift.lift
    (groupPlan item test).schedule.batch.cover.lift) at h
  exact ((sat_and ..).mp h).1

theorem historyOf (ρ : Fin 6 → M) (u : M)
    (hu : Loaded (groups test) ρ u) (len : ρ 2 = S (add (ρ 5) (ρ 4)))
    (t m : M) (hb : ρ 5 = pair t m) : HistoryData ρ t := by
  have zeroBound : lt (num 0) (ρ 2) := by rw [len]; exact zero_lt_succ _
  obtain ⟨c,l,hw,ha,hc⟩ := (groupAt test ρ u _ hu zeroBound t m hb).1 rfl
  refine ⟨c,l,hw,ha,hc,?_⟩
  intro j x hx
  have hj : le j (ρ 4) := by
    obtain ⟨_,_,d⟩ := hx
    exact lt_succ.mp d.1
  have hji : lt j (ρ 2) := by
    rw [len]
    exact lt_succ.mpr (le_trans hj (le_add_left _ _))
  exact (groupAt test ρ u j hu hji t m hb).2.1 c hw x hx

theorem groupHistories : Histories item (groups test) := by
  intro N o a ρ ctx t m hb
  have ok : sat ρ (Valuation.numeric (groups test)) := ctx _ (List.mem_cons_self ..)
  have len := countAt item test ρ (ctx _ (.tail _ (.head _)))
  rw [Valuation.numeric,sat_ex] at ok
  obtain ⟨u,hu⟩ := ok
  exact historyOf test ρ u hu len t m hb

theorem groupNames : (groupPlan item test).Names := by
  apply completeCtx
  intro N o a ρ ctx
  obtain ⟨atVal,_,hb⟩ := fixedAt ctx
  let e := outer ρ
  have ok : sat e (Valuation.numeric (groups test)) := atVal _ (List.mem_cons_self ..)
  have len := countAt item test e (atVal _ (.tail _ (.head _)))
  rw [Valuation.numeric,sat_ex] at ok
  obtain ⟨u,hu⟩ := ok
  obtain ⟨_,_,d,_,_,_⟩ := @groupHistories item test N o a e atVal (ρ 1) (ρ 0) hb
  change sat ρ (.all (.imp Triple.Component.requested (.ex (.and entry qualifies))))
  rw [sat]
  intro j
  rw [sat]
  intro hj
  obtain ⟨v,hv⟩ := (lists N).positionsOfDrop (indexInd _) _ _ d j hj
  have ht : lt (ρ 1) (e 5) := by
    change lt (ρ 1) (ρ 9)
    rw [hb]
    exact fst_lt_pair _ _
  have hji : lt j (e 2) := by
    rw [len]
    exact lt_succ.mpr (.inl (lt_of_lt_of_le (lt_trans hj ht) (le_add_right _ _)))
  have q := (groupAt test e u j hu hji (ρ 1) (ρ 0) hb).2.2 hj v hv
  rw [sat_ex]
  refine ⟨v,(sat_and ..).mpr ⟨?_,(qualifies_iff ..).mpr q⟩⟩
  exact (getAt (ext v (ext j ρ)) (.var 6) (.var 1) (.var 0)).mpr hv

def reading (satF : Form 7) (levelF : Form 9) : I.Lines.Reading :=
  ⟨groupPlan item test,satF,levelF⟩

theorem masks_unique {u B p q C s v : M}
    (h : Masks u B p q) (k : Masks u C s v) : B = C ∧ p = s ∧ q = v := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  obtain ⟨c,e⟩ := pair_inj (a.symm.trans b)
  obtain ⟨d,f⟩ := pair_inj e
  exact ⟨c,d,(pair_inj f).1⟩

theorem groupCells (satF : Form 7) (levelF : Form 9) :
    CellFor (reading item test satF levelF) := by
  intro N o a ρ ctx u hu B p q mask
  have len := countAt item test ρ (ctx _ (.tail _ (.head _)))
  have pos : lt (num 0) (ρ 2) := by rw [len]; exact zero_lt_succ _
  obtain ⟨C,s,v,_,_,mask',_,_,_,_,ok⟩ := profile test ρ u hu pos
  obtain ⟨rfl,rfl,rfl⟩ := masks_unique mask mask'
  exact ok

/-- The only sign still needed here is a positive answer for the
particular translated sentence at its chosen list of names. -/
def Sign (satF : Form 7) : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N),
    SatCtx ρ (groupPlan item test).localCtx → ∀ x q,
    sat (ext q (ext x ρ)) (A.Outer.instanceGraph (.var 7) (.var 6) (.var 1)) →
    sat (ext q (ext x ρ)) (A.Outer.bin I.fixedBackend.translate (.var 1) (.var 0)) →
    sat (ext q ρ) satF →
    ∀ u, Loaded (groups test) ρ u → ∀ B p v t m,
      Masks u B p v → ρ 5 = pair t m → mark v m (ρ 0)

theorem groupRead (satF : Form 7) (levelF : Form 9) (h : Sign item test satF) :
    (reading item test satF levelF).Read := by
  refine read _ ?_ (groupCells item test satF levelF)
  intro N o a ρ ctx x q hx hq good u hu
  have len := countAt item test ρ (ctx _ (.tail _ (.head _)))
  have pos : lt (num 0) (ρ 2) := by rw [len]; exact zero_lt_succ _
  obtain ⟨B,p,v,t,m,mask,hb,hc,hz,seen,_⟩ := profile test ρ u hu pos
  exact ⟨B,p,v,t,m,mask,hb,hc,hz,seen,
    @h N o a ρ ctx x q hx hq good u hu B p v t m mask hb⟩

theorem finish (d : I.Coordinates) (run : Form 8)
    (live : Proof I.Schedule.bad (Stages.live I.datum run))
    (yes : Proof I.Schedule.bad (Stages.selected item run (groups test)))
    (no : Proof I.Schedule.bad (Stages.missed item run (groups test)))
    (satF : Form 7) (levelF : Form 9) (h : Sign item test satF)
    (check : I.Lines.Classify)
    (log : (reading item test satF levelF).Logical)
    (zf : (reading item test satF levelF).ZF)
    (top : Proof (reading item test satF levelF).selected (levelF.inst I.Lines.Reading.height))
    (down : (reading item test satF levelF).Back)
    (base : (reading item test satF levelF).Base)
    (mp : (reading item test satF levelF).Apply)
    (gen : (reading item test satF levelF).Generalize) :
    PA (.imp ltSentence I.reflection) :=
  (groupPlan item test).lower d (extend item (groups test) run live yes no)
    (zero item (groups test)) (move item (groups test))
    (tail item (groups test) (groupHistories item test))
    ((reading item test satF levelF).readMatrix check log zf top down base mp gen
      (groupRead item test satF levelF h))
    (groupNames item test) (initial item (groups test))

/-- The block interface uses only the accepted input, the current
header and the interpretation of the checked closed translation. -/
def semanticCtx (satF : Form 7) : Context 9 :=
  [Block.header,(I.Lines.interpreted satF).lift.lift.lift,
    I.datum.accepted.lift.lift.lift.lift.lift.lift]

def linked (D : Block.Data) : Form 8 := .and (Block.test D graphs) test

theorem stamped (D : Block.Data) (satF : Form 7)
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D)) :
    Proof (Block.compatible D graphs :: semanticCtx satF) (Block.stamp graphs) :=
  Block.transfer D graphs order (beginning.more _) (one.more _) (endAt.more _) (.here _ _)

theorem linkAt (D : Block.Data) (ρ : Fin 6 → M) (u t m : M)
    (loaded : Loaded (groups (linked test D)) ρ u)
    (pos : lt (num 0) (ρ 2)) (b : ρ 5 = pair t m) :
    sat (ext m (ext t (ext u ρ))) (Block.compatible D graphs) := by
  have g := loadedAt (groups (linked test D)) ρ u (num 0) loaded pos
  rw [groups, Group.test, sat_and] at g
  have a := g.1
  rw [sat_and, linked, sat_and] at a
  have ok := a.2.1
  rw [Block.test, sat] at ok
  have zero := ok rfl
  rw [sat] at zero
  have ht := zero t
  rw [sat] at ht
  have hm := ht m
  rw [sat] at hm
  have h := hm b
  rw [sat_sub] at h
  let e := ext m (ext t (ext (num 0) (ext (ρ 0) (ext u (fun i : Fin 5 => ρ i.succ)))))
  have eq : (fun i => val e (Block.slots i)) = ext m (ext t (ext u ρ)) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  change sat (fun i => val e (Block.slots i)) (Block.compatible D graphs) at h
  rw [eq] at h
  exact h

theorem bitAt (ρ : Fin 6 → M) (u t m B p v : M) (mask : Masks u B p v)
    (stamp : sat (ext m (ext t (ext u ρ))) (Block.stamp graphs)) :
    mark v m (ρ 0) := by
  simp only [Block.stamp, sat_ex, sat_and, signAt, sat, val] at stamp
  obtain ⟨C,s,w,rest,eq,yes⟩ := stamp
  have same : Masks u C s w := ⟨rest,eq⟩
  obtain ⟨_,_,rfl⟩ := masks_unique mask same
  exact yes

theorem signedFrom (D : Block.Data) (satF : Form 7)
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D)) :
    Sign item (linked test D) satF := by
  intro N o a ρ ctx x q hx hy hq u loaded B p v t m mask b
  have len := countAt item (linked test D) ρ (ctx _ (.tail _ (.head _)))
  have pos : lt (num 0) (ρ 2) := by rw [len]; exact zero_lt_succ _
  have ok := linkAt test D ρ u t m loaded pos b
  have interp : sat ρ (I.Lines.interpreted satF) := by
    rw [I.Lines.interpreted, sat_ex]
    refine ⟨x,(sat_ex ..).mpr ⟨q,?_⟩⟩
    rw [sat_and, sat_and, I.sat_skip]
    exact ⟨hx,hy,hq⟩
  have accepted : sat ρ I.datum.accepted.lift.lift.lift :=
    ctx _ (.tail _ (.tail _ (.head _)))
  have h : SatCtx (ext m (ext t (ext u ρ))) (semanticCtx satF) := by
    apply SatCtx.cons
    · apply SatCtx.cons
      · apply SatCtx.cons
        · exact fun _ h => (List.not_mem_nil h).elim
        · rw [sat_lift, sat_lift, sat_lift]
          exact accepted
      · rw [sat_lift, sat_lift, sat_lift]
        exact interp
    · exact b
  exact bitAt ρ u t m B p v mask
    (soundCtx (stamped D satF beginning one endAt) _ (h.cons ok))

/-- The same witness assignment is used for every digit and the
matrix. The path is traversed by induction in the object theory. -/
theorem readBlock (D : Block.Data) (satF : Form 7) (levelF : Form 9)
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D)) :
    (reading item (linked test D) satF levelF).Read :=
  groupRead item (linked test D) satF levelF
    (signedFrom item test D satF beginning one endAt)

theorem labelsOf (ρ : Fin 6 → M) (u : M)
    (hu : Loaded (groups test) ρ u) (len : ρ 2 = S (add (ρ 5) (ρ 4))) :
    sat ρ (Packet.labels digit qualifies) := by
  simp only [Packet.labels, sat, getAt, qualifies_iff, val]
  intro s rest t m _ hb j v hj hv
  have eq : ρ 5 = pair t m := hb
  have hjt : lt j t := hj
  have ht : lt t (ρ 5) := by rw [eq]; exact fst_lt_pair _ _
  have hji : lt j (ρ 2) := by
    rw [len]
    exact lt_succ.mpr (.inl (lt_of_lt_of_le (lt_trans hjt ht) (le_add_right _ _)))
  exact (groupAt test ρ u j hu hji t m eq).2.2 hjt v hv

/-- In the local context there is no LT and there are no other trials.
The entire output still refers to its original open assignment slot. -/
theorem atTrial (D : Block.Data) (satF : Form 7) (levelF : Form 9)
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D)) :
    Proof (I.Lines.interpreted satF :: (groupPlan item (linked test D)).localCtx)
      (Finite.data I.datum) := by
  let a := linked test D
  let p := groupPlan item a
  let Γ := I.Lines.interpreted satF :: p.localCtx
  have r : Proof Γ I.pieces.reading := readBlock item test D satF levelF
    beginning one endAt
  have both : Proof Γ (.and I.witnessBound I.pieces.suffixes) := by
    apply completeCtx
    intro N o pa ρ ctx
    have h : SatCtx ρ p.localCtx := pop ctx
    have ok : sat ρ (Valuation.numeric (groups a)) := h _ (.head _)
    have final : sat ρ (I.datum.finalAt p.schedule.diagram).lift := h _ (.tail _ (.head _))
    have len := countAt item a ρ final
    have trialOK : sat ρ I.datum.trial.lift := by
      have q : Proof p.localCtx (I.datum.finalAt p.schedule.diagram).lift :=
        .hyp (.tail _ (.head _))
      exact soundCtx q.snd.fst.fst ρ h
    rw [Valuation.numeric,sat_ex] at ok
    obtain ⟨u,hu⟩ := ok
    have hist := (historiesAt ρ).mpr (historyOf a ρ u hu len)
    exact (sat_and ..).mpr ⟨packetBound ρ trialOK hist (labelsOf a ρ u hu len)
      (soundCtx r ρ ctx),packetTail ρ hist⟩
  have joinBody : Proof Γ (.imp I.pieces.suffixes
      (.imp I.pieces.reading (skip (skip I.datum.payload)))) :=
    Payload.assemble (Payload.widen I.pieces.header) (Payload.widen I.pieces.suffix)
      (Payload.widen I.pieces.matrix)
  exact .pair both.fst ((joinBody.mp both.snd).mp r)

/-- With a live schedule and the local rules for interpreted proof
lines, obtain the uniform finite witness sentence before using D's
supply. The length quantifier precedes the trial quantifier. -/
theorem finiteWitness (D : Block.Data) (satF : Form 7) (levelF : Form 9) (run : Form 8)
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D))
    (rules : (I.Lines.table satF).Local (groupPlan item (linked test D)).localCtx)
    (live : Proof I.Schedule.bad (Stages.live I.datum run))
    (each : Proof I.Schedule.bad (Stages.points run (groups (linked test D)))) :
    PA (Finite.statement I.datum) := by
  let p := groupPlan item (linked test D)
  have interpreted := I.Lines.conclude (p := p) (truth := satF)
    ((I.Lines.table satF).allLines rules)
  have result := (Proof.intro (atTrial item test D satF levelF beginning one endAt)).mp interpreted
  exact Finite.uniform I.datum p.schedule.diagram Prefix.length
    (simultaneous item (groups (linked test D)) run live each)
    p.values result

def origin (H : Form 5) : Form 3 :=
  (H.sub (Sub.plug (.num 0 : Term 3)).up).inst (.num 0)

def stage (H : Form 5) (R : Form 8) := Sweep.good H (Sweep.instances I.datum R)

def runs (H : Form 5) (R : Form 8) := Sweep.run (stage H R) R

theorem startHistory (H : Form 5) (R : Form 8)
    (empty : Proof I.Schedule.bad (origin H)) :
    Proof I.Schedule.bad ((Form.ex (stage H R)).inst (.num 0)) := by
  apply completeCtx
  intro N o a ρ ctx
  let z : N := num 0
  have init : sat (ext z (ext z ρ)) H := by
    have h := soundCtx empty ρ ctx
    rw [origin,sat_inst,sat_sub] at h
    have e : (fun i => val (ext z ρ) ((Sub.plug (.num 0 : Term 3)).up i)) =
        ext z (ext z ρ) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    change sat (fun i => val (ext z ρ) ((Sub.plug (.num 0 : Term 3)).up i)) H at h
    rw [e] at h
    exact h
  rw [sat_inst,sat_ex]
  refine ⟨z,?_⟩
  change sat (ext z (ext z ρ)) (Sweep.good H (Sweep.instances I.datum R))
  rw [Sweep.good,sat_and,I.sat_skip]
  refine ⟨init,?_⟩
  rw [sat]
  intro i
  have failures : sat ρ I.datum.fails := ctx _ (.head _)
  rw [Triple.fails,sat] at failures
  obtain ⟨r,hr⟩ := (sat_ex ..).mp (failures i)
  rw [Sweep.instances,sat_ex]
  refine ⟨r,(sat_ex ..).mpr ⟨z,(sat_ex ..).mpr ⟨z,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩⟩
  · rw [sat_sub]
    let e := ext z (ext z (ext r (ext i (ext z ρ))))
    have eq : (fun j => val e (Sweep.coordinates j)) = ext r (ext i ρ) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    rw [show (fun j => val (ext z (ext z (ext r (ext i (ext z ρ)))))
        (Sweep.coordinates j)) = ext r (ext i ρ) from eq]
    exact hr
  · rw [Sweep.demands,sat,sat,sat]
    exact fun h => (h rfl).elim

theorem liveStages (H : Form 5) (R : Form 8) (legal : Form 6)
    (empty : Proof I.Schedule.bad (origin H))
    (yes : Proof I.Schedule.bad (Sweep.advance H (Sweep.instances I.datum R) legal))
    (no : Proof I.Schedule.bad (Sweep.defer H (Sweep.instances I.datum R) legal)) :
    Proof I.Schedule.bad (Stages.live I.datum (runs H R)) := by
  have allK := Sweep.allStages H (Sweep.instances I.datum R) legal order
    (startHistory H R empty) yes no
  apply completeCtx
  intro N o a ρ ctx
  have stages := soundCtx allK ρ ctx
  rw [sat] at stages
  rw [Stages.live,sat]
  intro i
  rw [sat]
  intro k
  obtain ⟨c,hc⟩ := (sat_ex ..).mp (stages k)
  have alive := ((sat_and ..).mp hc).2
  rw [I.sat_skip,sat] at alive
  have hi := alive i
  simp only [Sweep.instances, sat_ex, sat_and] at hi
  obtain ⟨r,u,z,trialOK,tests⟩ := hi
  rw [sat_ex]
  refine ⟨r,(sat_ex ..).mpr ⟨u,(sat_ex ..).mpr ⟨z,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩⟩
  · rw [sat_sub] at trialOK ⊢
    have same : (fun j => val (ext z (ext u (ext r (ext i (ext c ρ))))) (Sweep.coordinates j)) =
        (fun j => val (ext z (ext u (ext r (ext k (ext i ρ))))) (Stages.oldSlots j)) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    rw [← same]
    exact trialOK
  · rw [runs,Sweep.run,sat_ex]
    refine ⟨c,(sat_and ..).mpr ⟨?_,?_⟩⟩
    · rw [sat_sub]
      have same : (fun j => val (ext c (ext z (ext u (ext r (ext k (ext i ρ))))))
          (Sweep.state j)) = ext c (ext k ρ) := by
        repeat' first | apply coordinate | rfl | exact emptyEq
      rw [same]
      exact hc
    · rw [sat_sub]
      have same : (fun j => val (ext c (ext z (ext u (ext r (ext k (ext i ρ))))))
          (Sweep.onTrial j)) = ext z (ext u (ext r (ext i (ext c ρ)))) := by
        repeat' first | apply coordinate | rfl | exact emptyEq
      rw [same]
      exact tests

theorem specializeGroup (p : Form 5) (ρ : Fin 3 → M)
    (rule : sat ρ (Fair.atEach p)) (i j : M) (ltj : lt j i) :
    sat (ext j (ext i ρ)) p := by
  rw [Fair.atEach,sat] at rule
  have h := rule i
  rw [sat] at h
  exact h j ltj

theorem flipAt (p : Form 6) (ρ : Fin 4 → M) (j k : M) :
    sat (ext k (ext j ρ)) (p.sub Fair.flip) ↔ sat (ext j (ext k ρ)) p := by
  rw [sat_sub]
  have e : (fun i => val (ext k (ext j ρ)) (Fair.flip i)) = ext j (ext k ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e]

theorem visit (ready doneAt : Form 6) (ρ : Fin 4 → M) (j k : M)
    (h : sat (ext k (ext j ρ))
      (.imp (ready.sub (Fair.encounter false)) (doneAt.sub (Fair.encounter true)))) :
    sat (ext j (ext (pair k j) ρ)) ready →
    sat (ext j (ext (S (pair k j)) ρ)) doneAt := by
  have left : (fun i => val (ext k (ext j ρ)) (Fair.encounter false i)) =
      ext j (ext (pair k j) ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  have right : (fun i => val (ext k (ext j ρ)) (Fair.encounter true i)) =
      ext j (ext (S (pair k j)) ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [sat,sat_sub,sat_sub,left,right] at h
  exact h

/-- Induct on the increment inside the model, leaving the round,
the trial length and the index as parameters. -/
theorem past (p : Form 6) (ρ : Fin 4 → M) (j k : M)
    (step : sat (ext j ρ) (.all (.imp (p.sub Fair.flip) (p.sub Fair.advance))))
    (h : sat (ext j (ext k ρ)) p) (w : M) (hw : lt k w) :
    sat (ext j (ext w ρ)) p := by
  let P := fun d => sat (ext j (ext (add k d) ρ)) p
  have dP : Definable P := by
    apply Cutoff.dp_sat (n := 1) p (fun e => ext j (ext (add k (e 0)) ρ))
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · exact dt_const j
    · refine Fin.cases ?_ (fun t => ?_) l
      · exact dt_add (dt_const k) (dt_var 0)
      · exact dt_const (ρ t)
  have z : P (num 0) := by unfold P; rw [add_zero]; exact h
  have nextStage : ∀ d, P d → P (S d) := by
    intro d hd
    rw [sat] at step
    have adv := step (add k d)
    rw [sat,flipAt,sat_sub] at adv
    have eq : (fun i => val (ext (add k d) (ext j ρ)) (Fair.advance i)) =
        ext j (ext (S (add k d)) ρ) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    rw [eq] at adv
    unfold P
    rw [add_succ]
    exact adv hd
  obtain ⟨d,eq⟩ := lt_iff_add.mp hw
  rw [eq]
  exact induction_on (S d) dP z nextStage

theorem fair (ready doneAt : Form 6) (run : Form 8)
    (start : Proof I.Schedule.bad (Fair.eventual ready))
    (stay : Proof I.Schedule.bad (Fair.persists ready))
    (serve : Proof I.Schedule.bad (Fair.serve ready doneAt))
    (keep : Proof I.Schedule.bad (Fair.persists doneAt))
    (checks : Proof I.Schedule.bad (Fair.verifies doneAt run test)) :
    Proof I.Schedule.bad (Stages.points run test) := by
  apply completeCtx
  intro N o a ρ ctx
  rw [Stages.points,sat]
  intro i
  rw [sat]
  intro j
  rw [sat]
  intro hj
  let e := ext i ρ
  have init := specializeGroup _ ρ (soundCtx start ρ ctx) i j hj
  have persistent := specializeGroup _ ρ (soundCtx stay ρ ctx) i j hj
  have service := specializeGroup _ ρ (soundCtx serve ρ ctx) i j hj
  have doneStable := specializeGroup _ ρ (soundCtx keep ρ ctx) i j hj
  have verify := specializeGroup _ ρ (soundCtx checks ρ ctx) i j hj
  rw [sat_ex] at init
  obtain ⟨l,hl⟩ := init
  have wh := past ready e j l persistent ((flipAt ..).mp hl) (pair l j) (fst_lt_pair _ _)
  rw [sat] at service
  have completed := visit ready doneAt e j l (service l) wh
  let c := S (pair l j)
  rw [Stages.stable,sat_ex]
  refine ⟨c,?_⟩
  rw [sat]
  intro k
  rw [sat]
  intro hk
  have doneNow := past doneAt e j c doneStable completed k hk
  rw [sat] at verify
  have current := verify k
  rw [sat,flipAt,flipAt] at current
  rw [sat_sub]
  have same : (fun x => val (ext k (ext c (ext j (ext i ρ)))) (Stages.stageAt x)) =
      ext j (ext k e) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [same]
  exact current doneNow

/-- F's LT-free output with stage liveness and simultaneous
realization discharged using the local schedule sequents. -/
theorem bySchedule (D : Block.Data) (satF : Form 7) (levelF : Form 9) (H : Form 5) (R : Form 8)
    (legal ready doneAt : Form 6)
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D))
    (rules : (I.Lines.table satF).Local (groupPlan item (linked test D)).localCtx)
    (empty : Proof I.Schedule.bad (origin H))
    (yes : Proof I.Schedule.bad (Sweep.advance H (Sweep.instances I.datum R) legal))
    (no : Proof I.Schedule.bad (Sweep.defer H (Sweep.instances I.datum R) legal))
    (start : Proof I.Schedule.bad (Fair.eventual ready))
    (stay : Proof I.Schedule.bad (Fair.persists ready))
    (serve : Proof I.Schedule.bad (Fair.serve ready doneAt))
    (keep : Proof I.Schedule.bad (Fair.persists doneAt))
    (checks : Proof I.Schedule.bad
      (Fair.verifies doneAt (runs H R) (groups (linked test D)))) :
    PA (Finite.statement I.datum) :=
  finiteWitness item test D satF levelF (runs H R) beginning one endAt rules
    (liveStages H R legal empty yes no)
    (fair (groups (linked test D)) ready doneAt (runs H R) start stay serve keep checks)

/-- Factor out the single use of D's zero-input supply. -/
theorem useLength (d : I.Coordinates) (h : PA (Finite.statement I.datum)) :
    PA (.imp ltSentence (A.Outer.RFN I.fixedBackend)) :=
  Finite.reflection I.datum h (I.trials d)

end Decode

theorem small (s : I.Schedule) (eligible : Form 12) (m : s.Matrix)
    (names : Proof (Triple.Component.fixed s.atList)
      (.all (.imp Triple.Component.requested (.ex (.and entry eligible)))))
    (initial : Proof (Triple.Component.fixed s.atList)
      (.all (.all (.imp eligible Triple.Component.range)))) : s.Small :=
  Triple.Component.boundList entry (Triple.Component.trialLevel I.datum s.diagram level)
    (Triple.Component.convertedHeader I.pieces code m)
    (Triple.Component.allSmall entry eligible names initial)

/-- The remaining schedule-dependent inputs at the concrete endpoint. -/
theorem lower (d : I.Coordinates)
    (run : Form 8)
    (live : Proof I.Schedule.bad (Stages.live I.datum run))
    (yes : Proof I.Schedule.bad (Stages.selected item run test))
    (no : Proof I.Schedule.bad (Stages.missed item run test))
    (hist : Decode.Histories item test)
    (elig : Decode.Eligible item test)
    (root : Decode.Roots item test) (steps : Decode.Steps item test) :
    PA (.imp ltSentence I.reflection) :=
  (Decode.plan item test).lower d (Decode.extend item test run live yes no)
    (zero item test) (move item test)
    (Decode.tail item test hist) (Decode.matrix item test root steps)
    (Decode.names item test hist elig) (Decode.initial item test)

end LTF.F.Joint
