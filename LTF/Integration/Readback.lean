import LTF.A.TruthEquation
import LTF.A.TruthPA
import LTF.F.Spine
import LTF.F.Selection
import LTF.F.Paths
import LTF.A.Decompose
import LTF.I.Selection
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
    (extend : (Decode.plan item test).Extend)
    (hist : Decode.Histories item test)
    (elig : Decode.Eligible item test)
    (root : Decode.Roots item test) (steps : Decode.Steps item test) :
    PA (.imp ltSentence I.reflection) :=
  (Decode.plan item test).lower d extend (zero item test) (move item test)
    (Decode.tail item test hist) (Decode.matrix item test root steps)
    (Decode.names item test hist elig) (Decode.initial item test)

end LTF.F.Joint
