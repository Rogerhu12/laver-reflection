import LTF.G.UnitRaw
import LTF.G.UnitCells
import LTF.E.Time

/-! The restriction record has its own encoding. Its fields 0,2,7,8,
not the last four fields of a G history, determine the old cut. -/
namespace LTF.G.Restriction
open Laver.Arith
open Laver.Arith.Term (var)
open LTF.A.Model
open LTF.G.UnitPA.Coded (cellBelow orbit index start sat_read tests)
open LTF.E.Coded (restriction)
open LTF.I (Query Levels consequence)
open LTF.D.Internal.Supply (hide)
open LTF.F.Internal (skip)

variable {M : Type} [Ops M] {n l : Nat}

private def matchEnv (ρ : Fin n → M) (σ : Fin l → M)
    (f : Laver.Arith.Sub n l) := ∀ i, val σ (f i) = ρ i

private theorem step {ρ : Fin n → M} {σ : Fin l → M}
    {f : Laver.Arith.Sub n l} (h : matchEnv ρ σ f) (x : M) :
    matchEnv (ext x ρ) (ext x σ) f.up := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact (val_lift σ x (f j)).trans (h j)

private theorem drop (ρ : Fin n → M) (x : M) :
    matchEnv ρ (ext x ρ) (Laver.Arith.Sub.shift n) := fun _ => rfl

private theorem rename {ρ : Fin n → M} {σ : Fin l → M}
    {f : Laver.Arith.Sub n l} (p : Form n) (h : matchEnv ρ σ f) :
    sat σ (p.sub f) ↔ sat ρ p := by
  rw [sat_sub, funext h]

private def fieldsOf (s H N B P X L R : M) : Fin 8 → M :=
  ext s (ext H (ext N (ext B (ext P (ext X (ext L (ext R Fin.elim0)))))))

private def payload (s H N B P X L : M) : Fin 11 → M :=
  ext s (ext H (ext N (ext B (ext X (ext (num 3) (ext (num 4)
    (ext P (ext L (ext (num 1) (ext (num 2) Fin.elim0))))))))))

/-- The right cell is not stored. The fixed addresses in the descriptor
are 3 and 4 for the two columns, 1 for the bound and 2 for the anchor. -/
private theorem unpack (ρ : Fin 8 → M) (Z : M)
    (hz : sat (ext Z ρ) E.Coded.record) :
    ∃ s H N B P X L R, ρ 3 = A.Model.pack (fieldsOf s H N B P X L R) ∧
      Z = A.Model.pack (payload s H N B P X L) := by
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at hz
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at hz
  obtain ⟨s,H,N,B,P,X,L,R,a,b⟩ := hz
  exact ⟨s,H,N,B,P,X,L,R,a,b⟩

def Agrees (r Z : M) : Prop :=
  (∀ v, Gets Z (num 0) v ↔ Gets r (num 0) v) ∧
  (∀ v, Gets Z (num 2) v ↔ Gets r (num 2) v) ∧
  (∀ v, Gets Z (num 7) v ↔ Gets r (num 4) v) ∧
  (∀ v, Gets Z (num 8) v ↔ Gets r (num 6) v)

variable [IsPA M]

private theorem sameSlot {t u : Fin n → M} (h : A.Model.pack t = A.Model.pack u)
    (i : Fin n) : t i = u i := by
  have a := gets_pack t i
  rw [h] at a
  exact gets_unique a (gets_pack u i)

/-- Rigidity is in this direction only. The right cell of the trial
cannot be reconstructed from the descriptor. -/
theorem determined (ρ : Fin 8 → M) (Z W : M)
    (hz : sat (ext Z ρ) restriction.record) (hw : sat (ext W ρ) restriction.record) :
    Z = W := by
  obtain ⟨s,H,N,B,P,X,L,R,a,b⟩ := unpack ρ Z hz
  obtain ⟨s',H',N',B',P',X',L',R',c,d⟩ := unpack ρ W hw
  have e := sameSlot (a.symm.trans c)
  have es : s = s' := e 0
  have eh : H = H' := e 1
  have en : N = N' := e 2
  have eb : B = B' := e 3
  have ep : P = P' := e 4
  have ex : X = X' := e 5
  have el : L = L' := e 6
  rw [b,d,es,eh,en,eb,ep,ex,el]

theorem unique_record (Γ : Context 8) :
    Proof Γ (.all (.all (.imp (skip restriction.record)
      (.imp restriction.record.lift (.eq (var 0) (var 1)))))) := by
  apply consequence
  intro M _ _ ρ _ W Z hz hw
  exact determined ρ Z W ((I.sat_skip ρ W Z restriction.record).mp hz)
    ((sat_lift (ext W ρ) Z restriction.record).mp hw)

private theorem transfer {r Z i j u : M} (a : Gets Z i u) (b : Gets r j u) :
    ∀ v, Gets Z i v ↔ Gets r j v := by
  intro v
  constructor
  · intro h
    rwa [← gets_unique a h]
  · intro h
    rwa [← gets_unique b h]

theorem fields (ρ : Fin 8 → M) (Z : M) (hz : sat (ext Z ρ) restriction.record) :
    Agrees (ρ 3) Z := by
  obtain ⟨s,H,N,B,P,X,L,R,a,b⟩ := unpack ρ Z hz
  rw [a,b]
  let t := fieldsOf s H N B P X L R
  let z := payload s H N B P X L
  exact ⟨transfer (gets_pack z 0) (gets_pack t 0),
         transfer (gets_pack z 2) (gets_pack t 2),
         transfer (gets_pack z 7) (gets_pack t 4),
         transfer (gets_pack z 8) (gets_pack t 6)⟩

/-- Slots x,L,P,N,s,p,m,t,z,r,i,d,a,b as in UnitCode.path. -/
private def run : Form 14 :=
  orbit (var 4) (var 3) (var 2) (index (var 6)) (var 0) (var 5)

/-- Slots p,Z,m,t,z,r,i,d,a,b. Only Z supplies the field lookups. -/
def route : Form 10 :=
  hide 10 5 (tests [
    I.Trial.read (var 6) (.num 0) (var 4),
    I.Trial.read (var 6) (.num 2) (var 3),
    I.Trial.read (var 6) (.num 7) (var 2),
    I.Trial.read (var 6) (.num 8) (var 1),
    I.Trial.read (var 1) (.num 0) (var 0),
    run.sub (Laver.Arith.Sub.shift 8).up.up.up.up.up.up])

omit [IsPA M] in
private theorem consTests (ρ : Fin n → M) (a : Form n) (as : List (Form n)) :
    sat ρ (tests (a :: as)) ↔ sat ρ a ∧ sat ρ (tests as) :=
  sat_and ρ a (tests as)

/-- Equality of lookups in the descriptor and in the trial, with the
newly bound value in front of Z and the eight selected slots. -/
def sameField (i j : Nat) : Form 9 :=
  .all (.iff (I.Trial.read (var 1) (.num i) (var 0))
    (I.Trial.read (var 5) (.num j) (var 0)))

def address (i v : Nat) : Form 9 := I.Trial.read (var 0) (.num i) (.num v)

def descriptor : Form 9 :=
  tests [sameField 0 0, sameField 1 1, sameField 2 2, sameField 3 3,
    sameField 4 5, address 5 3, address 6 4, sameField 7 4, sameField 8 6,
    address 9 1, address 10 2]

private theorem fieldAt (ρ : Fin 8 → M) (Z : M) (i j : Nat) :
    sat (ext Z ρ) (sameField i j) ↔ ∀ v, Gets Z (num i) v ↔ Gets (ρ 3) (num j) v := by
  simp only [sameField, sat, sat_iff, sat_read] <;> rfl

private theorem addressAt (ρ : Fin 8 → M) (Z : M) (i v : Nat) :
    sat (ext Z ρ) (address i v) ↔ Gets Z (num i) (num v) :=
  sat_read (ext Z ρ) (var 0) (.num i) (.num v)

/-- Track every stored field, including the path X from trial slot 5.
The two source columns and both anchors are literal addresses. -/
theorem descriptorInPA (Γ : Context 8) :
    Proof Γ (.all (.imp restriction.record descriptor)) := by
  apply consequence
  intro N ops pa ρ _ Z hz
  obtain ⟨s,H,T,B,P,X,L,R,a,b⟩ := unpack ρ Z hz
  let t := fieldsOf s H T B P X L R
  let z := payload s H T B P X L
  simp only [descriptor, consTests, fieldAt, addressAt]
  rw [a,b]
  exact ⟨transfer (gets_pack z 0) (gets_pack t 0),
    transfer (gets_pack z 1) (gets_pack t 1),
    transfer (gets_pack z 2) (gets_pack t 2),
    transfer (gets_pack z 3) (gets_pack t 3),
    transfer (gets_pack z 4) (gets_pack t 5),
    gets_pack z 5, gets_pack z 6,
    transfer (gets_pack z 7) (gets_pack t 4),
    transfer (gets_pack z 8) (gets_pack t 6),
    gets_pack z 9, gets_pack z 10, Eq.refl _⟩

theorem route_iff (ρ : Fin 8 → M) (Z : M) (hz : sat (ext Z ρ) restriction.record) (p : M) :
    sat (ext p (ext Z ρ)) route ↔ sat (ext p ρ) UnitPA.Coded.path := by
  obtain ⟨hs,hn,hp,hl⟩ := fields ρ Z hz
  simp only [route, UnitPA.Coded.path, hide, sat_ex, consTests, sat_read]
  apply exists_congr
  intro s
  apply exists_congr
  intro N
  apply exists_congr
  intro P
  apply exists_congr
  intro L
  apply exists_congr
  intro x
  refine and_congr (hs s) (and_congr (hn N) (and_congr (hp P)
    (and_congr (hl L) (and_congr Iff.rfl (and_congr ?_ ?_)))))
  · exact rename run (step (step (step (step (step (step (drop ρ Z) p) s) N) P) L) x)
  · exact iff_of_true (Eq.refl _) (Eq.refl _)

theorem first_iff (ρ : Fin 8 → M) (Z : M) (hz : sat (ext Z ρ) restriction.record) (p : M) :
    sat (ext p (ext Z ρ)) (UnitPA.first route) ↔
      sat (ext p ρ) (UnitPA.first UnitPA.Coded.path) := by
  rw [UnitPA.first_spec, UnitPA.first_spec]
  refine and_congr (route_iff ρ Z hz p) ?_
  constructor
  · exact fun h x hx g => h x hx ((route_iff ρ Z hz x).mpr g)
  · exact fun h x hx g => h x hx ((route_iff ρ Z hz x).mp g)

/-- Lookup in a raw record, with no parameter containing the old domain. -/
def cutZ : Form 10 :=
  .ex (.and (skip (UnitPA.first route))
    (((cellBelow (var 0) (var 1)).sub UnitPA.Data.swap).sub
      (Laver.Arith.Sub.shift 8).up.up))

/-- Only the path and the bound of the previous copy graph are used. -/
def original := UnitPA.Coded.data E.Coded.fullAt E.Coded.readAt

theorem cut_iff (ρ : Fin 8 → M) (Z y : M) (hz : sat (ext Z ρ) restriction.record) :
    sat (ext y (ext Z ρ)) cutZ ↔ sat (ext y ρ) original.old := by
  rw [cutZ, sat_ex, original.old_spec]
  apply exists_congr
  intro p
  rw [sat_and, I.sat_skip]
  refine and_congr (first_iff ρ Z hz p) ?_
  exact (rename ((cellBelow (var 0) (var 1)).sub UnitPA.Data.swap)
    (step (step (drop ρ Z) y) p)).trans (original.swap_spec ρ p y)

/- E compares transported cells. Restrict both arguments to the actual
bottom cell code 0. G's numeric label beta 0 would be 1 here. -/

def atBottom (p : Form (n+2)) : Form n := (p.inst (.num 0)).inst (.num 0)

omit [IsPA M] in
private theorem bottom_iff (ρ : Fin n → M) (p : Form (n+2)) :
    sat ρ (atBottom p) ↔ sat (ext (num 0) (ext (num 0) ρ)) p := by
  rw [atBottom, sat_inst, sat_inst] <;> rfl

/-- Keep the comparison before restricting its arguments. -/
def replies (q : Query 8) : Form 9 :=
  .all (.all (.all (.imp (Query.insertRecord q.scope) (.iff q.read q.guard))))

def late : Form 9 := .neg (.lt (var 0) start.lift)

def permitted : Form 9 := .and late (atBottom restriction.scope)

def available : Form 8 := .ex permitted

def focused : Form 9 :=
  .all (.imp (skip permitted) (atBottom (.iff restriction.read restriction.guard)))

def positive : Form 9 := .all (.imp (skip permitted) (atBottom restriction.read))

def found : Form 9 := .ex (.and (skip permitted) (atBottom restriction.read))

omit [IsPA M] in
private theorem focus_aux (ρ : Fin 8 → M) (Z : M)
    (all : sat (ext Z ρ) (replies restriction)) :
    sat (ext Z ρ) focused := by
  intro k hk
  have ok := (I.sat_skip ρ Z k permitted).mp hk
  have sc := (bottom_iff _ restriction.scope).mp ((sat_and ..).mp ok).2
  exact (bottom_iff _ _).mpr (all k (num 0) (num 0)
    ((UnitPA.Data.insert restriction.scope ρ k (num 0) (num 0) Z).mpr sc))

/-- A PA projection of the actual law. The original universally
quantified replies and their restriction refer to one Z. -/
theorem focus (Γ : Context 8) :
    Proof (restriction.law :: Γ)
      (.ex (.and restriction.record (.and (replies restriction) focused))) := by
  apply consequence
  intro M _ _ ρ ctx
  have h : sat ρ (.ex (.and restriction.record (replies restriction))) := ctx _ (.head _)
  obtain ⟨Z,hZ⟩ := (sat_ex ..).mp h
  obtain ⟨hz,ans⟩ := (sat_and ..).mp hZ
  exact (sat_ex ..).mpr ⟨Z,(sat_and ..).mpr ⟨hz,(sat_and ..).mpr
    ⟨ans,focus_aux ρ Z ans⟩⟩⟩

omit [IsPA M] in
private theorem botMove (ρ : Fin n → M) (s N P x y : Term n)
    (a : val ρ x = num 0) (b : val ρ y = num 0) :
    sat ρ (E.Coded.movesF s N P x y) := by
  intro h
  have t : sat ρ (.and (.eq x (.num 0)) (.eq y (.num 0))) := (sat_and ..).mpr ⟨a,b⟩
  exact (h t).elim

omit [IsPA M] in
private theorem compareZero (σ : Fin 13 → M)
    (x : σ 2 = num 0) (y : σ 1 = num 0) (gate : sat σ E.Coded.gate) :
    sat σ E.Coded.compareAt := by
  simp only [E.Coded.gate, E.Coded.usingZ, E.Coded.lookup, hide, sat_ex, sat_and] at gate
  obtain ⟨s,H,N,B,P,X,L,R,h,e,_⟩ := gate
  simp only [E.Coded.compareAt, E.Coded.usingZ, E.Coded.lookup, hide, sat_ex, sat_and]
  refine ⟨s,H,N,B,P,X,L,R,h,e,?_⟩
  apply botMove
  · exact x
  · exact y

/-- At this point only E's Domain and its proved time certificate
are used. The two comparison sequents are never applied a second time. -/
private theorem bottom_guard {Γ : Context 8} (dom : restriction.Domain Γ)
    (ρ : Fin 8 → M) (ctx : SatCtx ρ Γ) (Z k : M)
    (hz : sat (ext Z ρ) restriction.record) (hk : sat (ext k ρ) permitted) :
    sat (ext k (ext Z ρ)) (atBottom restriction.guard) := by
  let b : M := num 0
  let σ := ext b (ext b (ext k (ext Z ρ)))
  have c := ((raise_iff Z).mpr ctx).cons hz
  have ok := (bottom_iff (ext k ρ) restriction.scope).mp
    ((sat_and _ late (atBottom restriction.scope)).mp hk).2
  have sc : sat σ (Query.insertRecord restriction.scope) :=
    (UnitPA.Data.insert restriction.scope ρ k b b Z).mpr ok
  have ready : SatCtx σ (restriction.queryCtx Γ) :=
    ((raise_iff b).mpr ((raise_iff b).mpr ((raise_iff k).mpr c))).cons sc
  have timed := ready.cons (soundCtx (E.Coded.time Γ) σ ready)
  have inp := soundCtx dom σ timed
  have gate : sat σ (E.Coded.gate.inst (Laver.Arith.next (var 2))) :=
    ((sat_and ..).mp ((sat_and ..).mp inp).2).2
  have g := (sat_inst ..).mp gate
  apply (bottom_iff ..).mpr
  change sat σ ((Form.and E.Coded.gate E.Coded.compareAt).inst (Laver.Arith.next (var 2)))
  exact (sat_inst ..).mpr ((sat_and ..).mpr ⟨g,compareZero _ rfl rfl g⟩)

private theorem read_all {Γ : Context 8} (dom : restriction.Domain Γ)
    (ρ : Fin 8 → M) (ctx : SatCtx ρ Γ) (Z : M)
    (hz : sat (ext Z ρ) restriction.record)
    (f : sat (ext Z ρ) focused) : sat (ext Z ρ) positive := by
  intro k hk
  have g := bottom_guard dom ρ ctx Z k hz ((I.sat_skip ..).mp hk)
  have cmp := (bottom_iff _ _).mp (f k hk)
  exact (bottom_iff _ _).mpr (((sat_iff ..).mp cmp).mpr ((bottom_iff _ _).mp g))

omit [IsPA M] in
private theorem available_iff (ρ : Fin 8 → M) (Z : M)
    (all : sat (ext Z ρ) positive) : sat (ext Z ρ) found ↔ sat ρ available := by
  rw [found, available, sat_ex, sat_ex]
  apply exists_congr
  intro k
  rw [sat_and]
  exact ⟨fun h => (I.sat_skip ..).mp h.1,fun hk =>
    let u := (I.sat_skip ρ Z k permitted).mpr hk
    ⟨u,all k u⟩⟩

/-- Outside the E descriptor, keep the supplied ambient raw relation.
On E's descriptor use the independently decoded cut and an actual
successful E membership query. An empty window has no successful read. -/
def edge (outside : Form 10) : Form 10 :=
  .and (.imp restriction.record.lift (.and cutZ found.lift))
    (.imp (.neg restriction.record.lift) outside)

/-- Scope is checked before choosing Z. Inside the scope, copy remains
the identity on labels of the original old cut at the active m. -/
def copy : Form 10 := .and available.lift.lift original.copy

def levels (lower upper : Form 9) (sim outside : Form 10) : Levels :=
  ⟨lower,upper,copy,edge outside,sim⟩

def fullLevels (lower upper : Form 9) (sim outside : Form 10) : Levels :=
  ⟨lower,upper,original.copy,edge outside,sim⟩

omit [IsPA M] in
theorem copy_iff (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) copy ↔
      sat ρ available ∧ sat (ext x ρ) original.old ∧ x = y := by
  rw [copy, sat_and, sat_lift, sat_lift, original.copy_spec]

theorem edge_iff (ρ : Fin 8 → M) (y Z : M) (outside : Form 10)
    (hz : sat (ext Z ρ) restriction.record) (all : sat (ext Z ρ) positive) :
    sat (ext y (ext Z ρ)) (edge outside) ↔
      sat (ext y ρ) original.old ∧ sat ρ available := by
  have h := (sat_lift (ext Z ρ) y restriction.record).mpr hz
  rw [edge, sat_and]
  refine Iff.trans (b := sat (ext y (ext Z ρ)) (.and cutZ found.lift))
    ⟨fun e => e.1 h,fun e => ⟨fun _ => e,fun nh => (nh h).elim⟩⟩ ?_
  rw [sat_and, sat_lift, cut_iff ρ Z y hz, available_iff ρ Z all]

/-- The very substitutions in I.Levels.unitRow. -/
private def binary (k : Nat) (p : Form 10) : Form (8+k) :=
  p.sub (Fin.cases (var ⟨0,by omega⟩)
    (Fin.cases (var ⟨1,by omega⟩) (fun i => var (param k i))))

def rowEq (a : Levels) : Form 9 :=
  .all (.iff (binary 2 a.edge) (.ex (binary 3 a.copy)))

omit [IsPA M] in
private theorem satBinary (k : Nat) (p : Form 10) (ρ : Fin (8+k) → M) :
    sat ρ (binary k p) ↔
      sat (ext (ρ ⟨0,by omega⟩) (ext (ρ ⟨1,by omega⟩) (fun i => ρ (param k i)))) p := by
  rw [binary, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j <;> rfl

omit [IsPA M] in
theorem rowEq_iff (a : Levels) (ρ : Fin 8 → M) (Z : M) :
    sat (ext Z ρ) (rowEq a) ↔
      ∀ y, sat (ext y (ext Z ρ)) a.edge ↔ ∃ x, sat (ext x (ext y ρ)) a.copy := by
  simp only [rowEq, sat, sat_iff, sat_ex, satBinary 2, satBinary 3]
  <;> rfl

/-- The original record, its entire answer history, its bottom
restriction, and the image equation are under one existential. -/
def certificate (a : Levels) : Form 8 :=
  .ex (.and restriction.record (.and (replies restriction)
    (.and focused (.and positive (rowEq a)))))

variable {Γ : Context 8} (dom : restriction.Domain Γ)
  (lower upper : Form 9) (sim outside : Form 10)

private theorem withHistory (a : Levels)
    (h : ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin 8 → M), SatCtx ρ Γ →
      ∀ Z, sat (ext Z ρ) restriction.record → sat (ext Z ρ) positive →
        sat (ext Z ρ) (rowEq a))
    (domain : restriction.Domain Γ) :
    Proof (restriction.law :: Γ) (certificate a) := by
  apply consequence
  intro M _ _ ρ ctx
  have c : SatCtx ρ Γ := fun p hp => ctx _ (.tail _ hp)
  have f := soundCtx (focus Γ) ρ ctx
  obtain ⟨Z,hZ⟩ := (sat_ex ..).mp f
  obtain ⟨hz,g⟩ := (sat_and ..).mp hZ
  obtain ⟨all,part⟩ := (sat_and ..).mp g
  have pos := read_all domain ρ c Z hz part
  exact (sat_ex ..).mpr ⟨Z,(sat_and ..).mpr ⟨hz,(sat_and ..).mpr
    ⟨all,(sat_and ..).mpr ⟨part,(sat_and ..).mpr ⟨pos,h M ρ c Z hz pos⟩⟩⟩⟩⟩

theorem forget {a : Levels} (h : Proof Γ (certificate a)) : a.Unit Γ := by
  apply consequence
  intro M _ _ ρ ctx
  have w := soundCtx h ρ ctx
  rw [certificate, sat_ex] at w
  obtain ⟨Z,r⟩ := w
  change sat ρ (.ex (rowEq a))
  exact (sat_ex ..).mpr ⟨Z,((sat_and ..).mp ((sat_and ..).mp
    ((sat_and ..).mp ((sat_and ..).mp r).2).2).2).2⟩

/-- This also identifies a record obtained separately by E.make,
without choosing a new witness for each label. -/
theorem every_record {a : Levels} (h : Proof Γ (certificate a)) :
    Proof Γ (.all (.imp restriction.record (rowEq a))) := by
  apply consequence
  intro M _ _ ρ ctx Z hz
  have w := soundCtx h ρ ctx
  rw [certificate, sat_ex] at w
  obtain ⟨W,g⟩ := w
  obtain ⟨hw,u⟩ := (sat_and ..).mp g
  have e := determined ρ Z W hz hw
  rw [e]
  exact ((sat_and ..).mp ((sat_and ..).mp ((sat_and ..).mp u).2).2).2

include dom in
theorem same_record :
    Proof (restriction.law :: Γ) (certificate (levels lower upper sim outside)) := by
  refine withHistory _ ?_ dom
  intro M _ _ ρ _ Z hz pos
  apply (rowEq_iff ..).mpr
  intro y
  change sat _ (edge outside) ↔ ∃ x, sat (ext x (ext y ρ)) copy
  rw [edge_iff ρ y Z outside hz pos]
  constructor
  · exact fun h => ⟨y,(copy_iff ..).mpr ⟨h.2,h.1,rfl⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨t,b,rfl⟩ := (copy_iff ..).mp h
    exact ⟨b,t⟩

include dom in
theorem unit : (levels lower upper sim outside).Unit (restriction.law :: Γ) :=
  forget (same_record dom lower upper sim outside)

include dom in
/-- With one permitted time the original G2 copy predicate can be
used verbatim. The extra hypothesis concerns timing and input legality
only, and is independent of Z, read, guard and the desired image. -/
theorem full_record (live : Proof Γ available) :
    Proof (restriction.law :: Γ) (certificate (fullLevels lower upper sim outside)) := by
  refine withHistory _ ?_ dom
  intro M _ _ ρ ctx Z hz pos
  apply (rowEq_iff ..).mpr
  intro y
  change sat _ (edge outside) ↔ ∃ x, sat (ext x (ext y ρ)) original.copy
  rw [edge_iff ρ y Z outside hz pos]
  constructor
  · exact fun h => ⟨y,(original.copy_spec ..).mpr ⟨h.1,rfl⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨b,rfl⟩ := (original.copy_spec ..).mp h
    exact ⟨b,soundCtx live ρ ctx⟩

include dom in
theorem full_unit (live : Proof Γ available) :
    (fullLevels lower upper sim outside).Unit (restriction.law :: Γ) :=
  forget (full_record dom lower upper sim outside live)

#check descriptorInPA
#print axioms descriptorInPA
#check unique_record
#check every_record
#check focus
#check unit
#check full_unit
#print axioms unique_record
#print axioms every_record
#print axioms route_iff
#print axioms focus
#print axioms same_record
#print axioms unit
#print axioms full_unit
end LTF.G.Restriction
