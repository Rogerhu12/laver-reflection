import LTF.TOP3.LocalJoin


/-!
# Reading the intermediate levels from the low rows

The raw labels need not be canonical. At every index the row selects
the well-founded part of that low cut. Equality of rows implies equality
of their quotient classes. PA induction produces a row at every required
index from the bottom row and a single step, without coding a second
history or assuming a rank function.
-/
namespace LTF.TOP3.Unit
open Laver.Arith
open LTF.A.Model
open LTF.L1.Rows (env edge)
open LTF.B.ArithGraph (Entry)
open LTF.TOP2.Interface (Support)
variable {M α : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {P : M → Prop} {x y : M}

def Row (a : I.Levels) (ρ : Fin 8 → M) (P : M → Prop) (x : M) :=
  sat (ext x ρ) a.upper ∧ ∀ w, edge a ρ w x ↔ P w ∧ sat (ext w ρ) a.upper

noncomputable def Row.obj (h : Row a ρ P x) (R : Reading a ρ r) : α :=
  Classical.choose ((R.typed x).mp h.1)

theorem Row.names (h : Row a ρ P x) (R : Reading a ρ r) :
    R.link x (h.obj R) := Classical.choose_spec ((R.typed x).mp h.1)

theorem Row.member (h : Row a ρ P x) (R : Reading a ρ r) (Z : α) :
    r Z (h.obj R) ↔ ∃ w, P w ∧ R.link w Z := by
  obtain ⟨b,bz⟩ := R.onto Z
  rw [← R.mem bz (h.names R)]
  exact ⟨fun ⟨w,g,u⟩ => ⟨w,((h.2 w).mp g).1,u⟩,
    fun ⟨w,p,u⟩ => ⟨w,(h.2 w).mpr ⟨p,(R.typed w).mpr ⟨Z,u⟩⟩,u⟩⟩

def Extensional (r : α → α → Prop) := ∀ {X Y}, (∀ Z, r Z X ↔ r Z Y) → X = Y

theorem Row.unique (u : Row a ρ P x) (v : Row a ρ P y) (R : Reading a ρ r)
    (extn : Extensional r) : u.obj R = v.obj R :=
  extn (fun Z => (u.member R Z).trans (v.member R Z).symm)

theorem Row.closed (h : Row a ρ P x) (R : Reading a ρ r)
    (down : ∀ a' b, P a' → edge a ρ b a' → P b) : G.Closed r (h.obj R) := by
  intro Y m Z n
  obtain ⟨y,hy,v⟩ := (h.member R Y).mp m
  obtain ⟨z,c⟩ := R.onto Z
  obtain ⟨w,e,d⟩ := (R.mem c v).mpr n
  exact (h.member R Z).mpr ⟨w,down y w hy e,d⟩

/-- A single old slice. Only the portion of the row on interpreted
upper names matters. -/
def Slice (R : Reading a ρ r) (P : M → Prop) :=
  ∀ b, P b → sat (ext b ρ) a.upper →
    ∃ d, P d ∧ sat (ext d ρ) a.upper ∧
      ∀ w Z, R.link w Z → (edge a ρ w d ↔ edge a ρ w b ∧ G.Ordinal r Z)

theorem Row.missesAt (h : Row a ρ P x) (R : Reading a ρ r)
    (down : ∀ b c, P b → edge a ρ c b → P c) (slice : Slice R P)
    (extn : Extensional r) (reg : Stage.Minimal r) (cuts : Stage.Cuts r)
    (ir : ∀ z, ¬ r z z) :
    Guard.Misses r (h.obj R) := by
  obtain ⟨U,cut,ord⟩ := Stage.ordinalCutAt cuts reg extn (h.closed R down)
  intro A m
  obtain ⟨b,old,bA⟩ := (h.member R A).mp m
  obtain ⟨d,p,typed,row⟩ := slice b old ((R.typed b).mpr ⟨A,bA⟩)
  obtain ⟨X,dX⟩ := (R.typed d).mp typed
  apply Classical.byContradiction
  intro bad
  have eq : X = U := by
    apply extn
    intro Z
    obtain ⟨z,zZ⟩ := R.onto Z
    rw [← R.mem zZ dX,cut Z]
    constructor
    · rintro ⟨w,g,wZ⟩
      obtain ⟨wb,wo⟩ := (row w Z wZ).mp g
      exact ⟨(h.member R Z).mpr ⟨w,down b w old wb,wZ⟩,wo⟩
    · rintro ⟨lo,o⟩
      have hit : r Z A := Classical.byContradiction (fun out => bad ⟨Z,lo,o,out⟩)
      obtain ⟨w,k,wZ⟩ := (R.mem zZ bA).mpr hit
      exact ⟨w,(row w Z wZ).mpr ⟨k,o⟩,wZ⟩
  have inside : r U (h.obj R) := eq ▸ (h.member R X).mpr ⟨d,p,dX⟩
  have self := (cut U).mpr ⟨inside,ord⟩
  exact ir U self

theorem irFromEquality (reg : Stage.Minimal r)
    (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) (U : α) : ¬ r U U := by
  intro self
  obtain ⟨D,g⟩ := TOP2.separate (sep (.eq 0 1)) (fun _ => U) U
  have seen (Z) : r Z D ↔ r Z U ∧ Z = U := g Z
  have ud := (seen U).mpr ⟨self,rfl⟩
  obtain ⟨c,f,minimal⟩ := reg D ⟨U,ud⟩
  have same := ((seen c).mp f).2
  subst c
  exact minimal U self ud

theorem Row.misses (h : Row a ρ P x) (R : Reading a ρ r)
    (down : ∀ b c, P b → edge a ρ c b → P c) (slice : Slice R P)
    (extn : Extensional r) (reg : Stage.Minimal r) (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) :
    Guard.Misses r (h.obj R) :=
  h.missesAt R down slice extn reg (Stage.Cuts.ofAll sep) (irFromEquality reg sep)

variable {R : Reading a ρ r} {m : M} {e : α}

theorem edgeDef (a : I.Levels) (ρ : Fin 8 → M) : Definable₂ (edge a ρ) := by
  unfold Definable₂ edge
  apply Cutoff.dp_sat
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var 0
  refine Fin.cases ?_ (fun k => ?_) j
  · exact dt_var 1
  · exact dt_const (ρ k)

theorem rowDef (a : I.Levels) (ρ : Fin 8 → M) {low : M → M → Prop}
    (d : Definable₂ low) : Definable₂ (fun i => Row a ρ (low i)) := by
  have dw : Definable (fun x => sat (ext x ρ) a.upper) := Reading.upperDef
  have ed := edgeDef a ρ
  unfold Definable₂ Row
  apply dp_and (app₁ dw (dt_var 1))
  apply dp_all
  exact dp_iff (app₂ ed (dt_var 0) (dt_var 2))
    (dp_and (app₂ d (dt_var 1) (dt_var 0)) (app₁ dw (dt_var 0)))

/-- The level action is required only on names built by a low-row step.
The intensional predicate selecting an old representative is low. -/
structure Steps (R : Reading a ρ r) (m : M) (e : α) where
  low : M → M → Prop
  known : Definable₂ low
  down : ∀ x y, low (num 0) x → edge a ρ y x → low (num 0) y
  slice : Slice R (low (num 0))
  start : ∃ x, low (S (num 0)) x ∧ Row a ρ (low (num 0)) x
  next : ∀ i, le i m → ∀ x, low (S i) x → ∀ u : Row a ρ (low i) x,
    ∃ y, ∃ v : Row a ρ (low (S i)) y,
      (lt i m → low (S (S i)) y) ∧ Entry r e (u.obj R) (v.obj R)

variable [IsPA M]

theorem Steps.reach (T : Steps R m e) (i : M) (hi : le i m) :
    ∃ x, T.low (S i) x ∧ Row a ρ (T.low i) x := by
  let A := fun j => Row a ρ (T.low j)
  let U := fun j => le j m → ∃ x, T.low (S j) x ∧ A j x
  have d : Definable U := by
    have d₁ := T.known
    have d₂ : Definable₂ A := rowDef a ρ T.known
    unfold Definable U
    apply dp_imp (dp_or (dp_lt (dt_var 0) (dt_const m)) (dp_eq (dt_var 0) (dt_const m)))
    apply dp_ex
    exact dp_and (app₂ d₁ (dt_add (dt_var 1) (dt_const (num 1))) (dt_var 0))
      (app₂ d₂ (dt_var 1) (dt_var 0))
  have step : ∀ j, U j → U (S j) := by
    intro j ih jsmall
    have below := lt_of_lt_of_le (lt_succ_self j) jsmall
    obtain ⟨x,p,u⟩ := ih (le_of_lt below)
    obtain ⟨y,v,lo,_⟩ := T.next j (le_of_lt below) x p u
    exact ⟨y,lo below,v⟩
  exact induction_on i d (fun _ => T.start) step hi

theorem Steps.initial (T : Steps R m e) (seed : α) (cuts : Stage.Cuts r)
    (extn : Extensional r) (reg : Stage.Minimal r) (ir : ∀ z, ¬ r z z) :
    ∃ Y, R.Indexed m Y ∧ (∀ i, le i m → Entry r e (Y i) (Y (S i))) ∧
      r (Y (num 0)) (Y (S (num 0))) ∧ G.Closed r (Y (num 0)) ∧
      Guard.Misses r (Y (num 0)) := by
  have chooseAt (i : M) : ∃ X : α, ∀ x, ∀ u : Row a ρ (T.low i) x,
      u.obj R = X := by
    by_cases hit : ∃ x, Row a ρ (T.low i) x
    · obtain ⟨y,v⟩ := hit
      exact ⟨v.obj R,fun _ u => u.unique v R extn⟩
    · exact ⟨seed,fun x u => (hit ⟨x,u⟩).elim⟩
  let Y := fun i => Classical.choose (chooseAt i)
  have val {i x} (u : Row a ρ (T.low i) x) : u.obj R = Y i :=
    Classical.choose_spec (chooseAt i) x u
  have indexed : R.Indexed m Y := by
    apply R.indexedOfCodes (rowDef a ρ T.known)
    intro i hi
    obtain ⟨x,_,u⟩ := T.reach i hi
    exact ⟨⟨x,u⟩,fun b v => (val v) ▸ v.names R⟩
  have shift (i) (hi : le i m) : Entry r e (Y i) (Y (S i)) := by
    obtain ⟨x,old,u⟩ := T.reach i hi
    obtain ⟨y,v,_,g⟩ := T.next i hi x old u
    rw [val u,val v] at g
    exact g
  obtain ⟨x,old,u⟩ := T.start
  obtain ⟨y,v,_,_⟩ := T.next _ (zero_le m) x old u
  have member : r (u.obj R) (v.obj R) :=
    (v.member R _).mpr ⟨x,old,u.names R⟩
  have cl := u.closed R T.down
  have missing := u.missesAt R T.down T.slice extn reg cuts ir
  rw [val u,val v] at member
  rw [val u] at cl missing
  exact ⟨Y,indexed,shift,member,cl,missing⟩

theorem Steps.traceOf (T : Steps R m e) {V W : α}
    (support : Support r) (extn : Extensional r)
    (put : Critical.Adjoin r) (reg : Stage.Minimal r) :
    Nonempty (R.Trace m V W e) := by
  obtain ⟨Y,indexed,shift,member,cl,missing⟩ :=
    T.initial V (Stage.Cuts.ofAll support.separation) extn reg
      (irFromEquality reg support.separation)
  exact ⟨⟨support,extn,put,reg,Y,indexed,shift,member,cl,.inl missing⟩⟩

end LTF.TOP3.Unit
