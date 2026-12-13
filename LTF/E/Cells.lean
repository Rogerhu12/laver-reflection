import LTF.E.BitConflicts

/-! Positive cells, bottom, and the input ranges of a record. -/
namespace LTF.E
open Laver Laver.Columns

inductive Cell
  | bot
  | pos (p : Nat) (a : Fin 6 → Nat)

namespace Cell

variable {s h t u v j k H b : Nat} {B : Col} {x y z : Cell}

def marker : Cell → Nat
  | bot => 0
  | pos p _ => p

def cut : Cell → Nat
  | bot => 0
  | pos _ a => a 0

def top : Cell → Nat
  | bot => 0
  | pos _ a => a 5

def Below : Cell → Cell → Prop
  | _, bot => False
  | bot, pos _ _ => True
  | pos _ a, pos p _ => a 5 < p

def AtMost (x y : Cell) : Prop := x = y ∨ x.Below y

def Valid (h t : Nat) : Cell → Prop
  | bot => True
  | pos p a => h ≤ p ∧ p < a 0 ∧ (∀ i j, i < j → a i < a j) ∧ a 5 < t

def move (s j : Nat) : Cell → Cell
  | bot => bot
  | pos p a => pos (act s j p) (fun i => act s j (a i))

private theorem at_top {a : Fin 6 → Nat} (f : ∀ i j, i < j → a i < a j)
    (i : Fin 6) : a i ≤ a 5 := by
  by_cases e : i = 5
  · rw [e]; exact Nat.le_refl _
  · exact Nat.le_of_lt (f _ _ (by omega))

theorem Valid.move (a : x.Valid h t) (ht : t ≤ s) (hj : act s j t ≤ v)
    (hv : v < s) : (x.move s j).Valid h v := by
  cases x with
  | bot => trivial
  | pos p f =>
    obtain ⟨hp,hf,hs,he⟩ := a
    have lt (i : Fin 6) := Nat.lt_of_le_of_lt (at_top hs i) he
    have pt := Nat.lt_trans hf (lt 0)
    have sm {w : Nat} (hw : w < t) : act s j w < s :=
      Nat.lt_of_le_of_lt (Nat.le_trans (act_mono (Nat.le_of_lt hw)) hj) hv
    exact ⟨Nat.le_trans hp (act_ge (Nat.le_trans (Nat.le_of_lt pt) ht) j),
      act_strict (sm pt) hf, fun i l hil => act_strict (sm (lt i)) (hs i l hil),
      Nat.lt_of_lt_of_le (act_strict (sm he) he) hj⟩

theorem Valid.fixed (a : x.Valid h t) (hf : Fix s j t) : x.move s j = x := by
  cases x with
  | bot => rfl
  | pos p f =>
    obtain ⟨_,hp,hs,he⟩ := a
    have lt (i : Fin 6) := Nat.lt_of_le_of_lt (at_top hs i) he
    have eq : (fun i => act s j (f i)) = f := funext (fun i => hf _ (lt i))
    rw [Cell.move, hf p (Nat.lt_trans hp (lt 0)), eq]

theorem move_comp (x : Cell) (s j k : Nat) :
    (x.move s j).move s k = x.move s (comp s k j) := by
  cases x with
  | bot => rfl
  | pos p f => simp only [move,act_comp]

theorem move_lift (x : Cell) (s j k : Nat) :
    (x.move s j).move s (table s j k) = (x.move s k).move s j := by
  rw [move_comp,comp_intertwine,move_comp]

def slots (s h : Nat) : Slots s h Cell where
  ok t x := t < s ∧ x.Valid h t
  push j _ x := x.move s j
  valid a _ e hv := ⟨hv,a.2.move (Nat.le_of_lt a.1) e hv⟩
  unit a := a.2.fixed (fun _ hi => act_zero (Nat.le_of_lt (Nat.lt_trans hi a.1)))
  mul _ _ _ _ _ _ _ := move_comp _ _ _ _
  fixed a _ hf _ _ := (a.2.fixed hf).trans (a.2.fixed
    (fun _ hi => act_zero (Nat.le_of_lt (Nat.lt_trans hi a.1)))).symm

theorem Valid.marker_lt (a : x.Valid h t) (ht : 0 < t) : x.marker < t := by
  cases x with
  | bot => exact ht
  | pos p f =>
    obtain ⟨_,hp,hs,he⟩ := a
    exact Nat.lt_trans hp (Nat.lt_of_le_of_lt (at_top hs 0) he)

theorem Valid.cut_le (a : x.Valid h t) : x.cut ≤ x.top := by
  cases x with
  | bot => exact Nat.le_refl _
  | pos _ _ => exact at_top a.2.2.1 0

theorem move_marker (x : Cell) (hj : Row s h j) (hh : 0 < h) :
    (x.move s j).marker = act s j x.marker := by
  cases x with
  | bot => exact (hj.fix 0 hh).symm
  | pos _ _ => rfl

theorem move_cut (x : Cell) (hj : Row s h j) (hh : 0 < h) :
    (x.move s j).cut = act s j x.cut := by
  cases x with
  | bot => exact (hj.fix 0 hh).symm
  | pos _ _ => rfl

private theorem act_lt_iff {a b : Nat} (hb : act s j b < s) :
    act s j a < act s j b ↔ a < b := by
  constructor
  · intro f
    exact Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt f (act_mono le))
  · intro f
    exact act_strict (Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt f)) hb) f

theorem move_below (x : Cell) (hy : act s j y.marker < s) :
    (x.move s j).Below (y.move s j) ↔ x.Below y := by
  cases x <;> cases y
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact act_lt_iff hy

theorem below_fixed (x : Cell) (hy : y.marker < u) (hj : Fix s j u) :
    x.Below (y.move s j) ↔ x.Below y := by
  cases y with
  | bot => cases x <;> exact Iff.rfl
  | pos p f =>
    cases x with
    | bot => exact Iff.rfl
    | pos q g =>
      change g 5 < act s j p ↔ g 5 < p
      rw [hj p hy]

theorem Valid.fixed_below (hx : x.Valid h t) (a : x.Below y)
    (hy : y.marker < u) (hj : Fix s j u) : x.move s j = x := by
  cases y with
  | bot => cases x <;> exact False.elim a
  | pos p g =>
    cases x with
    | bot => rfl
    | pos q f =>
      obtain ⟨hq,hf,hs,_⟩ := hx
      exact Valid.fixed (x := pos q f) (h := h) ⟨hq,hf,hs,Nat.lt_trans a hy⟩ hj

variable {D X : Type} {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
  {cell : X → Cell} {d : Source (D × Cell × Cell)}

/-- The old tuple includes the two independent cell arguments. -/
def bundle (M : Slots s h D) : Slots s h (D × Cell × Cell) :=
  M.prod ((slots s h).prod (slots s h))

structure Projection (L : Slots s h X) (cell : X → Cell) : Prop where
  valid : ∀ {t x}, L.ok t x → (cell x).Valid h t
  push : ∀ {t x v j}, L.ok t x → Row s h j → act s j t ≤ v → v < s →
    cell (L.push j v x) = (cell x).move s j

theorem slotsProjection : Projection (slots s h) id :=
  ⟨fun a => a.2,fun _ _ _ _ => rfl⟩

/-- Separation is checked even on malformed old tuples. In particular an
arbitrary source satisfying the prefix laws need not come from a qualified
record. -/
def range (s : Nat) (cell : X → Cell) (d : Source (D × Cell × Cell)) (x y : X) : Prop :=
  d.p.2.2.marker < d.c ∧ d.p.2.1.Below d.p.2.2 ∧
    (d.p.2.1.move s d.P).Below d.p.2.2 ∧
    (cell x).AtMost d.p.2.1 ∧ (cell y).Below d.p.2.2

private theorem oldMarker (src : Source.Valid (bundle M) b d)
    (hj : act s j (d.PO b) < s) :
    act s j d.p.2.1.marker < s ∧ act s j d.p.2.2.marker < s := by
  have ht := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt src.before)) hj
  have ho : 0 < d.O 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) src.cut
  exact ⟨Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt (Valid.marker_lt src.param.2.1.2 ho))) ht,
    Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt (Valid.marker_lt src.param.2.2.2 ho))) ht⟩

theorem rangeBack : RangeBack (bundle M) L b (range s cell) := by
  intro d j t x y src hj hf gap ht _ _
  obtain ⟨_,hc⟩ := oldMarker src (Nat.lt_trans gap ht)
  have sm := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt (Nat.lt_trans src.cut src.before)))
    (Nat.lt_trans gap ht)
  simp only [range,Source.shift,bundle,Slots.prod,slots,move_marker _ hj (Nat.succ_pos _),
    move_lift, move_below _ hc, act_lt_iff sm]
  constructor
  · rintro ⟨h,a,p,ex,ey⟩
    rw [Valid.fixed_below src.param.2.1.2 a h hf] at ex
    exact ⟨h,a,p,ex,(below_fixed _ h hf).mp ey⟩
  · rintro ⟨h,a,p,ex,ey⟩
    refine ⟨h,a,p,?_,(below_fixed _ h hf).mpr ey⟩
    rw [Valid.fixed_below src.param.2.1.2 a h hf]
    exact ex

theorem rangeMove (proj : Projection L cell) :
    RangeMove (bundle M) L b (range s cell) := by
  intro d j t x y src hj gap _ ht hx hy ran
  obtain ⟨hd,hc⟩ := oldMarker src (Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt gap)) ht)
  have sm := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt
    (Nat.lt_trans src.cut (Nat.lt_trans src.before gap)))) ht
  obtain ⟨h,a,p,ex,ey⟩ := ran
  simp only [range,Source.shift,bundle,Slots.prod,slots,move_marker _ hj (Nat.succ_pos _),
    move_lift, proj.push hx hj (Nat.le_refl _) ht, proj.push hy hj (Nat.le_refl _) ht,
    move_below _ hc, act_lt_iff sm]
  refine ⟨h,a,p,?_,ey⟩
  rcases ex with eq | lt
  · exact Or.inl (congrArg (move s j) eq)
  · exact Or.inr ((move_below _ hd).mpr lt)

private theorem Valid.marker_le_top (a : x.Valid h t) : x.marker ≤ x.top := by
  cases x with
  | bot => exact Nat.le_refl _
  | pos _ _ => exact Nat.le_trans (Nat.le_of_lt a.2.1) a.cut_le

private theorem strictTop (a : x.Below y) (hy : y.marker < u) : x.top < u := by
  cases x with
  | bot => exact Nat.lt_of_le_of_lt (Nat.zero_le _) hy
  | pos p f =>
    cases y with
    | bot => exact False.elim a
    | pos _ _ => exact Nat.lt_trans a hy

private theorem Valid.monotoneTop (hy : y.Valid h v)
    (a : x.AtMost y) : x.top ≤ y.top := by
  rcases a with rfl | lt
  · exact Nat.le_refl _
  cases x with
  | bot => exact Nat.zero_le _
  | pos p f =>
    cases y with
    | bot => exact False.elim lt
    | pos q g => exact Nat.le_trans (Nat.le_of_lt lt) hy.marker_le_top

theorem move_top (x : Cell) (hj : Row s h j) (hh : 0 < h) :
    (x.move s j).top = act s j x.top := by
  cases x with
  | bot => exact (hj.fix 0 hh).symm
  | pos _ _ => rfl

theorem rangeSafe {L : Slots s (B H+1) X} (cell : X → Cell)
    {d : Source (D × Cell × Cell)} {t : Nat} {x y : X}
    (src : Source.Valid (bundle M) b d) (_hs : d.PO b < t) (_ht : t < s)
    (_hx : L.ok t x) (_hy : L.ok t y) (ran : range s cell d x y) :
    (cell x).top < d.c ∧ (cell y).top < d.c ∧ act s d.P (cell x).top < d.c := by
  obtain ⟨hc,hd,ha,hx',hy'⟩ := ran
  have h₁ := Valid.monotoneTop src.param.2.1.2 hx'
  have h₂ := strictTop ha hc
  rw [move_top _ src.row (Nat.succ_pos _)] at h₂
  exact ⟨Nat.lt_of_le_of_lt h₁ (strictTop hd hc),strictTop hy' hc,
    Nat.lt_of_le_of_lt (act_mono h₁) h₂⟩

theorem range_iff {x y : X} {p : Nat} {a : Fin 6 → Nat}
    (src : Source.Valid (bundle M) b d) (hc : d.p.2.2 = pos p a) (he : d.c = a 0)
    (sep : d.p.2.1.Below d.p.2.2) (ps : (d.p.2.1.move s d.P).Below d.p.2.2) :
    range s cell d x y ↔ (cell x).AtMost d.p.2.1 ∧ (cell y).Below d.p.2.2 := by
  have data : d.p.2.2.Valid (B H + 1) (d.O 0) := src.param.2.2.2
  have mark : d.p.2.2.marker < d.c := by
    rw [hc,he]
    rw [hc] at data
    exact data.2.1
  exact ⟨fun f => f.2.2.2,fun f => ⟨mark,sep,ps,f⟩⟩

theorem Projection.extend (proj : Projection L cell)
    {x : X} {z : Nat} (hh : B H + 1 ≤ s) (hx : L.ok t x) (ht : t ≤ z) (hz : z < s) :
    cell (L.push 0 z x) = cell x := by
  have ts := Nat.le_trans ht (Nat.le_of_lt hz)
  rw [proj.push hx (Row.id hh) (by rw [act_zero ts]; exact ht) hz]
  exact (proj.valid hx).fixed (fun _ hi => act_zero (Nat.le_trans (Nat.le_of_lt hi) ts))

theorem rangeExtend (proj : Projection L cell)
    {d : Source (D × Cell × Cell)} {t z : Nat} {x y : X}
    (src : Source.Valid (bundle M) b d) (_hs : d.PO b < t) (ht : t ≤ z) (hz : z < s)
    (hx : L.ok t x) (hy : L.ok t y) :
    range s cell d (L.push 0 z x) (L.push 0 z y) ↔ range s cell d x y := by
  unfold range
  rw [proj.extend src.left.base hx ht hz,proj.extend src.left.base hy ht hz]

private theorem act_inj_below {a b : Nat} (ht : act s j t < s)
    (ha : a < t) (hb : b < t) (eq : act s j a = act s j b) : a = b := by
  have lt {i : Nat} (hi : i < t) := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt hi)) ht
  rcases Nat.lt_trichotomy a b with h|h|h
  · exact False.elim (Nat.ne_of_lt (act_strict (lt ha) h) eq)
  · exact h
  · exact False.elim (Nat.ne_of_lt (act_strict (lt hb) h) eq.symm)

theorem Valid.injective (hx : x.Valid h t) (hy : y.Valid h u)
    (hu : u ≤ t) (ht : act s j t < s) (eq : x.move s j = y.move s j) : x = y := by
  cases x <;> cases y
  · rfl
  · cases eq
  · cases eq
  case pos.pos p f q g =>
    obtain ⟨_,hp,hs,he⟩ := hx
    obtain ⟨_,hq,gs,ge⟩ := hy
    have flt (i : Fin 6) := Nat.lt_of_le_of_lt (at_top hs i) he
    have glt (i : Fin 6) := Nat.lt_of_le_of_lt (at_top gs i) (Nat.lt_of_lt_of_le ge hu)
    obtain ⟨ep,ef⟩ := pos.inj eq
    have pq := act_inj_below ht (Nat.lt_trans hp (flt 0)) (Nat.lt_trans hq (glt 0)) ep
    have fg := funext (fun i => act_inj_below ht (flt i) (glt i) (congrFun ef i))
    rw [pq,fg]

/-- Range is reflected as well as preserved, covering the negative sign on
queries outside the allowed cells. -/
theorem rangeMoveIff (proj : Projection L cell)
    {d : Source (D × Cell × Cell)} {t j : Nat} {x y : X}
    (src : Source.Valid (bundle M) b d) (hj : Row s (B H+1) j)
    (gap : d.PO b < t) (ts : t < s) (ht : act s j t < s)
    (hx : L.ok t x) (hy : L.ok t y) :
    range s cell (d.shift (bundle M) j) (L.push j (act s j t) x) (L.push j (act s j t) y)
      ↔ range s cell d x y := by
  refine ⟨?_,rangeMove proj src hj gap ts ht hx hy⟩
  obtain ⟨hd,hc⟩ := oldMarker src (Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt gap)) ht)
  have sm := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt
    (Nat.lt_trans src.cut (Nat.lt_trans src.before gap)))) ht
  intro ran
  simp only [range,Source.shift,bundle,Slots.prod,slots,move_marker _ hj (Nat.succ_pos _),
    move_lift, proj.push hx hj (Nat.le_refl _) ht, proj.push hy hj (Nat.le_refl _) ht,
    move_below _ hc, act_lt_iff sm] at ran
  obtain ⟨h,a,p,ex,ey⟩ := ran
  refine ⟨h,a,p,?_,ey⟩
  rcases ex with eq|lt
  · exact Or.inl ((proj.valid hx).injective src.param.2.1.2
      (Nat.le_of_lt (Nat.lt_trans src.before gap)) ht eq)
  · exact Or.inr ((move_below _ hd).mp lt)

def column (a : Fin 6 → Nat) : Col :=
  fun i => if hi : i < 6 then a ⟨i,hi⟩ else 0

theorem Valid.front {a : Fin 6 → Nat} {p : Nat}
    (ha : (pos p a).Valid h t) (ht : t ≤ s) : Front s h 5 (column a) := by
  obtain ⟨hp,hf,hg,he⟩ := ha
  refine ⟨⟨Nat.lt_of_lt_of_le he ht,?_⟩,Nat.le_trans hp (Nat.le_of_lt hf)⟩
  intro i j hij hj
  have hi' : i < 6 := by omega
  have hj' : j < 6 := by omega
  simp [column, hi', hj']
  exact hg _ _ hij

theorem Valid.own (a : x.Valid h t) : x.Valid h (x.top+1) := by
  cases x with
  | bot => trivial
  | pos _ _ => exact ⟨a.1,a.2.1,a.2.2.1,Nat.lt_succ_self _⟩

theorem slotOrder (hh : 0 < h) :
    SlotOrder (slots s h) Cell.top (fun _ x y => x = y) where
  cutMove _ hj _ _ := move_top _ hj hh
  mono := by
    intro t x y j v _ _ eq _ _ _
    exact congrArg (move s j) eq
  back := by
    intro t x j v hx _ hf _ _
    exact (hx.2.own.fixed hf).trans ((slots s h).unit hx).symm

/-- Eligibility of bottom does not require a row. -/
def eligible (s : Nat) : Cell → Col → Prop
  | bot, _ => True
  | pos _ a, T => Eligible s (column a) T

theorem eligible_test : Test (slots s h) 6 (eligible s) := by
  constructor
  · intro T x j _ hx _ _ e
    cases x with
    | bot => trivial
    | pos p a =>
      have f := hx.2.front (Nat.le_of_lt hx.1)
      obtain ⟨q,w⟩ := Eligible.move e (Nat.le_of_lt (f.lt (Nat.zero_le _))) j
      refine ⟨q,w.small,w.fix,?_,w.guard⟩
      intro i hi
      have lt : i < 6 := by omega
      change act s q (column (fun i => act s j (a i)) i) = _
      simpa [image,column,lt] using w.agree i hi
  · intro S T x _ _ hx e le a
    have eq : (slots s h).push 0 (T 0) x = x := (slots s h).unit (t := S 0) hx
    rw [eq]
    cases x with
    | bot => trivial
    | pos _ _ => exact Eligible.raise a e le


end Cell
end LTF.E
