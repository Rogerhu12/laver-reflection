import LTF.E.Compression
import LTF.E.Signs

/-! Interpreting the finite sign calculus on usable columns with typed
parameters. A chain need not have a successor after its last column. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H r n m : Nat} {B : Col} {C : Nat → Col} {X Y : Type}

theorem Run.time (u : Run s H B n C) : C 0 0 ≤ C n 0 := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n =>
    exact Nat.le_of_lt ((Edge.along u.edges (Nat.zero_lt_succ _) (Nat.le_refl _)).before
      (Nat.zero_le _) (Nat.zero_le _))

@[ext] structure Point (H : Nat) (B : Col) (P : Slots s (B H+1) X) where
  col : Col
  arg : X
  use : Edge s H B col
  valid : P.ok (col 0) arg

variable {P : Slots s (B H+1) X} {Q : Slots s (B H+1) Y}
  {A : X → Col → Prop} {D : X × Y → Col → Prop}

namespace Point

def Step (n : Nat) (w v : Point H B P) : Prop :=
  ∃ C, Run s H B n C ∧ C 0 = w.col ∧ C n = v.col ∧
    v.arg = P.push 0 (v.col 0) w.arg

def Move (w v : Point H B P) : Prop :=
  ∃ j, Row s (B H+1) j ∧ act s j (w.col H) < s ∧
    v.col = image s j w.col ∧ v.arg = P.push j (act s j (w.col 0)) w.arg

def finish (u : Run s H B n C) {x : X} (hx : P.ok (C 0 0) x) : Point H B P where
  col := C n
  arg := P.push 0 (C n 0) x
  use := u.atPos (Nat.le_refl _)
  valid := P.extOk hx (frontOf u.first).base u.time
    ((u.atPos (Nat.le_refl _)).dst.lt (Nat.zero_le _))

theorem first_last (u : Run s H B n C) {x : X} (hx : P.ok (C 0 0) x) :
    Step n (P := P) ⟨C 0, x, u.first, hx⟩ (finish u hx) :=
  ⟨C, u, rfl, rfl, rfl⟩

def frame (H : Nat) (B : Col) (P : Slots s (B H+1) X) : Signs.Frame (Point H B P) where
  Step := Step
  Move := Move
  refl w := ⟨fun _ => w.col, ⟨w.use, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩,
             rfl, rfl, (P.unit w.valid).symm⟩
  split := by
    intro n m w v h
    obtain ⟨C, u, hw, hv, eq⟩ := h
    have hx : P.ok (C 0 0) w.arg := by rw [hw]; exact w.valid
    have a := u.take (Nat.le_add_right _ _)
    have b := u.drop
    refine ⟨finish a hx, ⟨C, a, hw, rfl, rfl⟩, ⟨_, b, rfl, hv, ?_⟩⟩
    rw [eq, ← hv]
    have h₀ := (frontOf u.first).base
    have h₁ := (a.atPos (Nat.le_refl _)).dst.lt (Nat.zero_le _)
    have h₂ := (u.atPos (Nat.le_refl _)).dst.lt (Nat.zero_le _)
    exact (P.afterExt hx h₀ a.time h₁ (Row.id h₀)
      (by rw [act_zero (Nat.le_of_lt h₁)]; exact b.time) h₂).symm

def fst (w : Point H B (P.prod Q)) : Point H B P :=
  ⟨w.col, w.arg.1, w.use, w.valid.1⟩

/-- Projecting the new input preserves comparison and lets any old chain
be lifted from any initial new value. -/
def forget (H : Nat) (B : Col) (P : Slots s (B H+1) X) (Q : Slots s (B H+1) Y) :
    Signs.Forget (frame H B (P.prod Q)) (frame H B P) where
  proj := fst
  step h := by
    obtain ⟨C, u, x, y, e⟩ := h
    exact ⟨C, u, x, y, congrArg Prod.fst e⟩
  move h := by
    obtain ⟨j, hj, x, y, e⟩ := h
    exact ⟨j, hj, x, y, congrArg Prod.fst e⟩
  lift := by
    intro n w v h
    obtain ⟨C, u, hw, hv, eq⟩ := h
    have hx : (P.prod Q).ok (C 0 0) w.arg := by rw [hw]; exact w.valid
    refine ⟨finish u hx, ⟨C, u, hw, rfl, rfl⟩, ?_⟩
    apply Point.ext
    · exact hv
    · change P.push 0 (C n 0) w.arg.1 = v.arg
      rw [hv]; exact eq.symm

end Point

def Test.interp (a : Test P r A) (hr : r ≤ H) : Signs.Test (Point.frame H B P) where
  holds w := A w.arg w.col
  stable := by
    intro n w v e p
    obtain ⟨C, u, hw, hv, eq⟩ := e
    change A w.arg w.col at p
    change A v.arg v.col
    rw [eq, ← hv]
    rw [← hw] at p
    have hx : P.ok (C 0 0) w.arg := by rw [hw]; exact w.valid
    cases n with
    | zero => rwa [P.unit hx]
    | succ n =>
      exact a.edge hr (Edge.along u.edges (Nat.zero_lt_succ _) (Nat.le_refl _))
        u.first.sep hx p
  cov := by
    intro w v e p
    obtain ⟨j, hj, ht, hv, eq⟩ := e
    change A v.arg v.col
    rw [eq, hv]
    exact (a.weaken hr).move (frontOf w.use) w.valid hj ht p


/-- Existential projection is a prefix test in its own right. At rank
zero both arguments are extended when the last coordinate increases. -/
def bindInput (Q : Slots s (B H+1) Y) (D : X × Y → Col → Prop)
    (x : X) (T : Col) : Prop := ∃ y, Q.ok (T 0) y ∧ D (x,y) T

theorem Test.bindInput_test (a : Test (P.prod Q) r D) : Test P r (bindInput Q D) := by
  constructor
  · intro T x j ht hx hj hu p
    obtain ⟨y, hy, b⟩ := p
    have hv := (ht.map hu).lt (Nat.zero_le _)
    exact ⟨Q.push j (act s j (T 0)) y, Q.valid hy hj (Nat.le_refl _) hv,
      a.move ht ⟨hx, hy⟩ hj hu b⟩
  · intro S T x hs ht hx eq le p
    obtain ⟨y, hy, b⟩ := p
    have h : S 0 ≤ T 0 := by
      cases r with
      | zero => exact le
      | succ i => exact Nat.le_of_eq (eq 0 (Nat.zero_lt_succ _))
    exact ⟨Q.push 0 (T 0) y, Q.extOk hy hs.base h (ht.lt (Nat.zero_le _)),
      a.raise hs ht ⟨hx, hy⟩ eq le b⟩

theorem Test.projects (a : Test (P.prod Q) r D) (hr : r ≤ H) :
    Signs.Projects (Point.forget H B P Q) (a.interp hr)
      (a.bindInput_test.interp hr) := by
  intro w
  constructor
  · rintro ⟨y, hy, d⟩
    exact ⟨⟨w.col, (w.arg,y), w.use, w.valid, hy⟩, rfl, d⟩
  · rintro ⟨u, rfl, d⟩
    exact ⟨u.arg.2, u.valid.2, d⟩

/-- The concrete command realizes rejection of the projection. A context
in the sign calculus is unrestricted except for its two transport laws. -/
theorem Test.bindReject (a : Test (P.prod Q) r D) (hr : r < H) :
    Signs.Reject (a.bindInput_test.interp (Nat.le_of_lt hr))
      ((command_test a).interp hr) := by
  constructor
  · intro w p q
    obtain ⟨y, hy, b⟩ := p
    exact instance_clash a ((frontOf w.use).cut hr) w.valid hy q b
  · intro G n cl w v step g
    obtain ⟨C, u, hw, hv, eq⟩ := step
    let Γ := fun (z : X) (T : Col) => ∃ e : Edge s H B T, ∃ hz : P.ok (T 0) z,
      G ⟨T, z, e, hz⟩
    have hx : P.ok (C 0 0) w.arg := by rw [hw]; exact w.valid
    change command P Q r D v.arg v.col
    rw [eq, ← hv]
    refine abstraction (Γ := Γ) a hr ?_ ?_ u hx ?_
    · intro T z j e hz hj ht p
      obtain ⟨_, _, q⟩ := p
      have h₀ := (e.dst.map ht).lt (Nat.zero_le _)
      exact ⟨mapBase e hj ht, P.valid hz hj (Nat.le_refl _) h₀,
        G.cov ⟨j, hj, ht, rfl, rfl⟩ q⟩
    · intro L z y t hz hy p b
      obtain ⟨_, _, q⟩ := p
      exact cl (Point.first_last t hz) ⟨q, y, hy, b⟩
    · rw [hw]
      exact ⟨w.use, w.valid, g⟩

/-- Canonical singleton domain for rejection without a fresh variable. -/
def Slots.singleton (s h : Nat) : Slots s h Unit where
  ok _ _ := True
  push _ _ _ := ()
  valid _ _ _ _ := trivial
  unit _ := rfl
  mul _ _ _ _ _ _ _ := rfl
  fixed _ _ _ _ _ := rfl

theorem Test.ignoreInput (a : Test P r A) (Q : Slots s (B H+1) Y) :
    Test (P.prod Q) r (fun p T => A p.1 T) :=
  ⟨fun ht hx hj hu p => a.move ht hx.1 hj hu p,
   fun hs ht hx eq le p => a.raise hs ht hx.1 eq le p⟩

def rejection (P : Slots s (B H+1) X) (r : Nat) (A : X → Col → Prop) : X → Col → Prop :=
  command P (Slots.singleton s (B H+1)) r (fun p T => A p.1 T)

theorem Test.rejection_test (a : Test P r A) : Test P (r+1) (rejection P r A) :=
  command_test (a.ignoreInput (Slots.singleton _ _))

theorem Test.reject (a : Test P r A) (hr : r < H) :
    Signs.Reject (a.interp (Nat.le_of_lt hr)) (a.rejection_test.interp hr) := by
  have h := (a.ignoreInput (Slots.singleton _ _)).bindReject hr
  constructor
  · intro w p q
    exact h.clash (w := w) ⟨(), trivial, p⟩ q
  · intro G n cl w v e g
    apply h.abstracted (P := G) (n := n) _ e g
    intro x y f t
    obtain ⟨_, _, b⟩ := t.2
    exact cl f ⟨t.1, b⟩


/-- A common prefix bound for two readings. No compatibility between the
readings is assumed. -/
structure Two (P : Slots s (B H+1) X) (r : Nat) where
  pos : X → Col → Prop
  neg : X → Col → Prop
  hp : Test P r pos
  hn : Test P r neg

namespace Two

def pair (a : Two P r) (hr : r < H) : Signs.Pair (Point.frame H B P) where
  pos := a.hp.interp (Nat.le_of_lt hr)
  neg := a.hn.interp (Nat.le_of_lt hr)
  kp := a.hp.rejection_test.interp hr
  kn := a.hn.rejection_test.interp hr
  rp := a.hp.reject hr
  rn := a.hn.reject hr

def flip (a : Two P r) : Two P r := ⟨a.neg, a.pos, a.hn, a.hp⟩

def conj (a b : Two P r) : Two P (r+2) where
  pos := rejection P (r+1) (rejection P r (fun x T => a.pos x T ∧ b.pos x T))
  neg := rejection P (r+1) (fun x T => rejection P r a.neg x T ∧ rejection P r b.neg x T)
  hp := (a.hp.both b.hp).rejection_test.rejection_test
  hn := (a.hn.rejection_test.both b.hn.rejection_test).rejection_test

theorem conjRule (a b : Two P r) (hr : r+2 < H) :
    Signs.Conjunction (a.pair (by omega)) (b.pair (by omega)) ((a.conj b).pair hr)
      ((a.hp.both b.hp).rejection_test.interp (by omega)) :=
  ⟨(a.hp.both b.hp).reject (by omega), (a.hp.both b.hp).rejection_test.reject (by omega),
   (a.hn.rejection_test.both b.hn.rejection_test).reject (by omega)⟩

/-- The binder tests eligibility at each new value, before forgetting it. -/
def existsInput (a : Two (P.prod Q) r) (d : Test (P.prod Q) r D) : Two P (r+2) where
  pos := rejection P (r+1) (command P Q r (fun z T => D z T ∧ a.pos z T))
  neg := command P Q (r+1) (fun z T => D z T ∧ rejection (P.prod Q) r a.neg z T)
  hp := (command_test (d.both a.hp)).rejection_test
  hn := command_test ((d.weaken (Nat.le_succ r)).both a.hn.rejection_test)

theorem existsRule (a : Two (P.prod Q) r) (d : Test (P.prod Q) r D) (hr : r+2 < H)
    {Γ : Signs.Test (Point.frame H B P)} {n : Nat}
    (sub : Signs.Evaluation (((Point.forget H B P Q).pull Γ).both (d.interp (by omega)))
      (a.pair (by omega)) n) :
    Signs.Evaluation Γ ((a.existsInput d).pair hr) (n+1) :=
  Signs.Evaluation.ex (a := a.pair (by omega)) (D := d.interp (by omega)) (Point.forget H B P Q)
    ((d.both a.hp).projects (by omega))
    (((d.weaken (Nat.le_succ r)).both a.hn.rejection_test).projects (by omega))
    ((d.both a.hp).bindReject (by omega))
    ((command_test (d.both a.hp)).reject (by omega))
    (((d.weaken (Nat.le_succ r)).both a.hn.rejection_test).bindReject (by omega))
    sub

/-- The negative guard command uses two rejections of eligibility. -/
def guard (a : Two P r) (e : Test P r A) : Two P (r+3) where
  pos := rejection P (r+1) (rejection P r (fun x T => A x T ∧ a.pos x T))
  neg := rejection P (r+2) (fun x T => rejection P (r+1) (rejection P r A) x T ∧
    rejection P r a.neg x T)
  hp := (e.both a.hp).rejection_test.rejection_test.weaken (Nat.le_succ _)
  hn := (e.rejection_test.rejection_test.both
    (a.hn.rejection_test.weaken (Nat.le_succ _))).rejection_test


theorem guardRule (a : Two P r) (e : Test P r A) (hr : r+3 < H) :
    Signs.Conjunction
      (Signs.guardPair (e.reject (by omega)) (e.rejection_test.reject (by omega)))
      (a.pair (by omega)) ((a.guard e).pair hr)
      ((e.both a.hp).rejection_test.interp (by omega)) :=
  ⟨(e.both a.hp).reject (by omega), (e.both a.hp).rejection_test.reject (by omega),
   (e.rejection_test.rejection_test.both
    (a.hn.rejection_test.weaken (Nat.le_succ _))).reject (by omega)⟩

/-- Guarded complementarity follows from ordinary complementarity, with no
assumption about what a formula does on ineligible inputs. -/
theorem guardDual (a : Two P r) (e : Test P r A) (hr : r+3 < H)
    {Γ : Signs.Test (Point.frame H B P)} {k : Nat}
    (sub : Signs.Evaluation (Γ.both (e.interp (by omega))) (a.pair (by omega)) k) :
    Signs.Dual Γ ((a.guard e).pair hr) (2 * Signs.cost k + 6) :=
  (a.guardRule e hr).guarded sub.dual

/-- A common comparison predicate only needs transport to the tested
prefix, not to the entire height under a row. -/
theorem anti (a b : Two P r) (hr : r < H) (cmp : Test P (r+1) A)
    (p : ∀ {x T}, Front s (B H+1) (r+1) T → P.ok (T 0) x →
      A x T → a.pos x T → b.pos x T)
    (q : ∀ {x T}, Front s (B H+1) (r+1) T → P.ok (T 0) x →
      A x T → a.neg x T → b.neg x T) :
    Signs.Anti (cmp.interp hr) (a.pair hr) (b.pair hr) := by
  constructor
  · intro w c k j hj ht y hy t
    have f := (frontOf w.use).cut hr
    have g := f.map ht
    exact k j hj ht y hy (p g (P.valid w.valid hj (Nat.le_refl _) (g.lt (Nat.zero_le _)))
      (cmp.move f w.valid hj ht c) t)
  · intro w c k j hj ht y hy t
    have f := (frontOf w.use).cut hr
    have g := f.map ht
    exact k j hj ht y hy (q g (P.valid w.valid hj (Nat.le_refl _) (g.lt (Nat.zero_le _)))
      (cmp.move f w.valid hj ht c) t)

end Two
end LTF.E
