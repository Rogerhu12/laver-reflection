import Std

/-! Finite, height-sensitive reasoning about pairs of tests.
Each use of rejection is explicit. In particular the availability of an
unbounded operation on tests at a fixed finite height is never assumed. -/

namespace LTF.E.Signs

structure Frame (W : Type) where
  Step : Nat → W → W → Prop
  Move : W → W → Prop
  refl : ∀ w, Step 0 w w
  split : ∀ {n m w v}, Step (n+m) w v → ∃ u, Step n w u ∧ Step m u v

structure Test {W : Type} (F : Frame W) where
  holds : W → Prop
  stable : ∀ {n w v}, F.Step n w v → holds w → holds v
  cov : ∀ {w v}, F.Move w v → holds w → holds v

variable {W : Type} {F : Frame W}

instance : CoeFun (Test F) (fun _ => W → Prop) := ⟨Test.holds⟩

def Test.both (A B : Test F) : Test F where
  holds w := A w ∧ B w
  stable h p := ⟨A.stable h p.1, B.stable h p.2⟩
  cov h p := ⟨A.cov h p.1, B.cov h p.2⟩

local infixr:37 " ⋏ " => Test.both

def Closes (n : Nat) (A : Test F) : Prop :=
  ∀ {w v}, F.Step n w v → A w → False

structure Reject (A B : Test F) : Prop where
  clash : ∀ {w}, A w → B w → False
  abstracted : ∀ {P : Test F} {n : Nat}, Closes n (P ⋏ A) →
    ∀ {w v}, F.Step (n+1) w v → P w → B v

variable {A B C D P Q : Test F} {n m k : Nat}

theorem Frame.cut {w v : W} (h : F.Step n w v) (le : m ≤ n) :
    ∃ u, F.Step m w u ∧ F.Step (n-m) u v := by
  apply F.split
  rwa [Nat.add_sub_of_le le]

theorem Closes.weaken (h : Closes n A) (le : n ≤ m) : Closes m A := by
  intro w v e p
  obtain ⟨_, e₁, _⟩ := Frame.cut e le
  exact h e₁ p

theorem Closes.of_imp (h : Closes n A) (imp : ∀ {w}, B w → A w) : Closes n B :=
  fun e p => h e (imp p)

theorem Reject.after (h : Reject A B) (cl : Closes n (P ⋏ A))
    {w v} (e : F.Step m w v) (le : n+1 ≤ m) (p : P w) : B v := by
  obtain ⟨_, e₁, e₂⟩ := Frame.cut e le
  exact B.stable e₂ (h.abstracted cl e₁ p)

theorem Reject.now (h : Reject A B) (cl : ∀ {w}, P w → A w → False)
    {w v} (e : F.Step 1 w v) (p : P w) : B v :=
  h.abstracted (P := P) (n := 0) (fun _ r => cl r.1 r.2) e p

/-- A pair of possible readings, with the two rejection tests made explicit. -/
structure Pair (F : Frame W) where
  pos : Test F
  neg : Test F
  kp : Test F
  kn : Test F
  rp : Reject pos kp
  rn : Reject neg kn

structure Dual (P : Test F) (a : Pair F) (n : Nat) : Prop where
  direct : Closes n (P ⋏ a.pos ⋏ a.neg)
  inverse : Closes n (P ⋏ a.kp ⋏ a.kn)

variable {a b d : Pair F}

theorem Dual.weaken (h : Dual P a n) (le : n ≤ m) : Dual P a m :=
  ⟨Closes.weaken h.direct le, Closes.weaken h.inverse le⟩

theorem Dual.restrict (h : Dual P a n) (imp : ∀ {w}, Q w → P w) : Dual Q a n :=
  ⟨Closes.of_imp (B := Q ⋏ a.pos ⋏ a.neg) h.direct (fun u => ⟨imp u.1, u.2⟩),
   Closes.of_imp (B := Q ⋏ a.kp ⋏ a.kn) h.inverse (fun u => ⟨imp u.1, u.2⟩)⟩

/-- Splitting on a pair of signs costs one abstraction plus the cost for
the two rejections. Both abstractions use the same initial segment. -/
theorem Dual.branch (h : Dual P a n) (imp : ∀ {w}, Q w → P w)
    (hp : Closes m (Q ⋏ a.pos)) (hn : Closes k (Q ⋏ a.neg)) :
    Closes (max m k + 1 + n) Q := by
  intro w v e q
  obtain ⟨u, e₁, e₂⟩ := F.split e
  exact h.inverse e₂ ⟨imp (Q.stable e₁ q),
    a.rp.after hp e₁ (by omega) q, a.rn.after hn e₁ (by omega) q⟩

/-- The three rejection instances used in constructing a conjunction. -/
structure Conjunction (a b d : Pair F) (aux : Test F) : Prop where
  inner : Reject (a.pos ⋏ b.pos) aux
  outer : Reject aux d.pos
  negative : Reject (a.kn ⋏ b.kn) d.neg

variable {aux : Test F}

theorem Conjunction.dual (h : Conjunction a b d aux)
    (ha : Dual P a n) (hb : Dual P b n) : Dual P d (2*n+3) := by
  constructor
  · let Q := P ⋏ d.neg
    have inner : Closes (n+1) (Q ⋏ a.pos ⋏ b.pos) := by
      intro w v e r
      have ak := a.rn.abstracted (P := P ⋏ a.pos) (n := n)
        (fun f t => ha.direct f ⟨t.1.1, t.1.2, t.2⟩) e ⟨r.1.1, r.2.1⟩
      have bk := b.rn.abstracted (P := P ⋏ b.pos) (n := n)
        (fun f t => hb.direct f ⟨t.1.1, t.1.2, t.2⟩) e ⟨r.1.1, r.2.2⟩
      exact h.negative.clash ⟨ak, bk⟩ (d.neg.stable e r.1.2)
    intro w v e r
    exact h.outer.clash (h.inner.after inner e (by omega) ⟨r.1, r.2.2⟩)
      (d.pos.stable e r.2.1)
  · let Q := P ⋏ d.kp ⋏ d.kn
    have an : Closes 1 (Q ⋏ a.neg) := by
      intro w v e r
      have f := h.negative.now (P := a.neg) (fun p u => a.rn.clash p u.1) e r.2
      exact d.rn.clash f (d.kn.stable e r.1.2.2)
    have bn : Closes 1 ((Q ⋏ a.pos) ⋏ b.neg) := by
      intro w v e r
      have f := h.negative.now (P := b.neg) (fun p u => b.rn.clash p u.2) e r.2
      exact d.rn.clash f (d.kn.stable e r.1.1.2.2)
    have bp : Closes 1 ((Q ⋏ a.pos) ⋏ b.pos) := by
      intro w v e r
      have f := h.outer.now (P := a.pos ⋏ b.pos) h.inner.clash e ⟨r.1.2, r.2⟩
      exact d.rp.clash f (d.kp.stable e r.1.1.2.1)
    have ap : Closes (max 1 1 + 1 + n) (Q ⋏ a.pos) := hb.branch (Q := Q ⋏ a.pos) (fun t => t.1.1) bp bn
    apply Closes.weaken (n := max (max 1 1 + 1 + n) 1 + 1 + n)
    · exact ha.branch (Q := Q) (fun t => t.1) ap an
    · omega


/-- The signs for a guard are its assertion and its rejection. -/
def guardPair {E KE KKE : Test F} (r : Reject E KE) (rr : Reject KE KKE) :
    Pair F := ⟨E, KE, KE, KKE, r, rr⟩

theorem guardDual {E KE KKE : Test F} (r : Reject E KE) (rr : Reject KE KKE) :
    Dual P (guardPair r rr) n :=
  ⟨fun _ t => r.clash t.2.1 t.2.2, fun _ t => rr.clash t.2.1 t.2.2⟩

variable {E KE KKE : Test F} {r : Reject E KE} {rr : Reject KE KKE}

/-- When input cells are qualified, the guarded readings are incompatible
with the respective opposite unguarded readings. -/
theorem Conjunction.cross (h : Conjunction (guardPair r rr) a b aux)
    (d : Dual (P ⋏ E) a n) :
    Closes (n+1) ((P ⋏ E) ⋏ b.pos ⋏ a.neg) ∧
    Closes (n+1) ((P ⋏ E) ⋏ b.neg ⋏ a.pos) := by
  constructor
  · intro w v e t
    have k := h.inner.abstracted (P := (P ⋏ E) ⋏ a.neg) (n := n)
      (fun f u => d.direct f ⟨u.1.1, u.2.2, u.1.2⟩) e ⟨t.1, t.2.2⟩
    exact h.outer.clash k (b.pos.stable e t.2.1)
  · intro w v e t
    have k := a.rn.abstracted (P := (P ⋏ E) ⋏ a.pos) (n := n)
      (fun f u => d.direct f ⟨u.1.1, u.1.2, u.2⟩) e ⟨t.1, t.2.2⟩
    have l := rr.after (P := E) (n := 0) (fun _ u => r.clash u.1 u.2)
      e (by omega) t.1.2
    exact h.negative.clash ⟨l, k⟩ (b.neg.stable e t.2.1)

/-- The old context can merely guarantee low eligibility. The stronger
assumption E is used only in the first branch. -/
theorem Conjunction.guarded (h : Conjunction (guardPair r rr) a b aux)
    (d : Dual (P ⋏ E) a n) : Dual P b (2*n+6) := by
  have good := h.dual (guardDual r rr) d
  have bad : Dual (P ⋏ KE) b 1 := by
    constructor
    · intro w v e t
      have k := h.inner.now (P := KE) (fun p u => r.clash u.1 p) e t.1.2
      exact h.outer.clash k (b.pos.stable e t.2.1)
    · intro w v e t
      have k := h.negative.now (P := KE) (fun p u => rr.clash p u.1) e t.1.2
      exact b.rn.clash k (b.kn.stable e t.2.2)
  have split {T : Test F} (u : Closes (2*n+3) ((P ⋏ E) ⋏ T))
      (v : Closes 1 ((P ⋏ KE) ⋏ T)) : Closes (2*n+6) (P ⋏ T) := by
    have f : Closes (2*n+3) ((P ⋏ T) ⋏ E) :=
      fun e p => u e ⟨⟨p.1.1, p.2⟩, p.1.2⟩
    have g : Closes 1 ((P ⋏ T) ⋏ KE) :=
      fun e p => v e ⟨⟨p.1.1, p.2⟩, p.1.2⟩
    intro w z e p
    exact rr.clash (r.after f e (by omega) p) (rr.after g e (by omega) p)
  exact ⟨split (T := b.pos ⋏ b.neg) good.direct bad.direct,
         split (T := b.kp ⋏ b.kn) good.inverse bad.inverse⟩

/-- Projection forgetting a bound input. An old chain can be lifted by
extending any given initial value of the new input. -/
structure Forget {U : Type} (G : Frame U) (F : Frame W) where
  proj : U → W
  step : ∀ {n w v}, G.Step n w v → F.Step n (proj w) (proj v)
  move : ∀ {w v}, G.Move w v → F.Move (proj w) (proj v)
  lift : ∀ {n w v}, F.Step n (proj w) v → ∃ u, G.Step n w u ∧ proj u = v

variable {U : Type} {G : Frame U} (π : Forget G F)

def Forget.pull (A : Test F) : Test G where
  holds w := A (π.proj w)
  stable h := A.stable (π.step h)
  cov h := A.cov (π.move h)

/-- Pointwise witness projection. The input's eligibility must be included
in the argument of the binder. -/
def Projects (A : Test G) (B : Test F) : Prop :=
  ∀ w, B w ↔ ∃ u, π.proj u = w ∧ A u

theorem Forget.close {A : Test G} (h : Projects π A B)
    (cl : Closes n (π.pull P ⋏ A)) : Closes n (P ⋏ B) := by
  intro w v e p
  obtain ⟨u, rfl, q⟩ := (h _).mp p.2
  obtain ⟨z, f, _⟩ := π.lift e
  exact cl f ⟨p.1, q⟩

/-- Existential binder with fresh inputs ranging over the entire fibre. -/
theorem existential {a : Pair G} {D : Test G} {posIn negIn : Test F}
    (hp : Projects π (D ⋏ a.pos) posIn) (hn : Projects π (D ⋏ a.kn) negIn)
    (inner : Reject posIn aux) (outer : Reject aux b.pos)
    (negative : Reject negIn b.neg) (d : Dual (π.pull P ⋏ D) a n) :
    Dual P b (n+3) := by
  constructor
  · have c : Closes (n+1) ((P ⋏ b.neg) ⋏ posIn) := by
      apply π.close hp
      intro w v e p
      have k := a.rn.abstracted (P := (π.pull P ⋏ D) ⋏ a.pos) (n := n)
        (fun f u => d.direct f ⟨u.1.1, u.1.2, u.2⟩) e ⟨⟨p.1.1, p.2.1⟩, p.2.2⟩
      have t := (hn _).mpr ⟨v, rfl, D.stable e p.2.1, k⟩
      exact negative.clash t (b.neg.stable (π.step e) p.1.2)
    intro w v e p
    exact outer.clash (inner.after c e (by omega) ⟨p.1, p.2.2⟩)
      (b.pos.stable e p.2.1)
  · have c : Closes (2+n) ((P ⋏ b.kp) ⋏ negIn) := by
      apply π.close hn
      intro w v e p
      obtain ⟨z, e₁, e₂⟩ := G.split e
      have cl : Closes 1 ((π.pull b.kp ⋏ D) ⋏ a.pos) := by
        intro x y f t
        have k := (hp _).mpr ⟨x, rfl, t.1.2, t.2⟩
        have j := outer.now (P := posIn) inner.clash (π.step f) k
        exact b.rp.clash j (b.kp.stable (π.step f) t.1.1)
      have j := a.rp.abstracted cl e₁ ⟨p.1.2, p.2.1⟩
      exact d.inverse e₂ ⟨⟨P.stable (π.step e₁) p.1.1, D.stable e₁ p.2.1⟩,
                          j, a.kn.stable e₁ p.2.2⟩
    intro w v e p
    exact b.rn.clash (negative.after c e (by omega) ⟨p.1, p.2.1⟩)
      (b.kn.stable e p.2.2)


/-- Pointwise contravariance of the two rejection tests along an ordered
pair of inputs. Only the side condition P has to hold. -/
structure Anti (P : Test F) (a b : Pair F) : Prop where
  pos : ∀ {w}, P w → b.kp w → a.kp w
  neg : ∀ {w}, P w → b.kn w → a.kn w

/-- Transport a rejection against its immediate implication direction. -/
theorem Anti.reverse (h : Anti P a b) (ha : Dual P a n) (hb : Dual P b n)
    {w v} (e : F.Step (2*n+2) w v) (p : P w) :
    (a.kp w → b.kp v) ∧ (a.kn w → b.kn v) := by
  constructor
  · have cl : Closes (n+1+n) ((P ⋏ a.kp) ⋏ b.pos) := by
      intro x y f t
      obtain ⟨z, f₁, f₂⟩ := F.split f
      have k := b.rn.abstracted (P := P ⋏ b.pos) (n := n)
        (fun u r => hb.direct u ⟨r.1.1, r.1.2, r.2⟩) f₁ ⟨t.1.1, t.2⟩
      have q := P.stable f₁ t.1.1
      exact ha.inverse f₂ ⟨q, a.kp.stable f₁ t.1.2, h.neg q k⟩
    exact fun t => b.rp.after cl e (by omega) ⟨p, t⟩
  · have cl : Closes (n+1+n) ((P ⋏ a.kn) ⋏ b.neg) := by
      intro x y f t
      obtain ⟨z, f₁, f₂⟩ := F.split f
      have k := b.rp.abstracted (P := P ⋏ b.neg) (n := n)
        (fun u r => hb.direct u ⟨r.1.1, r.2, r.1.2⟩) f₁ ⟨t.1.1, t.2⟩
      have q := P.stable f₁ t.1.1
      exact ha.inverse f₂ ⟨q, h.pos q k, a.kn.stable f₁ t.1.2⟩
    exact fun t => b.rn.after cl e (by omega) ⟨p, t⟩

/-- Vertices may represent different evaluations in a common context.
No global orientation of the comparison path is required. -/
inductive Walk (P : Test F) (g : Nat) : Nat → Pair F → Pair F → Prop
  | nil (a : Pair F) : Walk P g 0 a a
  | cons {n : Nat} {a b c : Pair F} : Dual P a g → Dual P b g →
      (Anti P a b ∨ Anti P b a) → Walk P g n b c → Walk P g (n+1) a c

variable {g : Nat}


theorem Walk.transfer (h : Walk P g n a b) {w v}
    (e : F.Step (n*(2*g+2)) w v) (p : P w) :
    (b.kp w → a.kp v) ∧ (b.kn w → a.kn v) := by
  induction h generalizing w v with
  | nil a => exact ⟨a.kp.stable e, a.kn.stable e⟩
  | @cons n a b c ha hb cmp _ ih =>
    rw [Nat.succ_mul] at e
    obtain ⟨u, e₁, e₂⟩ := F.split e
    obtain ⟨tp, tn⟩ := ih e₁ p
    have q := P.stable e₁ p
    cases cmp with
    | inl h =>
      exact ⟨fun t => a.kp.stable e₂ (h.pos q (tp t)), fun t => a.kn.stable e₂ (h.neg q (tn t))⟩
    | inr h =>
      obtain ⟨sp, sn⟩ := h.reverse hb ha e₂ q
      exact ⟨fun t => sp (tp t), fun t => sn (tn t)⟩

theorem Walk.clash (h : Walk P g n a b) :
    Closes (n*(2*g+2)) (P ⋏ a.pos ⋏ b.kp) ∧
    Closes (n*(2*g+2)) (P ⋏ a.neg ⋏ b.kn) :=
  ⟨fun e t => a.rp.clash (a.pos.stable e t.2.1) ((h.transfer e t.1).1 t.2.2),
   fun e t => a.rn.clash (a.neg.stable e t.2.1) ((h.transfer e t.1).2 t.2.2)⟩

theorem Walk.eight (h : Walk P g n a b) (le : n ≤ 8) :
    Closes (8*(2*g+2)) (P ⋏ a.pos ⋏ b.kp) ∧
    Closes (8*(2*g+2)) (P ⋏ a.neg ⋏ b.kn) :=
  ⟨Closes.weaken h.clash.1 (Nat.mul_le_mul_right _ le),
   Closes.weaken h.clash.2 (Nat.mul_le_mul_right _ le)⟩


/-- The four tests returned by a bidirectional comparison of readings.
The fields identify the commands only. Their truth at a coordinate has
to be supplied independently. -/
structure Links (a b : Pair F) where
  forwardP : Test F
  forwardN : Test F
  reverseP : Test F
  reverseN : Test F
  fp : Reject (a.pos ⋏ b.kp) forwardP
  fn : Reject (a.neg ⋏ b.kn) forwardN
  rp : Reject (b.pos ⋏ a.kp) reverseP
  rn : Reject (b.neg ⋏ a.kn) reverseN

def Links.all (h : Links a b) : Test F :=
  h.forwardP ⋏ h.forwardN ⋏ h.reverseP ⋏ h.reverseN

/-- The paired readings cannot agree on a sign and its opposite. The
backward tests suffice for the direct conflict, the forward tests for the
conflict of rejections. -/
theorem Links.dual (h : Links a b) (d : Dual P a g) :
    Dual (P ⋏ h.all) b (g+2) := by
  constructor
  · let Q := (P ⋏ h.all) ⋏ b.pos ⋏ b.neg
    have cl : Closes (g+1) (Q ⋏ a.pos) := by
      intro w u e t
      have k := a.rn.abstracted (P := P ⋏ a.pos) (n := g)
        (fun f r => d.direct f ⟨r.1.1, r.1.2, r.2⟩) e ⟨t.1.1.1, t.2⟩
      exact h.rn.clash ⟨b.neg.stable e t.1.2.2, k⟩
        (h.reverseN.stable e t.1.1.2.2.2.2)
    intro w v e t
    have k := a.rp.abstracted (P := Q) (n := g+1) cl e t
    exact h.rp.clash ⟨b.pos.stable e t.2.1, k⟩ (h.reverseP.stable e t.1.2.2.2.1)
  · intro w v e t
    obtain ⟨u, e₁, e₂⟩ := Frame.cut e (show 1 ≤ g+2 by omega)
    have kp := a.rp.now (P := h.forwardP ⋏ b.kp)
      (fun p q => h.fp.clash ⟨q, p.2⟩ p.1) e₁ ⟨t.1.2.1, t.2.1⟩
    have kn := a.rn.now (P := h.forwardN ⋏ b.kn)
      (fun p q => h.fn.clash ⟨q, p.2⟩ p.1) e₁ ⟨t.1.2.2.1, t.2.2⟩
    exact Closes.weaken (A := P ⋏ a.kp ⋏ a.kn) (n := g) (m := g+2-1)
      d.inverse (by omega) e₂ ⟨P.stable e₁ t.1.1, kp, kn⟩

/-- A reverse comparison converts incompatibility of a guard and an
opposite formula sign into incompatibility of the actual reading and
that sign. -/
theorem Links.cross (h : Links a b)
    (hp : Closes n (P ⋏ a.pos ⋏ d.neg))
    (hn : Closes n (P ⋏ a.neg ⋏ d.pos)) :
    Closes (n+1) ((P ⋏ h.all) ⋏ b.pos ⋏ d.neg) ∧
    Closes (n+1) ((P ⋏ h.all) ⋏ b.neg ⋏ d.pos) := by
  constructor
  · intro w v e t
    have k := a.rp.abstracted (P := P ⋏ d.neg) (n := n)
      (fun f q => hp f ⟨q.1.1, q.2, q.1.2⟩) e ⟨t.1.1, t.2.2⟩
    exact h.rp.clash ⟨b.pos.stable e t.2.1, k⟩ (h.reverseP.stable e t.1.2.2.2.1)
  · intro w v e t
    have k := a.rn.abstracted (P := P ⋏ d.pos) (n := n)
      (fun f q => hn f ⟨q.1.1, q.2, q.1.2⟩) e ⟨t.1.1, t.2.2⟩
    exact h.rn.clash ⟨b.neg.stable e t.2.1, k⟩ (h.reverseN.stable e t.1.2.2.2.2)

/-- Abstracting out all fresh input pairs yields two commands at once.
Both projections have the same input fibre and the same side condition. -/
theorem rejectBoth {D : Test G} {a : Pair G} {A B L R : Test F}
    (dir : Projects π (D ⋏ a.pos ⋏ a.neg) A)
    (inv : Projects π (D ⋏ a.kp ⋏ a.kn) B)
    (rl : Reject A L) (rr : Reject B R)
    (h : Dual (π.pull P ⋏ D) a n) {w v} (e : F.Step (n+1) w v) (p : P w) :
    L v ∧ R v := by
  constructor
  · refine rl.abstracted (P := P) (n := n) ?_ e p
    apply π.close dir
    exact fun f t => h.direct f ⟨⟨t.1, t.2.1⟩, t.2.2⟩
  · refine rr.abstracted (P := P) (n := n) ?_ e p
    apply π.close inv
    exact fun f t => h.inverse f ⟨⟨t.1, t.2.1⟩, t.2.2⟩

/-- Qualification needs one stored positive bit and rejection of the
other bit. The two hypotheses describe only local storage and extraction. -/
theorem stored {L D K S KS R T : Test F}
    (ld : Reject L D) (dk : Reject D K) (sk : Reject S KS)
    (extract : ∀ {w}, E w → S w → K w → False)
    (store : ∀ {w v}, F.Step 1 w v → E w → R w → T v)
    {w v} (e : F.Step 2 w v) (he : E w) (hl : L w) (hr : R w) :
    KS v ∧ T v ∧ E v := by
  have cl : Closes 1 ((E ⋏ L) ⋏ S) := by
    intro x y f r
    exact extract (E.stable f r.1.1) (S.stable f r.2)
      (dk.now (P := L) ld.clash f r.1.2)
  obtain ⟨_, e₁, e₂⟩ := F.split (n := 1) (m := 1) e
  exact ⟨sk.abstracted (P := E ⋏ L) (n := 1) cl e ⟨he, hl⟩,
         T.stable e₂ (store e₁ he hr), E.stable e he⟩


def Pair.flip (x : Pair F) : Pair F :=
  ⟨x.neg, x.pos, x.kn, x.kp, x.rn, x.rp⟩

theorem Dual.flip (h : Dual P a n) : Dual P a.flip n :=
  ⟨fun e t => h.direct e ⟨t.1, t.2.2, t.2.1⟩,
   fun e t => h.inverse e ⟨t.1, t.2.2, t.2.1⟩⟩

/-- A finite verification tree for a formula of depth at most k. Atomic
obligations belong to the input model. Positive and negative readings of
compound formulas are checked via the particular bounded commands used. -/
inductive Evaluation :
    {W : Type} → {F : Frame W} → Test F → Pair F → Nat → Prop
  | atom {W : Type} {F : Frame W} {P : Test F} {a : Pair F} : Dual P a 1 → Evaluation P a 0
  | pad {W : Type} {F : Frame W} {P : Test F} {a : Pair F} {k : Nat} :
      Evaluation P a k → Evaluation P a (k+1)
  | negate {W : Type} {F : Frame W} {P : Test F} {a : Pair F} {k : Nat} :
      Evaluation P a k → Evaluation P a.flip (k+1)
  | conj {W : Type} {F : Frame W} {P aux : Test F} {a b c : Pair F} {k : Nat} :
      Conjunction a b c aux → Evaluation P a k → Evaluation P b k → Evaluation P c (k+1)
  | ex {W : Type} {F : Frame W} {U : Type} {G : Frame U} {P posIn negIn aux : Test F} {a : Pair G} {D : Test G} {b : Pair F} {k : Nat}
      (π : Forget G F) :
      Projects π (D ⋏ a.pos) posIn → Projects π (D ⋏ a.kn) negIn →
      Reject posIn aux → Reject aux b.pos → Reject negIn b.neg →
      Evaluation (π.pull P ⋏ D) a k → Evaluation P b (k+1)

def cost (k : Nat) := 4 * 2^k - 3

theorem cost_succ (k : Nat) : cost (k+1) = 2 * cost k + 3 := by
  unfold cost
  have := Nat.two_pow_pos k
  rw [Nat.pow_succ]
  omega

theorem Evaluation.dual (h : Evaluation P a k) : Dual P a (cost k) := by
  induction h with
  | atom d => exact d
  | pad _ ih =>
    rw [cost_succ]
    exact ih.weaken (by omega)
  | negate _ ih =>
    rw [cost_succ]
    exact ih.flip.weaken (by omega)
  | conj c _ _ i j =>
    rw [cost_succ]
    exact c.dual i j
  | ex π hp hn i o neg _ ih =>
    rw [cost_succ]
    exact (existential π hp hn i o neg ih).weaken (by omega)

end LTF.E.Signs
