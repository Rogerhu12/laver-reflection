import LTF.TOP3.Room
import LTF.H6.FreeReadback

/-! T3-R. Strategies for the fixed formulas in the arithmetic
compiler. A chosen response is paid for by the reserved label or
one of the names actually in the assignment. The other player's
responses range over the full bottom domain. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.H6.Readback (Matches update unary binary)
open LTF.H6.Diagonal (atom)
open LTF.B (Fm)
open LTF.B.ZFHelpers (andF orF exF iffF)
variable {M : Type} [Ops M]

abbrev Base (M : Type) [Ops M] := Obj (num 0 : M)
abbrev Env (M : Type) [Ops M] := Nat → Base M

def Allowed (b : M) (θ : Env M) (x : Base M) :=
  le x.val b ∨ ∃ j, le x.val (S (S (θ j).val))

def Play (b : M) (θ : Env M) : Fm → Bool → Prop
  | .eq i j, true => θ i = θ j
  | .eq i j, false => θ i ≠ θ j
  | .mem i j, true => rel (θ i) (θ j)
  | .mem i j, false => ¬ rel (θ i) (θ j)
  | .neg p, true => Play b θ p false
  | .neg p, false => Play b θ p true
  | .imp p q, true => Play b θ p false ∨ Play b θ q true
  | .imp p q, false => Play b θ p true ∧ Play b θ q false
  | .all i p, true => ∀ x, Play b (Fm.setAt θ i x) p true
  | .all i p, false => ∃ x, Allowed b θ x ∧ Play b (Fm.setAt θ i x) p false


variable [IsPA M] {e b c : M} {p q : Fm} {θ : Env M} {P Q : Prop}

theorem Play.toSigns (a : Matches e θ) (r : Room e (num p.code) b) :
    (Play b θ p true → Pos (num p.code) e) ∧
    (Play b θ p false → Neg (num p.code) e) := by
  induction p generalizing θ e with
  | eq i j =>
    rw [Fm.code,binary]
    have h := Free.equality (D := Tower.names (num 0)) (W := Choice.chart Tower.selector)
      (a i) (a j)
    rw [Play,Play]
    exact ⟨fun f => h.1.mpr (congrArg Subtype.val f),
      fun f => h.2.mpr (fun k => f (Subtype.ext k))⟩
  | mem i j =>
    rw [Fm.code,binary,Play,Play]
    have h := Free.membership (D := Tower.names (num 0)) (W := Choice.chart Tower.selector)
      (a i) (a j)
    exact ⟨h.1.mpr,h.2.mpr⟩
  | neg p ih =>
    rw [Fm.code,unary] at r ⊢
    rw [Play,Play]
    have t := ih a (r.down (Choice.negSmall _))
    exact ⟨fun h => Free.Intro.negate (t.2 h),fun h => Free.Intro.deny (t.1 h)⟩
  | imp p q ih jh =>
    rw [Fm.code,binary] at r ⊢
    rw [Play,Play]
    have l := ih a (r.down (Choice.leftSmall ..))
    have t := jh a (r.down (Choice.rightSmall ..))
    refine ⟨?_,fun h => Free.Intro.denyImp (l.1 h.1) (t.2 h.2)⟩
    rintro (f|g)
    · exact Free.Intro.left (l.2 f)
    · exact Free.Intro.right (t.1 g)
  | all i p ih =>
    rw [Fm.code,binary] at r ⊢
    rw [Play,Play]
    constructor
    · intro h
      apply r.all
      intro x dx v k rr
      exact (ih (update (z := ⟨x,dx⟩) a k) rr).1 (h ⟨x,dx⟩)
    · rintro ⟨x,hx,g⟩
      have sel : Choice.chart Tower.selector (num i) (num p.code) e x.val := by
        rcases hx with h | ⟨j,h⟩
        · exact r.allow x.property h _ _
        apply (Tower.eligible ..).mpr
        refine ⟨?_,fun _ _ => Names.mono x.property (zero_le _)⟩
        have s : lt (θ j).val (add e (num p.code)) :=
          lt_of_lt_of_le (r.read (a j)) (le_add_right _ _)
        exact lt_of_le_of_lt h (lt_trans (succ_lt_succ (succ_lt_succ s)) (Tower.lt_lim _))
      obtain ⟨v,k⟩ := Choice.nextExists e (num i) x.val
      exact Free.negativeAll x.property sel k
        ((ih (update (z := x) a k) (r.child x.property k)).2 g)

def Decides (b : M) (θ : Env M) (p : Fm) (P : Prop) :=
  (P → Play b θ p true) ∧ (¬ P → Play b θ p false)

theorem Decides.change (h : Decides b θ p P) (f : P ↔ Q) : Decides b θ p Q :=
  ⟨fun hq => h.1 (f.mpr hq),fun nq => h.2 (fun hp => nq (f.mp hp))⟩

theorem decidesEq (b : M) (θ : Env M) (i j : Nat) :
    Decides b θ (.eq i j) (θ i = θ j) := by
  simp only [Decides,Play]
  exact ⟨id,id⟩

theorem decidesMem (b : M) (θ : Env M) (i j : Nat) :
    Decides b θ (.mem i j) (rel (θ i) (θ j)) := by
  simp only [Decides,Play]
  exact ⟨id,id⟩

theorem Decides.neg (h : Decides b θ p P) : Decides b θ (.neg p) (¬ P) := by
  simp only [Decides,Play]
  exact ⟨h.2,fun hp => h.1 (Classical.byContradiction hp)⟩

theorem Decides.imp (h : Decides b θ p P) (g : Decides b θ q Q) :
    Decides b θ (.imp p q) (P → Q) := by
  simp only [Decides,Play]
  constructor
  · intro f
    by_cases z : P
    · exact .inr (g.1 (f z))
    · exact .inl (h.2 z)
  · intro f
    exact ⟨h.1 (Classical.byContradiction fun np => f fun hp => (np hp).elim),
      g.2 (fun hq => f fun _ => hq)⟩

theorem Decides.both (h : Decides b θ p P) (g : Decides b θ q Q) :
    Decides b θ (andF p q) (P ∧ Q) :=
  (h.imp g.neg).neg.change (by grind)

theorem Decides.either (h : Decides b θ p P) (g : Decides b θ q Q) :
    Decides b θ (orF p q) (P ∨ Q) :=
  (h.neg.imp g).change (by grind)

theorem Decides.iff (h : Decides b θ p P) (g : Decides b θ q Q) :
    Decides b θ (iffF p q) (P ↔ Q) :=
  ((h.imp g).both (g.imp h)).change (by grind)

#print axioms Play.toSigns
end LTF.TOP3.Signs
