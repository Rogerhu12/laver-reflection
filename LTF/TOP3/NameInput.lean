import LTF.TOP3.NameElapsed
import LTF.SUPPLY.TranslatePositive

/-! The assignment carried by a point reads the internal parameter
list in reverse order. The numerical size condition depends only on
that list and the current column. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}
variable {a b c e m r X δ : M} {P Q : Prop}
  {C : Chain T h H l X}
open LTF.I.Translate.Internal (high Fresh)

variable {u : World L p d}

def Values (a δ r : M) := ∀ i l, δ = add i (S l) → ∀ x, Gets a i x → Fits r x

def Input (d b a δ e : M) :=
  Drops a δ (num 0) ∧ ∀ i l, δ = add i (S l) → ∀ x, Gets a i x →
    Env.At d b e (high l) (beta x)

noncomputable def supplied (L : Series T h H l) (p : lt (num 0) h) (d a δ : M) :
    Test (frame L p d) where
  holds w := Input d (cap T p) a δ w.arg
  stable := by
    intro n w z step h
    change Point.Step n w z at step
    rw [step.2.1]
    exact h
  cov := by
    intro w z move h
    refine ⟨h.1,?_⟩
    intro i l eq x hx
    exact (naturalTest L p d (high l) x).cov move (h.2 i l eq x hx)

theorem inputValues (o : supplied L p d a δ w) : Values a δ (w.col (num 0)) := by
  intro i l eq x hx
  have g : Load w (high l) (beta x) := o.2 i l eq x hx
  exact g.ok.2.ordBound.2

theorem preserve (o : supplied L p d a δ w) (b : le δ j)
    (hit : (edits T p d).under (high j) w u) : supplied L p d a δ u := by
  refine ⟨o.1,?_⟩
  intro i k eq x hx
  have f : Load w (high k) (beta x) := o.2 i k eq x hx
  apply f.alt hit
  intro bad
  have e : k = j := add_right_cancel bad
  have l : lt k δ := by
    rw [eq]
    exact lt_of_lt_of_le (lt_succ_self _) (le_add_left ..)
  exact not_lt_of_le b (e ▸ l)

theorem prepend (o : supplied L p d a δ w) (hit : (edits T p d).under (high δ) w u)
    (v : Load u (high δ) (beta i)) : supplied L p d (pair i a) (S δ) u := by
  refine ⟨drops_next i o.1,?_⟩
  intro j l depth x hx
  rcases zero_or_succ j with rfl | ⟨j,rfl⟩
  · rw [zero_add] at depth
    obtain rfl := succ_inj depth
    rw [gets_unique hx (gets_first i a)]
    exact v
  · rw [succ_add] at depth
    have eq := succ_inj depth
    obtain ⟨r,_,drop⟩ := hx
    have step := drops_cons_iff.mp drop
    have read : Gets a j x :=
      ⟨r,lt_of_lt_of_le (snd_lt_pair x r) (lt_succ.mp step.2.1),step⟩
    exact (preserve o (le_refl _) hit).2 j l eq x read

theorem fixedEq (a : Load w i x) (row : Row T h j)
    (m : lt (T.action j (w.col (num 0))) s) :
    push s t j x = beta k ↔ x = beta k := by
  have g := faithful p (lt_trans p (startLow w)) row
  exact (moveEq g (action p a.ok row m).1 (ordMove g.base k)).symm

noncomputable def target (L : Series T h H l) (p : lt (num 0) h)
    (d i k : M) (P : Prop) : Test (frame L p d) where
  holds w := ∃ x, Load w i x ∧ (x = beta k ↔ P)
  stable := by
    rintro n w z e ⟨x,a,b⟩
    exact ⟨x,a.stable e,b⟩
  cov := by
    rintro w z e ⟨x,a,b⟩
    change Point.Move w z at e
    obtain ⟨j,row,col,arg⟩ := e
    have k' : lt (T.action j (w.col (num 0))) s := by
      change lt (image T j w.col (num 0)) s
      rw [← col]
      exact z.front.bound (zero_le _)
    exact ⟨_,Load.move a row k' arg,(fixedEq a row k').trans b⟩

theorem targetAlt (o : target L p d i k P w) (hit : (edits T p d).under j w u)
    (ne : i ≠ j) : target L p d i k P u := by
  obtain ⟨x,a,b⟩ := o
  exact ⟨x,a.alt hit ne,b⟩

#print axioms prepend
#print axioms target
end LTF.TOP3.Command.Names
