import LTF.G.CodedUnit
import LTF.E.Make
import LTF.B.HeadModel

/-! Two independent bounds in the eight slots of the selected line.
The first depends on the grouped plan, the second on the current instruction. -/
namespace LTF.L1.Clock
open Laver.Arith
open LTF.A.Model
open LTF.I.Lines (Reading)
open LTF.G.UnitPA.Coded (start)

theorem commonLength (fullAt : Form 10) (other : Form 13) :
    (G.UnitPA.Coded.q fullAt other).len = E.Coded.restriction.len := rfl

/-- The guard fields distinguish the two query structures by syntax,
even when the caller specializes the two free tests in G2. -/
theorem distinctQuery (fullAt : Form 10) (other : Form 13) :
    G.UnitPA.Coded.q fullAt other ≠ E.Coded.restriction := by
  intro h
  have e := congrArg (fun u : I.Query 8 => u.guardAt) h
  change (Form.eq (.var 1) (.var 1) : Form 13) = Form.and E.Coded.gate E.Coded.compareAt at e
  unfold Form.and at e
  cases e

theorem selectedCount (r : Reading) :
    Proof r.selected (.eq (.var 4) (Laver.Arith.next (.add (.var 7) (.var 6)))) := by
  have h : Proof r.plan.localCtx (I.datum.finalAt r.plan.schedule.diagram).lift :=
    .hyp (.tail _ (.head _))
  have t : Proof r.plan.localCtx F.Internal.Prefix.enough.lift.lift := h.fst
  have u : Proof r.context F.Internal.Prefix.enough.lift.lift.lift := (A.Outer.wk t).more _
  exact (A.Outer.wk (u.more I.Lines.active)).more _

theorem selectedLength (r : Reading) :
    Proof r.selected (.eq E.Coded.length
      (Laver.Arith.next (Laver.Arith.next (.add (.var 7) (.var 6))))) :=
  A.Outer.Order.congrS (selectedCount r)

open LTF.B.HeadCheck (row one)

private theorem rowHeight {M : Type} [Ops M] [IsPA M] (m u p : M) :
    lt (add m (num 3)) (row u (one 0 (one 8 m)) p) := by
  rw [numeral 2, numeral 1, numeral 0, add_succ, add_succ, add_succ, add_zero]
  have h : lt (S m) (one 8 m) :=
    lt_of_le_of_lt (succ_le_of_lt (fst_lt_pair m (num 0))) (snd_lt_pair _ _)
  have k : lt (S (S m)) (pair (one 8 m) (num 0)) :=
    lt_of_le_of_lt (succ_le_of_lt h) (fst_lt_pair _ _)
  have l : lt (S (S (S m))) (one 0 (one 8 m)) :=
    lt_of_le_of_lt (succ_le_of_lt k) (snd_lt_pair _ _)
  exact lt_trans l (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _)
    (lt_trans (snd_lt_pair _ _) (fst_lt_pair _ _))))

theorem heightBound (r : Reading) :
    Proof r.selected (.lt Reading.height (.var 1)) := by
  apply I.consequence
  intro M _ _ ρ ctx
  have tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0)) := ctx _ (.head _)
  simp only [I.Instruction.schemeAt, I.Instruction.starts, sat_ex, sat] at tag
  obtain ⟨u,p,h⟩ := tag
  change ρ 1 = row u (one 0 (one 8 (ρ 0))) p at h
  change lt (add (ρ 0) (num 3)) (ρ 1)
  rw [h]
  exact rowHeight _ _ _

theorem suffixBound (r : Reading) :
    Proof r.selected (.neg (.lt (.var 5) (.var 1))) := by
  have e : Proof (I.Lines.active :: r.context) (.neg (.lt (.var 4) (.var 0))) := by
    apply I.consequence
    intro M _ _ ρ ctx
    have h : sat ρ I.Lines.active := ctx _ (.head _)
    rw [I.Lines.active,sat_and] at h
    have s := h.1
    rw [I.Lines.suffix,sat_ex] at s
    obtain ⟨x,hx⟩ := s
    have d := (sat_suffix ..).mp hx
    exact not_lt_of_le (lt_succ.mp d.2.1)
  exact (A.Outer.wk e).more _

def fit (t : Term 8) : Form 8 :=
  .neg (.lt E.Coded.length (I.Query.lastIndex t (.num 8)))

def bot (p : Form 11) : Form 9 := (p.inst (.num 0)).inst (.num 0)

def late : Form 9 := .neg (.lt (.var 0) start.lift)
def clock : Form 9 := .and late (bot E.Coded.window)
def budget : Form 8 := .and (fit (.num 165)) (fit start)

/-- A maximum expressed by two inequalities. This equivalence uses no
assumption on the length, the trial fields or the size of the proof. -/
theorem precise (Γ : Context 8) : Proof Γ (.iff (.ex clock) budget) := by
  apply I.consequence
  intro M _ _ ρ _
  rw [sat_iff, sat_ex, budget, sat_and]
  constructor
  · rintro ⟨k,hk⟩
    rw [clock,sat_and,bot,sat_inst,sat_inst,E.Coded.window,sat_and] at hk
    have lower (t : Term 8) (lo : ¬ lt k (val ρ t)) : sat ρ (fit t) := by
      intro short
      apply hk.2.2
      refine lt_of_lt_of_le short ?_
      exact add_le_add_right (add_le_add_right (add_le_add_right (add_le_add_right
        (le_of_not_lt lo) (num 1)) (val ρ (I.Query.distance (.num 8)))) (num 3))
        (add (num 8) (num 2))
    exact ⟨lower (.num 165) hk.2.1,lower start hk.1⟩
  · rintro ⟨h0,hm⟩
    by_cases h : lt (val ρ start) (num 165)
    · refine ⟨num 165,?_⟩
      rw [clock,sat_and,bot,sat_inst,sat_inst,E.Coded.window,sat_and]
      exact ⟨lt_asymm h,lt_irrefl (num 165 : M),h0⟩
    · refine ⟨val ρ start,?_⟩
      rw [clock,sat_and,bot,sat_inst,sat_inst,E.Coded.window,sat_and]
      exact ⟨lt_irrefl (val ρ start),h,hm⟩

/-- Both lower bounds in the original block and assignment slots. -/
def trialLength : Term 8 :=
  Laver.Arith.next (Laver.Arith.next (.add (.var 7) (.var 6)))

def minimum : Form 8 :=
  .and (.neg (.lt trialLength (.num 323)))
    (.neg (.lt trialLength (.add (.var 0) (.num 322))))

private theorem lastStart {M : Type} [Ops M] [IsPA M] (ρ : Fin 8 → M) :
    val ρ (I.Query.lastIndex start (.num 8)) = add (ρ 0) (num 322) := by
  let d : Term 0 := I.Query.distance (.num 8)
  let t : Term 0 := .add (.add (.add (.add (.add (.num 2) (.num 162)) (.num 1)) d)
    (.num 3)) (.add (.num 8) (.num 2))
  have e : val (M := M) Fin.elim0 t = num 322 :=
    sound (A.Outer.norm t) (M := M) Fin.elim0
  change add (add (add (add (add (add (ρ 0) (num 2)) (num 162)) (num 1))
    (val Fin.elim0 d)) (num 3)) (add (num 8) (num 2)) = _
  rw [add_assoc (ρ 0), add_assoc (ρ 0), add_assoc (ρ 0), add_assoc (ρ 0), add_assoc (ρ 0)]
  exact congrArg (add (ρ 0)) e

theorem criterion (r : Reading) : Proof r.selected (.iff (.ex clock) minimum) := by
  apply I.consequence
  intro M _ _ ρ ctx
  have e : val ρ E.Coded.length = val ρ trialLength := soundCtx (selectedLength r) ρ ctx
  have b : val ρ (I.Query.lastIndex (.num 165) (.num 8)) = num 323 :=
    sound (A.Outer.norm (I.Query.lastIndex (.num 165) (.num 8))) (M := M) Fin.elim0
  have eq := (sat_iff ..).mp (soundCtx (precise r.selected) ρ ctx)
  rw [sat_iff,eq,budget,minimum,sat_and,sat_and]
  change (¬ lt (val ρ E.Coded.length) (val ρ (I.Query.lastIndex (.num 165) (.num 8)))) ∧
      (¬ lt (val ρ E.Coded.length) (val ρ (I.Query.lastIndex start (.num 8)))) ↔
    (¬ lt (val ρ trialLength) (num 323)) ∧ (¬ lt (val ρ trialLength) (add (ρ 0) (num 322)))
  rw [e,b,lastStart]

/-- The second conjunct of E's scope, evaluated at the very same time. -/
def cells : Form 11 :=
  let d := E.Coded.fields 11
  E.Coded.lookup (.var 6) (.and (E.Coded.legal d (.var 10) (.var 9) (.var 8))
    (E.Coded.rangeF d (.var 9) (.var 8)))

def visit : Form 8 := .ex (.and late (bot E.Coded.restriction.scope))

theorem permitted {Γ : Context 8} (base : Proof Γ (fit (.num 165)))
    (tail : Proof Γ (fit start)) (inputs : Proof (clock :: raiseCtx Γ) (bot cells)) :
    Proof Γ visit := by
  have time := (precise Γ).snd.mp (.pair base tail)
  have k := Proof.here clock (raiseCtx Γ)
  have ok : Proof (clock :: raiseCtx Γ) (.and late (bot E.Coded.restriction.scope)) :=
    .pair k.fst (.pair k.snd inputs)
  exact .exE time (D.Internal.repack ok)

theorem necessary {Γ : Context 8} (h : Proof Γ visit) : Proof Γ budget := by
  have k := Proof.here (.and late (bot E.Coded.restriction.scope)) (raiseCtx Γ)
  have ok : Proof (.and late (bot E.Coded.restriction.scope) :: raiseCtx Γ) clock :=
    .pair k.fst k.snd.fst
  exact (precise Γ).fst.mp (.exE h (D.Internal.repack ok))

end LTF.L1.Clock
