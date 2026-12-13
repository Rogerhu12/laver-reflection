import LTF.Endpoint.Remaining
import LTF.L1.Assembly

/-! Specialization to H5. The free arguments below are derivations at
the fixed objects, never replacement readings, queries or levels. -/
namespace LTF.L1.Fixed
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint (r q a)
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)

set_option maxRecDepth 4096

theorem visitEq : Clock.visit = Endpoint.available := rfl
theorem sameLength : q.len = E.Coded.length := rfl

/-- The two existential times are identical before taking projections. -/
theorem bounds (h : Proof r.selected Endpoint.available) :
    Proof r.selected Clock.minimum := by
  have t : Proof r.selected Clock.budget := Clock.necessary h
  exact (Clock.criterion r).fst.mp ((Clock.precise _).snd.mp t)

private theorem highOf (b : I.Levels) (Γ : Context 8)
    (defn : b.upper = Endpoint.Raw.well b.edge) : Proof Γ (Rows.high b) := by
  apply I.consequence
  intro M _ _ ρ _
  simp only [Rows.high, sat, sat_iff, sat_ex, sat_and, Rows.atUn 1, Rows.atUn 2,
    Rows.atRel 2, Rows.pop 0, Rows.pop 1, Rows.fallingAt]
  intro x
  change sat (ext x ρ) b.upper ↔ G.W (Rows.edge b ρ) x
  rw [defn]
  have same : Endpoint.Raw.two = Rows.rel := rfl
  simp only [Endpoint.Raw.well, same, sat, sat_ex, sat_and, Rows.atRel 2,
    Rows.atRel 3, Rows.atRel 4, Rows.pop 0, Rows.pop 1, Rows.pop 2, Rows.pop 3]
  <;> rfl

theorem upper : Proof (r.qualified q) (Rows.high a) := highOf a _ rfl
theorem wf : a.WellFounded (r.qualified q) := Endpoint.upward

private theorem twoEq : Endpoint.Raw.two = Rows.rel := rfl

section
variable {M : Type} [Ops M]

private def pairPred (s : Form 10) (ρ : Fin 8 → M) (x y z : M) : Prop :=
  ∀ v, sat (ext v (ext z ρ)) s ↔ (¬ v = x → v = y)

private theorem pairAt (s : Form 10) (k : Nat) (σ : Fin (8+k) → M)
    (x y z : Fin (8+k)) :
    sat σ (Endpoint.Raw.double s k x y z) ↔
      pairPred s (Rows.env k σ) (σ x) (σ y) (σ z) := by
  simp only [Endpoint.Raw.double, twoEq, sat, sat_iff, Rows.atRel (k+1), Rows.pop k]
  <;> rfl

private def readPred (s : Form 10) (ρ : Fin 8 → M) (z x y : M) : Prop :=
  ∃ w, sat (ext w (ext z ρ)) s ∧ ∃ b c,
    pairPred s ρ x x b ∧ pairPred s ρ x y c ∧ pairPred s ρ b c w

private theorem readsAt (s : Form 10) (k : Nat) (σ : Fin (8+k) → M)
    (z x y : Fin (8+k)) :
    sat σ (Endpoint.Raw.reads s k z x y) ↔
      readPred s (Rows.env k σ) (σ z) (σ x) (σ y) := by
  simp only [Endpoint.Raw.reads, twoEq, sat_ex, sat_and, Rows.atRel (k+1),
    pairAt s (k+3), Rows.pop k, Rows.pop (k+1), Rows.pop (k+2)]
  <;> rfl

private def bisPred (s : Form 10) (ρ : Fin 8 → M) (z : M) : Prop :=
  ∀ t v, readPred s ρ z t v →
    (∀ x, sat (ext x (ext t ρ)) s →
      ∃ y, sat (ext y (ext v ρ)) s ∧ readPred s ρ z x y) ∧
    (∀ y, sat (ext y (ext v ρ)) s →
      ∃ x, sat (ext x (ext t ρ)) s ∧ readPred s ρ z x y)

/-- The two slots below the row witness are not used by the bisimulation
condition. The ambient parameters begin three slots below the head. -/
private theorem bisAt (s : Form 10) (σ : Fin 11 → M) :
    sat σ (Endpoint.Raw.bis s) ↔ bisPred s (Rows.env 3 σ) (σ 0) := by
  simp only [Endpoint.Raw.bis, twoEq, sat, sat_ex, sat_and,
    readsAt s 5, readsAt s 7, Rows.atRel 6, Rows.atRel 7,
    Rows.pop 3, Rows.pop 4, Rows.pop 5, Rows.pop 6]
  <;> rfl

private theorem simAt (s : Form 10) (ρ : Fin 8 → M) (t v : M) :
    sat (ext t (ext v ρ)) (Endpoint.Raw.sim s) ↔
      ∃ z, bisPred s ρ z ∧ readPred s ρ z t v := by
  simp only [Endpoint.Raw.sim, sat_ex, sat_and, bisAt, readsAt s 3,
    Rows.pop 0, Rows.pop 1, Rows.pop 2]
  <;> rfl

private theorem move (s : Form 10) (ρ : Fin 8 → M) (t v x : M)
    (h : sat (ext t (ext v ρ)) (Endpoint.Raw.sim s))
    (hx : sat (ext x (ext t ρ)) s) :
    ∃ y, sat (ext y (ext v ρ)) s ∧ sat (ext x (ext y ρ)) (Endpoint.Raw.sim s) := by
  obtain ⟨z,step,read⟩ := (simAt s ρ t v).mp h
  obtain ⟨y,hy,nextRead⟩ := (step t v read).1 x hx
  exact ⟨y,hy,(simAt s ρ x y).mpr ⟨z,step,nextRead⟩⟩
end

/-- Use the first half of this very bisimulation. Its witness z
survives the passage from the two parents to their members. -/
private theorem matchRaw (b : I.Levels) (Γ : Context 8)
    (defn : b.sim = Endpoint.Raw.sim b.edge) : Proof Γ (Rows.matchEdge b) := by
  apply I.consequence
  intro M ops pa ρ _
  simp only [Rows.matchEdge, defn, sat, sat_ex, sat_and, Rows.atUn 1, Rows.atUn 2,
    Rows.atRel 2, Rows.atRel 3, Rows.atRel 4,
    Rows.pop 0, Rows.pop 1, Rows.pop 2, Rows.pop 3]
  intro t _ v _ h x hx
  exact move b.edge ρ t v x h hx

theorem matching : Proof (r.qualified q) (Rows.matchEdge a) := matchRaw a _ rfl

/-- A successor above the last level cannot answer the checked
conclusion supplied by the same active line. -/
theorem exterior : Proof (.neg Back.inside :: raiseCtx r.selected)
    (.imp (Back.nextLevel r) r.level) := by
  apply I.consequence
  intro M _ _ ρ ctx step
  have out : sat ρ (.neg Back.inside) := ctx _ (.head _)
  change ¬ lt (ρ 0) (add (ρ 1) (num 3)) at out
  have top : lt (add (ρ 1) (num 3)) (S (ρ 0)) :=
    lt_of_le_of_lt (le_of_not_lt out) (lt_succ_self _)
  have gap : lt (add (ρ 1) (num 2)) (add (ρ 1) (num 3)) := by
    rw [numeral 2, add_succ]
    exact lt_succ_self _
  have low := lt_trans gap top
  have ne {x y : M} (h : lt x y) : y ≠ x := by
    rintro rfl
    exact lt_irrefl _ h
  have active : sat ρ I.Lines.active.lift.lift := ctx _ (.tail _ (.tail _ (.head _)))
  rw [Form.lift, sat_sub, Form.lift, sat_sub, I.Lines.active, sat_and] at active
  obtain ⟨c,hc⟩ := (sat_ex ..).mp active.2
  let σ : Fin 9 → M := fun i => val ρ (succSub 8 i)
  rw [Back.nextLevel, sat_sub] at step
  change sat σ Endpoint.Signs.level at step
  rw [Endpoint.Signs.level, sat_and] at step
  have above : sat σ Endpoint.Signs.above := step.2 (succ_ne_zero (ρ 0))
  have suffix : sat σ I.Lines.suffix.lift.lift := by
    rw [Form.lift, sat_sub, Form.lift, sat_sub]
    exact active.1
  have checked : sat (ext c σ) (B.prfAt (.var 3) (.var 0)) := by
    rw [I.Lines.prf] at hc ⊢
    exact hc
  have hi : sat (ext c σ)
      (Endpoint.Signs.higher (LaverReflection.slot 8) (LaverReflection.slot 9) 10) :=
    above suffix c checked
  simp only [Endpoint.Signs.higher, LaverReflection.eitherF, LaverReflection.arr,
    LaverReflection.no, LaverReflection.both, sat, sat_and] at hi
  exact (lt_asymm low (hi (fun h => ne top h.1) (fun h => ne low h.1)).1).elim

/-- The remaining inputs for this specialization. H5 supplies the
actual row. Its upper test and bisimulation clauses are fixed. -/
structure Obligations : Prop where
  zfCases : ZFStep.Leaves r
  baseTime : Proof r.selected (Clock.fit (.num 165))
  lateTime : Proof r.selected (Clock.fit G.UnitPA.Coded.start)
  inputs : Proof (Clock.clock :: raiseCtx r.selected) (Clock.bot Clock.cells)
  domain : q.Domain r.selected
  forward : q.Forward r.selected
  reverse : q.Reverse r.selected
  trim : a.Trim (r.qualified q)
  lower : Proof (r.qualified q) (Rows.low a)
  cover : Proof (r.qualified q) (Rows.cover a)
  cut : Proof (r.qualified q) (Rows.cut a)
  closed : Proof (r.qualified q) (Rows.closed a)
  mirror : Proof (r.qualified q) (Rows.mirror a)
  compose : Proof (r.qualified q) (Rows.compose a)
  construct : Top.Construction a (a.represented :: r.qualified q)
  decode : Proof r.selected (.imp (.and Clock.visit (D.Internal.Supply.hide 8 6 (Top.body a)))
    (r.level.inst I.Lines.Reading.height))
  directCode : Proof (Back.direct :: Back.current r) Back.equation
  fixedCode : Back.HornCases r
  transfer : Back.Steps r

theorem leaves (o : Obligations) : L1.Leaves r q a := {
  zfCases := o.zfCases
  baseTime := o.baseTime
  lateTime := o.lateTime
  inputs := o.inputs
  domain := o.domain
  forward := o.forward
  reverse := o.reverse
  row := Endpoint.unitRow
  trim := o.trim
  upper := upper
  lower := o.lower
  cover := o.cover
  cut := o.cut
  closed := o.closed
  mirror := o.mirror
  compose := o.compose
  matchEdge := matching
  construct := o.construct
  decode := o.decode
  directCode := o.directCode
  fixedCode := o.fixedCode
  transfer := o.transfer
  outer := exterior
}

theorem available (o : Obligations) : Proof r.selected Endpoint.available :=
  L1.visit (leaves o)

theorem record (o : Obligations) : Proof (r.qualified q) Endpoint.certificate :=
  Endpoint.sameRecord o.domain (available o)

theorem selected (o : Obligations) : Proof r.selected (r.level.inst I.Lines.Reading.height) :=
  L1.selected rfl (leaves o)

/- Fill H5's actual record. Only the inputs outside this part of
the lower direction remain arguments in addition to the local cuts. -/
open LTF.Endpoint (block)
open LTF.I.Direct (Recode independent implementation)

def fill (o : Obligations)
    (c : B.UpperInput)
    (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (beginning : Proof (semanticCtx Endpoint.Signs.truth) (Block.beginBlock block))
    (one : Proof (semanticCtx Endpoint.Signs.truth) (Block.openBinder block))
    (endAt : Proof (semanticCtx Endpoint.Signs.truth) (Block.matrix block))
    (logic : r.Logical)
    (mp : r.Apply)
    (gen : r.Generalize)
    (hc : Recode independent implementation)
    (ic : Recode implementation independent) : Endpoint.Remaining where
  c := c
  d := d
  cover := cover
  beginning := beginning
  one := one
  endAt := endAt
  logic := logic
  mp := mp
  gen := gen
  hc := hc
  ic := ic
  zf := L1.zf (leaves o)
  domain := o.domain
  forward := o.forward
  reverse := o.reverse
  window := available o
  trim := o.trim
  inc := L1.inc (leaves o)
  inv := L1.inv (leaves o)
  top := L1.top (leaves o)
  down := L1.down (leaves o)

end LTF.L1.Fixed
