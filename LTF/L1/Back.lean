import LTF.L1.Clock
import LTF.L1.ZF
import LTF.F.Stages

/-! For a failed reading below the designated height, carry a local
counterexample up one step. The code of the checked conclusion and the
scheme tag do not move. The exterior case of Back is separate. -/
namespace LTF.L1.Back
open Laver.Arith
open LTF.I.Lines (Reading)
open LTF.F.Internal (skip)

variable (r : Reading)

def inside : Form 9 := .lt (.var 0) Reading.height.lift
def nextLevel : Form 9 := r.level.sub (succSub 8)
def inner := inside :: raiseCtx r.selected

/-- Slots c,j,m,t,z,trial,i,d,a,b. Skip j and m, keeping the original t. -/
def checked : Form 10 := skip (skip (B.prfAt (.var 1) (.var 0) : Form 8))
def current := checked :: raiseCtx (inner r)
def equation : Form 10 :=
  (B.Raw.instanceCode B.embedding).graph (.var 2) (.var 0)
def aligned := equation :: current r

theorem hasConclusion : Proof (inner r) (.ex checked) := by
  have active := Proof.here I.Lines.active r.context
  have atM : Proof r.selected (Form.ex
      (skip (B.prfAt (.var 1) (.var 0) : Form 8))) := (A.Outer.wk active.snd).more _
  exact (A.Outer.wk atM).more _

def direct : Form 10 := skip (skip ZFStep.directLane)
def horn : Form 10 := skip (skip ZFStep.fixedLane)
def spliced : Form 10 := skip (skip ZFStep.spliceLane)

open LTF.A.Model
open LTF.B.HeadCheck (one row satUnion)

theorem exclude : Proof (current r) (.neg spliced) := by
  apply I.consequence
  intro M _ _ ρ ctx
  have tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0) : Form 8).lift.lift :=
    ctx _ (.tail _ (.tail _ (.head _)))
  rw [Form.lift,sat_sub,Form.lift,sat_sub] at tag
  simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨q,l,e⟩ := tag
  change ρ 3 = row q (one 0 (one 8 (ρ 2))) l at e
  intro h
  rw [spliced,skip,sat_sub,skip,sat_sub] at h
  exact ZFStep.noSplice _ q (one 8 (ρ 2)) l e h

/- A matching clause head alone need not have the right numeral.
The direct and extra clauses both require a genuine Horn ticket. The
new slots are y,x,k in front of c,j,m,t. -/
open LTF.B.Internal
open LTF.B.Internal.Replay (fixedRules)
open LTF.B.Raw.ZACode (nextPair pairAt)

def ticketAt : Form 13 :=
  Horn.prov fixedRules (ticket (.var 2) (.var 1) (.var 0))

def numerals : Form 13 :=
  (B.Raw.A.iter nextPair (.lit (pairAt 0)) .id).graph (.var 2) (pairT (.var 1) (.var 0))

def ordinary : Form 13 :=
  .and (.eq (.var 5) (.var 2)) (.eq (.var 3) (packT 0 (.var 1) (.num B.embedding.body.code)))

def extra : Form 13 :=
  let v : Laver.Arith.Sub 9 13 := Circuit.vec9 (.var 2) (.var 1) (.var 0)
    (.num 0) (.num 0) (.num 0) (.num 0) (.num 0) (.num 0)
  .and (.eq (.var 5) (.add (.add (.var 2) (.num 1)) (.num 2)))
    (.eq (.var 3) ((expr Circuit.regs (B.X.two B.embedding)).sub v))

def ticketCases : Form 10 :=
  .ex (.ex (.ex (.and ticketAt (.imp (.neg ordinary) extra))))

structure HornCases : Prop where
  invert : Proof (horn :: current r) ticketCases
  iterate : Proof [ticketAt] numerals
  single : Proof [ordinary,numerals] equation.lift.lift.lift
  offset : Proof [extra,numerals] equation.lift.lift.lift

theorem fromTicket (h : HornCases r) : Proof (horn :: current r) equation := by
  apply I.consequence
  intro M _ _ ρ ctx
  have choice := soundCtx h.invert ρ ctx
  rw [ticketCases,sat_ex] at choice
  obtain ⟨k,hk⟩ := choice
  obtain ⟨x,hx⟩ := (sat_ex ..).mp hk
  obtain ⟨y,hy⟩ := (sat_ex ..).mp hx
  let η := ext y (ext x (ext k ρ))
  have emptyCtx : SatCtx η [] := by simp [SatCtx]
  have parts : sat η ticketAt ∧ sat η (.imp (.neg ordinary) extra) := (sat_and ..).mp hy
  have nums := soundCtx h.iterate η (emptyCtx.cons parts.1)
  have out : sat (ext y (ext x (ext k ρ))) equation.lift.lift.lift := by
    by_cases d : sat η ordinary
    · exact soundCtx h.single η ((emptyCtx.cons nums).cons d)
    · exact soundCtx h.offset η ((emptyCtx.cons nums).cons (parts.2 d))
  rw [sat_lift,sat_lift,sat_lift] at out
  exact out

theorem align (scan : Proof (direct :: current r) equation)
    (fixed : Proof (horn :: current r) equation) : Proof (current r) equation := by
  apply I.consequence
  intro M _ _ ρ ctx
  have h : sat ρ checked := ctx _ (.head _)
  rw [checked,skip,sat_sub,skip,sat_sub,B.prfAt,satUnion,satUnion] at h
  rcases h with s|f|p
  · have v : sat ρ direct := by
      rw [direct,skip,sat_sub,skip,sat_sub]
      exact s
    exact soundCtx scan ρ (ctx.cons v)
  · have v : sat ρ horn := by
      rw [horn,skip,sat_sub,skip,sat_sub]
      exact f
    exact soundCtx fixed ρ (ctx.cons v)
  · have v : sat ρ spliced := by
      rw [spliced,skip,sat_sub,skip,sat_sub]
      exact p
    exact (soundCtx (exclude r) ρ ctx v).elim

/-- Slots w,c,j,m,t,z,trial,i,d,a,b. Change only j. -/
def advance (bad : Form 11) : Form 11 := bad.sub (succSub 8).up.up

def Steps : Prop :=
  ∃ bad : Form 11,
    Proof (aligned r) (.imp (.neg r.level.lift) (.ex bad)) ∧
    Proof (bad :: raiseCtx (aligned r)) (Form.ex (advance bad)).lift ∧
    Proof (aligned r) (.imp (.ex (advance bad)) (.neg (nextLevel r).lift))

theorem below (code : Proof (current r) equation) (h : Steps r) :
    Proof (inner r) (.imp (nextLevel r) r.level) := by
  obtain ⟨bad,extract,shift,deny⟩ := h
  have pass : Proof (aligned r) (.imp (.ex bad) (.ex (advance bad))) := by
    apply Proof.intro
    apply Proof.exE (.here _ _)
    apply shift.weak
    intro f hf
    rcases List.mem_cons.mp hf with eq|mem
    · exact List.mem_cons.mpr (.inl eq)
    · exact .tail _ (.tail _ mem)
  have contra := (extract.chain pass).chain deny
  have result : Proof (aligned r) (.imp (nextLevel r).lift r.level.lift) := by
    apply Proof.intro
    apply Proof.reductio (q := (nextLevel r).lift)
    · exact (Proof.here _ _).more _
    · exact ((contra.more _).more _).mp (.here _ _)
  exact .exE (hasConclusion r) ((Proof.intro result).mp code)

/-- An unbounded sequent is required even when the construction has
a finite height. No off-range convention is built into Reading. -/
theorem down (code : Proof (current r) equation) (steps : Steps r)
    (outer : Proof (.neg inside :: raiseCtx r.selected) (.imp (nextLevel r) r.level)) :
    r.Back :=
  .gen (F.Internal.Stages.casesPA (Proof.intro (below r code steps)) (Proof.intro outer))

end LTF.L1.Back
