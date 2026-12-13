import LTF.LZ.Literal
import LTF.H.Length
import LTF.A.AssignmentAccess

/-! The three sign failures can occur as actual verified lines, even
with the prior. The extra local hypotheses must therefore do real work.
The terminal-suffix argument follows the LA2 observation, uniformly in
the chosen ZF certificate and the internal position of the last row. -/
namespace LTF.LZ.Terminal
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck (Head row one numCons nonzero checkedHead)
open LTF.Endpoint (r)
open LTF.I.Lines (suffix valid)
open LTF.F.Internal

set_option maxRecDepth 4096

def singleton (z : B.ZAx) := B.single (.zf z) z.form
def tape (z : B.ZAx) := B.tapeCode (singleton z)
def oldest (z : B.ZAx) : Form 6 := suffix.inst (.num (tape z))

theorem passes (z : B.ZAx) {n : Nat} :
    Proof ([] : Context n) (B.prfAt (.num (tape z)) (.num z.form.code)) := by
  apply B.prf_num
  exact B.Prf_iff.mpr ⟨singleton z,z.form,rfl,rfl,B.single_correct (o := .zf z) rfl⟩

variable {M : Type} [Ops M] [IsPA M]

private theorem tapeEq (z : B.ZAx) :
    num (tape z) = row (num z.form.code) (one 0 (one 7 (num z.code))) (num 0 : M) := by
  simp only [tape,singleton,B.single,B.tapeCode,B.encList,B.Line.code,B.Rule.code,
    B.Origin.code,B.node,id_eq,numCons]
  <;> rfl

private theorem least {d i a : M} (h : Drops d i (pair a (num 0))) :
    ∀ y, (∃ j, Drops d j y) → Head y → le (pair a (num 0)) y := by
  have hle := lt_succ.mp h.2.1
  have hi := lt_of_lt_of_le (lt_add_of_pos_right i (pair_pos a (num 0))) (drops_budget h)
  have fin : Drops d (S i) (num 0) :=
    drops_step hi (lt_of_lt_of_le (fst_lt_pair _ _) hle)
      (lt_of_lt_of_le (pair_pos _ _) hle) hle h
  rintro y ⟨j,hj⟩ head
  have hn : y ≠ num 0 := by cases head <;> exact nonzero _ _
  obtain ⟨x,u,eq⟩ := (H.zero_or_pair y).resolve_left hn
  subst y
  have bound := lt_succ.mp (H.index_lt fin hj)
  have dd := drops_def d
  have dec (k : M) : ∀ v, Drops d (add j k) v → le v (pair x u) := by
    apply induction_on (P := fun k => ∀ v, Drops d (add j k) v → le v (pair x u))
      k (by unfold le; definable)
    · rw [add_zero]
      exact fun _ e => .inr (drops_unique e hj)
    · intro l ih v e
      rw [add_succ] at e
      obtain ⟨w,_,_,_,_,hw⟩ := drops_pair.mp e
      exact le_trans (le_of_lt (snd_lt_pair w v)) (ih _ hw)
  rcases bound with ltj | rfl
  · obtain ⟨k,hk⟩ := lt_iff_add.mp ltj
    rw [hk] at h
    exact dec (S k) _ h
  · exact .inr (drops_unique h hj)

private theorem atSuffix (σ : Fin 6 → M) (t : M) :
    sat (ext t σ) suffix ↔ ∃ j, Drops (σ 3) j t := by
  simp only [suffix,sat_ex,sat_suffix]
  <;> rfl

def broken (p : Form 7) : Form 7 :=
  .and (I.Lines.table p).prior
    (.and (I.Lines.table p).zf (.neg (valid p)))

def badLine := broken r.truth

private theorem test (p : Form 7) (z : B.ZAx)
    (no : Proof [] (.neg (p.inst (.num z.form.code)))) :
    Proof [] (.imp (oldest z) ((broken p).inst (.num (tape z)))) := by
  apply I.consequence
  intro N _ _ σ _
  let t : N := num (tape z)
  let c : N := num z.form.code
  let θ := ext c (ext t σ)
  rw [sat,oldest,sat_inst,sat_inst]
  intro tail
  change sat (ext t σ) suffix at tail
  have chk : sat θ (B.prfAt (.var 1) (.var 0)) :=
    (I.Lines.prf θ (.var 1) (.var 0)).mpr
      ((I.Lines.prf θ (.num (tape z)) (.num z.form.code)).mp (sound (passes z) θ))
  change sat (ext t σ) (broken p)
  rw [broken,sat_and,sat_and]
  change sat (ext t σ) (Code.below (valid p)) ∧ sat (ext t σ) (.and (.and suffix (.ex (B.prfAt (.var 1) (.var 0))))
    (I.Instruction.zf (.var 0))) ∧ ¬ sat (ext t σ) (valid p)
  refine ⟨?_,(sat_and ..).mpr ⟨(sat_and ..).mpr ⟨tail,(sat_ex ..).mpr ⟨c,chk⟩⟩,?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := (atSuffix ..).mp tail
    have eq : t = row c (one 0 (one 7 (num z.code))) (num 0) := tapeEq z
    rw [eq] at hi
    apply (I.Lines.below_iff ..).mpr
    intro y hy sy b hb
    have head : Head y := checkedHead (ext b (ext y σ)) (.var 1) (.var 0) hb
    have lower := least hi y ((atSuffix ..).mp sy) head
    rw [eq] at hy
    exact (not_lt_of_le lower hy).elim
  · simp only [I.Instruction.zf,I.Instruction.starts,sat_ex,sat]
    exact ⟨num z.code,c,num 0,tapeEq z⟩
  · intro pos
    have sign := (I.sat_skip σ t c p).mp (pos tail c chk)
    exact sound no σ ((sat_inst ..).mpr sign)

theorem failure (z : B.ZAx) (hz : flag z.form = false) :
    Proof [] (.imp (oldest z) (badLine.inst (.num (tape z)))) :=
  test r.truth z (failsOnEveryTrial z hz)

private theorem forbid (u : I.Lines.Reading) (h : u.ZF) (z : B.ZAx)
    (reject : Proof [] (.imp (oldest z) ((broken u.truth).inst (.num (tape z))))) :
    Proof u.plan.localCtx (.neg (oldest z)) := by
  apply I.consequence
  intro N _ _ σ ctx
  rw [sat]
  intro last
  have bad := (sat_inst ..).mp (sound reject σ last)
  rw [broken,sat_and,sat_and] at bad
  have full : SatCtx (ext (num (tape z)) σ) u.context :=
    ((raise_iff _).mpr ctx).cons bad.1
  exact bad.2.2 (soundCtx h _ full bad.2.1)

theorem excludes (h : r.ZF) (z : B.ZAx) (hz : flag z.form = false) :
    Proof r.plan.localCtx (.neg (oldest z)) :=
  forbid r h z (failure z hz)

/-- The standalone obstruction is itself proved in PA. The six-slot
local context is intentionally absent in this statement. -/
theorem witness (z : B.ZAx) (hz : flag z.form = false) :
    PA (.ex (.ex (.ex (.ex (.ex (.ex (.ex badLine))))))) := by
  apply I.consequence
  intro N _ _ σ _
  let d : N := num (tape z)
  let o : N := num 0
  let θ := ext o (ext o (ext o (ext d (ext o (ext o σ)))))
  have last : sat θ (oldest z) := by
    rw [oldest,sat_inst,atSuffix]
    exact ⟨num 0,drops_start d⟩
  have got : sat (ext d θ) badLine := (sat_inst ..).mp (sound (failure z hz) θ last)
  simp only [sat_ex]
  exact ⟨o,o,d,o,o,o,d,got⟩

#print axioms failure
#print axioms witness
end LTF.LZ.Terminal
