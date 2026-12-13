import LTF.LZ.Signs
import LTF.L1.ZF

/-! Determine the sign of each of the seven literal axioms in the fixed
bottom interpretation. The negative direction uses the actual challenge
of one and the actual empty valuation. No reachability assumption enters
the calculation. -/
namespace LTF.LZ
open Laver.Arith
open LTF.A.Model LTF.B.HeadCheck
open LTF.L1.ZFStep
open LTF.Endpoint (r)
open Boolean (smallerOne smallerLeft smallerRight)

set_option maxRecDepth 4096

def flag : B.Fm → Bool
  | .eq .. | .mem .. => false
  | .neg x => !(flag x)
  | .imp x y => !(flag x) || flag y
  | .all _ x => flag x

variable {M : Type} [Ops M] [IsPA M]

private theorem notFlag (x : Bool) : (!x) = true ↔ ¬ x = true := by
  cases x <;> decide

private theorem impFlag (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> cases y <;> decide

private theorem flagAt {T : M → Prop} {q : M} (ev : Eval T q) (f : B.Fm)
    (h : lt (num f.code) q) : T (num f.code) ↔ flag f = true := by
  induction f with
  | eq i j =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] at h ⊢
    exact iff_of_false (ev.atom 0 (by decide) _ _ h) Bool.false_ne_true
  | mem i j =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] at h ⊢
    exact iff_of_false (ev.atom 1 (by decide) _ _ h) Bool.false_ne_true
  | neg x ih =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] at h ⊢
    have hx := lt_trans (smallerOne 2 (num x.code)) h
    exact (ev.neg _ h).trans ((not_congr (ih hx)).trans (notFlag _).symm)
  | imp x y ix iy =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] at h ⊢
    have hx := lt_trans (smallerLeft 3 (num x.code) (num y.code)) h
    have hy := lt_trans (smallerRight 3 (num x.code) (num y.code)) h
    apply (ev.imp _ _ h).trans
    rw [ix hx,iy hy]
    exact (impFlag _ _).symm
  | all i x ih =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] at h ⊢
    have hx := lt_trans (smallerRight 4 (num i) (num x.code)) h
    exact (ev.all _ _ h).trans (ih hx)

/-- A positive universal must answer zero. A negative one can choose
any label, so the induction hypothesis ranges over every marked valuation. -/
private theorem readFlag {σ : Fin 7 → M} {p s : M}
    (d : Signs.diagram σ (num 0) (S (num 0)) p s) (f : B.Fm)
    (e : M) (m : mark p (num f.code) e) :
    mark s (num f.code) e ↔ flag f = true := by
  induction f generalizing e with
  | eq i j =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] at m ⊢
    exact iff_of_false (((d.2.2 _ _ m).1 (num i) (num j)).1 rfl) Bool.false_ne_true
  | mem i j =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] at m ⊢
    exact iff_of_false (((d.2.2 _ _ m).1 (num i) (num j)).2 rfl) Bool.false_ne_true
  | neg x ih =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] at m ⊢
    obtain ⟨a,b⟩ := ((d.2.2 _ _ m).2.1 (num x.code)).1 rfl
    exact b.trans ((not_congr (ih e a)).trans (notFlag _).symm)
  | imp x y ix iy =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] at m ⊢
    obtain ⟨a,b,c⟩ := ((d.2.2 _ _ m).2.1 (num x.code)).2 (num y.code) rfl
    apply c.trans
    rw [ix e a,iy e b]
    exact (impFlag _ _).symm
  | all i x ih =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] at m ⊢
    obtain ⟨pos,neg⟩ := (d.2.2 _ _ m).2.2 (num i) (num x.code) rfl
    constructor
    · intro h
      obtain ⟨v,_,a,b⟩ := pos h (num 0) (zero_lt_succ _) (Signs.guardZero _ _ _)
      exact (ih v a).mp b
    · intro h
      apply Classical.byContradiction
      intro bad
      obtain ⟨_,_,v,_,a,b⟩ := neg bad
      exact b ((ih v a).mpr h)

theorem literalTruth (σ : Fin 7 → M) (f : B.Fm) (e : σ 0 = num f.code) :
    sat σ Endpoint.Signs.truth ↔ flag f = true := by
  constructor
  · intro h
    obtain ⟨p,s,d⟩ := (Signs.spec σ).mp h (num 0) (Signs.admissible σ) (S (num 0))
    have seen := d.1
    have pos := d.2.1
    rw [e] at seen pos
    exact (readFlag d f _ seen).mp pos
  · intro h
    obtain ⟨T,dT,ev⟩ := boolean (S (σ 0))
    apply Signs.realize σ dT (lt_succ_self _) ev
    have hq := lt_succ_self (σ 0)
    rw [e] at hq ev ⊢
    exact (flagAt ev f hq).mpr h

theorem failsOnEveryTrial (z : B.ZAx) (h : flag z.form = false) :
    Proof [] (.neg (Endpoint.Signs.truth.inst (.num z.form.code))) := by
  apply I.consequence
  intro N _ _ σ _ yes
  have t := (sat_inst ..).mp yes
  have e := (literalTruth (ext (num z.form.code) σ) z.form rfl).mp t
  rw [h] at e
  contradiction

theorem noReflexivity (i : Nat) :
    Proof [] (.neg (Endpoint.Signs.truth.inst (.num (B.Fm.eq i i).code))) := by
  apply I.consequence
  intro N _ _ σ _ yes
  have t := (sat_inst ..).mp yes
  exact Bool.false_ne_true ((literalTruth (ext (num (B.Fm.eq i i).code) σ)
    (.eq i i) rfl).mp t)

/-- The valuation and all six parameters are retained. -/
theorem literalPA (z : B.ZAx) :
    Proof [(Form.eq (.var 0) (.num z.form.code) : Form 7)]
      (.iff Endpoint.Signs.truth (.eq (.num (flag z.form).toNat) (.num 1))) := by
  apply I.consequence
  intro N _ _ σ ctx
  rw [sat_iff,literalTruth σ z.form (ctx _ (.head _)),sat]
  change _ ↔ num (flag z.form).toNat = (num 1 : N)
  cases flag z.form
  · exact iff_of_false (by decide) (Ne.symm oneNe)
  · exact iff_of_true rfl rfl

def CaseCtx (z : B.ZAx) : Context 9 := literal z :: src :: raiseCtx (frame r)

theorem literalSign (z : B.ZAx) (σ : Fin 9 → M) (h : SatCtx σ (CaseCtx z)) :
    sat σ (F.Internal.skip r.truth).lift ↔ flag z.form = true := by
  have hx : sat σ (literal z) := h _ (.head _)
  have hc : σ 1 = num z.form.code := ((sat_and ..).mp hx).2
  change sat σ (F.Internal.skip Endpoint.Signs.truth).lift ↔ _
  rw [Form.lift,sat_sub,F.Internal.skip,sat_sub]
  exact literalTruth _ z.form hc

theorem literalYes (z : B.ZAx) (h : flag z.form = true) : LiteralCase r z := by
  unfold LiteralCase
  apply I.consequence
  intro M _ _ σ ctx
  exact (literalSign z σ ctx).mpr h

theorem literalNo (z : B.ZAx) (h : flag z.form = false) :
    Proof (CaseCtx z) (.neg (F.Internal.skip r.truth).lift) := by
  apply I.consequence
  intro M _ _ σ ctx t
  have e := (literalSign z σ ctx).mp t
  rw [h] at e
  contradiction

theorem emptySet : LiteralCase r .empty := literalYes _ rfl
theorem pairing : LiteralCase r .pair := literalYes _ rfl
theorem unionSet : LiteralCase r .union := literalYes _ rfl
theorem foundation : LiteralCase r .foundation := literalYes _ rfl

theorem notExt : Proof (CaseCtx .ext) (.neg (F.Internal.skip r.truth).lift) :=
  literalNo _ rfl

theorem notPower : Proof (CaseCtx .power) (.neg (F.Internal.skip r.truth).lift) :=
  literalNo _ rfl

theorem notInfinity : Proof (CaseCtx .infinity) (.neg (F.Internal.skip r.truth).lift) :=
  literalNo _ rfl

end LTF.LZ
