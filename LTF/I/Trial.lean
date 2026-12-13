import LTF.A.Apply
import LTF.D.Emit
import LTF.F.Three

/-! D's eight-field trial in F's three-variable reflection sequent.
All five variables are left open when the level is recovered. -/
namespace LTF.I.Trial
open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal (consT)
open LTF.D.Internal.Supply (Fields slots trial trial3 trial4 trial5)

variable {n m : Nat} {Γ : Context n}

def atTriple : Form 5 := trial5
def supply : Form 0 := D.Internal.Supply.dataSentence

theorem toTriple (t : F.Internal.Triple) (ht : t.trial = atTriple) (h : PA supply) :
    PA t.supply := by
  unfold F.Internal.Triple.supply
  rw [ht]
  exact D.Internal.Supply.packTriple.mp h

/-- Explicit list entries, with no default value for a missing slot. -/
def read (r i x : Term n) : Form n :=
  A.Outer.tri (A.getG (.var 0) (.var 1) (.var 2)).out.toForm r i x

theorem read_spec (ρ : Env n) (r i x : Term n) :
    (read r i x).eval ρ ↔ i.eval ρ < A.Code.length (r.eval ρ) ∧
      A.Code.get (r.eval ρ) (i.eval ρ) = x.eval ρ := by
  rw [read, A.Outer.tri, Form.eval_sub, BForm.toForm_correct, A.Bd.eval_out, A.getG_spec]
  rfl

/-- The first cons is exposed in D's field equation. -/
def level (r x : Term n) : Form n :=
  .ex (.eq r.lift (consT x.lift (var 0)))

theorem level_read (ρ : Env n) (r x : Term n) :
    (level r x).eval ρ ↔ (read r (num 0) x).eval ρ := by
  rw [level, Form.eval_ex, read_spec]
  simp only [Form.eval, Term.eval_lift, Term.eval, A.Code.get_first, consT]
  change (∃ y, r.eval ρ = A.Code.cons (x.eval ρ) y) ↔
    0 < A.Code.length (r.eval ρ) ∧ A.Code.head (r.eval ρ) = x.eval ρ
  constructor
  · rintro ⟨y, h⟩
    rw [h, A.Code.length_cons, A.Code.head_cons]
    exact ⟨Nat.zero_lt_succ _, rfl⟩
  · rintro ⟨h,e⟩
    have nz : r.eval ρ ≠ 0 := by
      intro he
      rw [he, A.Code.length_zero] at h
      exact Nat.lt_irrefl _ h
    exact ⟨_, by rw [← e]; exact (A.Code.cons_head_tail nz).symm⟩

def header (r : Term n) : Form n :=
  .ex (.and (level r.lift (var 0)) (.lt (num 0) (var 0)))

theorem level_sub (r x : Term n) (σ : Sub n m) :
    (level r x).sub σ = level (r.sub σ) (x.sub σ) := by
  simp only [level, Form.ex, Form.sub, consT, Term.sub, A.Outer.lift_sub]
  rfl

theorem header_sub (r : Term n) (σ : Sub n m) :
    (header r).sub σ = header (r.sub σ) := by
  simp only [header, Form.ex, Form.and, Form.sub, level_sub, A.Outer.lift_sub]
  rfl

theorem of_cons {r s tail : Term n} (eq : Proof Γ (.eq r (consT s tail)))
    (pos : Proof Γ (.lt (num 0) s)) : Proof Γ (header r) := by
  apply Proof.exI s
  simp only [Form.inst, Form.and, Form.sub, level_sub, A.Outer.lift_plug]
  refine Proof.pair ?_ pos
  apply Proof.exI tail
  simp only [Form.inst, Form.sub, consT, Term.sub, A.Outer.lift_plug]
  exact eq

theorem fields_header (f : Fields n) :
    Proof [] (.imp f.checked (header f.z)) := by
  have h := Proof.here f.checked []
  let w := f.w
  let tail := consT w.H (consT w.M (consT f.B (consT w.P (consT f.X w.pairCode))))
  exact .intro (of_cons (s := w.s) (tail := tail) h.fst.fst h.fst.snd.snd.fst.fst)

set_option maxRecDepth 4096 in
theorem trial_header : Proof [] (.imp trial (header (var 0))) := by
  apply D.Internal.Supply.eliminate 2 31 slots.checked (header (var 0))
  rw [header_sub]
  exact fields_header slots

theorem pad_header (p : Form (n+1)) (σ : Sub (n+1) (m+1)) (e : σ 0 = var 0)
    (h : Proof [] (.imp p (header (var 0)))) :
    Proof [] (.imp (p.sub σ) (header (var 0))) := by
  have k := A.Outer.proof_sub h σ
  rw [Form.sub, header_sub, Term.sub, e] at k
  exact k

/-- A PA projection from the actual checker, prior to any witness selection. -/
theorem hasLevel : Proof [] (.imp atTriple (header (var 0))) := by
  have first : Proof [] (.imp trial3 (header (var 0))) :=
    pad_header trial (Sub.shift 0).up.up rfl trial_header
  have second : Proof [] (.imp trial4 (header (var 0))) :=
    pad_header trial3 (Sub.shift 0).up.up.up rfl first
  exact pad_header trial4 (Sub.shift 0).up.up.up.up rfl second

end LTF.I.Trial
