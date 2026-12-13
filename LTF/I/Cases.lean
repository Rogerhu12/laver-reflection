import LTF.I.Endpoint

/-! Dispatch on the newest instruction. These tests expose the fields
of a row. They are used on a verified tape, so origin data and line
references have already been checked by the proof predicate. -/
namespace LTF.I.Instruction
open Laver.Arith (Term Form Env empty)
open B.Internal (pairT nodeT eval_pairT eval_nodeT sub_pairT sub_nodeT)

variable {n k : Nat}

/-- Bind the conclusion, then the entire earlier tape. -/
def starts (t r : Term n) : Form n :=
  .ex (.ex (.eq t.lift.lift (pairT (nodeT 0 [.var 1, r.lift.lift]) (.var 0))))

/-- A logical origin consists of a tag below seven and the encoded list
of parameters. The outer rule tag is always zero for an axiom. -/
def logical (t : Term n) : Form n :=
  .ex (.ex (.and (.lt (.var 1) (.num 7))
    (starts t.lift.lift (nodeT 0 [pairT (.var 1) (.var 0)]))))

def zf (t : Term n) : Form n :=
  .ex (starts t.lift (nodeT 0 [nodeT 7 [.var 0]]))

def schemeAt (t m : Term n) : Form n :=
  starts t (nodeT 0 [nodeT 8 [m]])

def scheme (t : Term n) : Form n := .ex (schemeAt t.lift (.var 0))

/-- Bind two distances and a premise code for MP, or a distance,
a variable name and a premise code for generalization. -/
def inference (tag : Nat) (t : Term n) : Form n :=
  .ex (.ex (.ex (starts t.lift.lift.lift (nodeT tag [.var 2, .var 1, .var 0]))))

def mp (t : Term n) : Form n := inference 1 t
def gen (t : Term n) : Form n := inference 2 t

section
variable (σ : Laver.Arith.Sub n k)

@[simp] theorem sub_starts (t r : Term n) :
    (starts t r).sub σ = starts (t.sub σ) (r.sub σ) := by
  simp only [starts, Form.ex, Form.sub, sub_pairT, sub_nodeT, List.map_cons,
    List.map_nil, A.Outer.lift_sub]
  rfl

@[simp] theorem sub_logical (t : Term n) :
    (logical t).sub σ = logical (t.sub σ) := by
  simp only [logical, Form.ex, Form.and, Form.sub, sub_starts, A.Outer.lift_sub]
  rfl

@[simp] theorem sub_zf (t : Term n) :
    (zf t).sub σ = zf (t.sub σ) := by
  simp only [zf, Form.ex, Form.sub, sub_starts, A.Outer.lift_sub]
  rfl

@[simp] theorem sub_schemeAt (t m : Term n) :
    (schemeAt t m).sub σ = schemeAt (t.sub σ) (m.sub σ) := by
  rw [schemeAt, sub_starts]
  rfl

@[simp] theorem sub_scheme (t : Term n) :
    (scheme t).sub σ = scheme (t.sub σ) := by
  simp only [scheme, Form.ex, Form.sub, sub_schemeAt, A.Outer.lift_sub]
  rfl

@[simp] theorem sub_inference (tag : Nat) (t : Term n) :
    (inference tag t).sub σ = inference tag (t.sub σ) := by
  simp only [inference, Form.ex, Form.sub, sub_starts, A.Outer.lift_sub]
  rfl

@[simp] theorem sub_mp (t : Term n) : (mp t).sub σ = mp (t.sub σ) :=
  sub_inference σ 1 t

@[simp] theorem sub_gen (t : Term n) : (gen t).sub σ = gen (t.sub σ) :=
  sub_inference σ 2 t

end

/-- A wire description that retains the conclusion and earlier tape. -/
def Last (d r : Nat) := ∃ q p, d = B.cons (B.node 0 [q,r]) p

theorem last_line (l : B.Line) (p : B.Tape) (r : Nat) :
    Last (B.tapeCode (l :: p)) r ↔ l.rule.code = r := by
  constructor
  · rintro ⟨q,u,h⟩
    rw [B.tapeCode_cons, B.Line.code, B.cons_inj, B.node_inj] at h
    exact (List.cons.inj (List.cons.inj h.1.2).2).1
  · rintro rfl
    exact ⟨l.out.code,B.tapeCode p,rfl⟩

section
variable (ρ : Env n)

theorem eval_starts (t r : Term n) :
    (starts t r).eval ρ ↔ Last (t.eval ρ) (r.eval ρ) := by
  simp only [starts, Form.eval_ex, Form.eval, eval_pairT, eval_nodeT, List.map_cons,
    List.map_nil, Term.eval_lift, Term.eval]
  rfl

theorem eval_logical (t : Term n) :
    (logical t).eval ρ ↔ ∃ i a, i < 7 ∧ Last (t.eval ρ) (B.node 0 [B.cons i a]) := by
  simp only [logical, Form.eval_ex, Form.eval_and, Form.eval, eval_starts, eval_nodeT,
    List.map_cons, List.map_nil, eval_pairT, Term.eval_lift, Term.eval]
  rfl

theorem eval_zf (t : Term n) :
    (zf t).eval ρ ↔ ∃ z, Last (t.eval ρ) (B.node 0 [B.node 7 [z]]) := by
  simp only [zf, Form.eval_ex, eval_starts, eval_nodeT, List.map_cons, List.map_nil,
    Term.eval_lift, Term.eval]
  rfl

theorem eval_schemeAt (t m : Term n) :
    (schemeAt t m).eval ρ ↔ Last (t.eval ρ) (B.Rule.ax (.scheme (m.eval ρ))).code := by
  rw [schemeAt, eval_starts]
  rfl

theorem eval_scheme (t : Term n) :
    (scheme t).eval ρ ↔ ∃ m, Last (t.eval ρ) (B.Rule.ax (.scheme m)).code := by
  simp only [scheme, Form.eval_ex, eval_schemeAt, Term.eval_lift, Term.eval]
  rfl

theorem eval_inference (tag : Nat) (t : Term n) :
    (inference tag t).eval ρ ↔ ∃ i j a, Last (t.eval ρ) (B.node tag [i,j,a]) := by
  simp only [inference, Form.eval_ex, eval_starts, eval_nodeT, List.map_cons, List.map_nil,
    Term.eval_lift, Term.eval]
  rfl

end

/-- Reading a scheme instruction recovers its actual numeral. -/
theorem schemeAt_line (l : B.Line) (p : B.Tape) (m : Nat) :
    (schemeAt (.num (B.tapeCode (l :: p))) (.num m)).eval empty ↔
      l.rule = .ax (.scheme m) := by
  rw [eval_schemeAt, Term.eval, Term.eval, last_line]
  constructor
  · intro h
    exact Option.some.inj (by simpa only [B.Rule.decode_code] using congrArg B.Rule.decode h)
  · exact congrArg B.Rule.code

theorem classifyLine (l : B.Line) (p : B.Tape) :
    let t := Term.num (n := 0) (B.tapeCode (l :: p))
    (logical t).eval empty ∨ (zf t).eval empty ∨ (scheme t).eval empty ∨
      (mp t).eval empty ∨ (gen t).eval empty := by
  simp only [eval_logical, eval_zf, eval_scheme, mp, gen, eval_inference, Term.eval, last_line]
  rcases l with ⟨q,r⟩
  cases r with
  | mp i j a => exact .inr (.inr (.inr (.inl ⟨i,j,a.code,rfl⟩)))
  | gen i x a => exact .inr (.inr (.inr (.inr ⟨i,x,a.code,rfl⟩)))
  | ax o =>
    by_cases h : B.hd o.code < 7
    · have hn : o.code ≠ 0 := by
        cases o <;> exact B.cons_ne_zero _ _
      left
      refine ⟨B.hd o.code,B.tl o.code,h,?_⟩
      rw [B.cons_hd_tl hn]
      rfl
    · cases o with
      | zf z => exact .inr (.inl ⟨z.code,rfl⟩)
      | scheme m => exact .inr (.inr (.inl ⟨m,rfl⟩))
      | _ => simp [B.Origin.code, B.node] at h

theorem classify {d q : Nat} (h : B.Prf_TE d q = true) :
    (logical (.num d)).eval empty ∨ (zf (.num d)).eval empty ∨
      (scheme (.num d)).eval empty ∨ (mp (.num d)).eval empty ∨
        (gen (.num d)).eval empty := by
  obtain ⟨p,a,rfl,_,ok⟩ := B.Prf_iff.mp h
  cases p with
  | nil => contradiction
  | cons l p => exact classifyLine l p

end LTF.I.Instruction
