import LTF.B.Width
import LT.Reflection

/-!
# Arithmetic terms for single proof instructions

The four terms are kept separately. A later instruction can refer to each
component directly without extracting a projection from a packed number.
All constructors below produce actual arithmetic syntax. Evaluation and
substitution are separate operations.
-/
namespace LTF.B.Internal
open Laver.Arith

structure RecT (n : Nat) where
  tape : Term n
  span : Term n
  len : Term n
  out : Term n
  deriving Repr, DecidableEq

variable {m n : Nat}

def pairT (x y : Term n) : Term n :=
  .mul (.pow (.num 2) x) (.add (.mul (.num 2) y) (.num 1))

def listT : List (Term n) → Term n
  | [] => .num 0
  | x :: xs => pairT x (listT xs)

def nodeT (tag : Nat) (xs : List (Term n)) : Term n := pairT (.num tag) (listT xs)

def packT (v : Nat) (a b : Term n) : Term n :=
  nodeT 2 [nodeT 4 [.num v, nodeT 3 [a, nodeT 2 [b]]]]

def RecT.eval (ρ : Env n) (r : RecT n) : Nat :=
  fields (r.tape.eval ρ) (r.span.eval ρ) (r.len.eval ρ) (r.out.eval ρ)

def RecT.sub (σ : Laver.Arith.Sub n m) (r : RecT n) : RecT m :=
  ⟨r.tape.sub σ, r.span.sub σ, r.len.sub σ, r.out.sub σ⟩

def RecT.Codes (ρ : Env n) (r : RecT n) (p : Tape) (a : Fm) : Prop :=
  r.tape.eval ρ = tapeCode p ∧ r.span.eval ρ = width p ∧
  r.len.eval ρ = p.length ∧ r.out.eval ρ = a.code

def RecT.lit (p : Tape) (a : Fm) : RecT n :=
  ⟨.num (tapeCode p), .num (width p), .num p.length, .num a.code⟩

def RecT.packed (r : RecT n) : Term n := nodeT 0 [r.tape, r.span, r.len, r.out]

def pushT (d w k a rule : Term n) : RecT n :=
  let l := nodeT 0 [a,rule]
  ⟨pairT l d, .mul (.pow (.num 2) (.add l (.num 1))) w, .add k (.num 1), a⟩

def singleT (o a : Term n) : RecT n :=
  pushT (.num 0) (.num 1) (.num 0) a (nodeT 0 [o])

def mpT (p q : RecT n) (a b : Term n) : RecT n :=
  pushT (.add q.tape (.mul q.span p.tape)) (.mul q.span p.span)
    (.add q.len p.len) b (nodeT 1 [q.len, .num 0, a])

def genT (x : Nat) (a : Term n) (p : RecT n) : RecT n :=
  pushT p.tape p.span p.len (nodeT 4 [.num x, a]) (nodeT 2 [.num 0, .num x, a])

section Evaluation
variable (ρ : Env n)

@[simp] theorem eval_pairT (x y : Term n) :
    (pairT x y).eval ρ = cons (x.eval ρ) (y.eval ρ) := rfl

@[simp] theorem eval_listT (xs : List (Term n)) :
    (listT xs).eval ρ = encList id (xs.map (Term.eval ρ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [listT, eval_pairT, ih, List.map_cons, encList]; rfl

@[simp] theorem eval_nodeT (tag : Nat) (xs : List (Term n)) :
    (nodeT tag xs).eval ρ = node tag (xs.map (Term.eval ρ)) := by
  rw [nodeT, eval_pairT, eval_listT]
  rfl

@[simp] theorem eval_packT (v : Nat) (a b : Term n) :
    (packT v a b).eval ρ = packCode v (a.eval ρ) (b.eval ρ) := by
  simp only [packT, eval_nodeT, List.map_cons, List.map_nil, Term.eval, packCode]

@[simp] theorem RecT.eval_packed (r : RecT n) : r.packed.eval ρ = r.eval ρ := by
  rw [packed, eval_nodeT]
  rfl

@[simp] theorem RecT.eval_lit (p : Tape) (a : Fm) :
    (lit p a).eval ρ = record p a := rfl

@[simp] theorem eval_pushT (d w k a rule : Term n) :
    (pushT d w k a rule).eval ρ =
      pushRecord (d.eval ρ) (w.eval ρ) (k.eval ρ) (a.eval ρ) (rule.eval ρ) := by
  simp only [pushT, RecT.eval, eval_pairT, eval_nodeT, List.map_cons, List.map_nil,
    Term.eval, pushRecord]

@[simp] theorem eval_singleT (o a : Term n) :
    (singleT o a).eval ρ = singleRecord (o.eval ρ) (a.eval ρ) := by
  simp only [singleT, eval_pushT, eval_nodeT, List.map_cons, List.map_nil, Term.eval,
    singleRecord]

@[simp] theorem eval_mpT (p q : RecT n) (a b : Term n) :
    (mpT p q a b).eval ρ = mpRecord (p.tape.eval ρ) (p.span.eval ρ) (p.len.eval ρ)
      (q.tape.eval ρ) (q.span.eval ρ) (q.len.eval ρ) (a.eval ρ) (b.eval ρ) := by
  simp only [mpT, eval_pushT, eval_nodeT, List.map_cons, List.map_nil, Term.eval,
    mpRecord]

@[simp] theorem eval_genT (x : Nat) (a : Term n) (p : RecT n) :
    (genT x a p).eval ρ = genRecord (p.tape.eval ρ) (p.span.eval ρ) (p.len.eval ρ)
      x (a.eval ρ) := by
  simp only [genT, eval_pushT, eval_nodeT, List.map_cons, List.map_nil, Term.eval,
    genRecord]

theorem RecT.codes_iff (r : RecT n) (p : Tape) (a : Fm) :
    r.Codes ρ p a ↔ r.eval ρ = record p a := by
  simp [Codes, eval, record, fields, node_inj]

theorem RecT.codes_lit (p : Tape) (a : Fm) : (lit p a).Codes ρ p a :=
  (codes_iff ρ _ p a).mpr rfl

end Evaluation

section Correctness
variable {ρ : Env n} {P Q : Tape} {A B : Fm} {o a b : Term n} {p q : RecT n}

theorem RecT.Codes.eval_eq (hp : p.Codes ρ P A) : p.eval ρ = record P A :=
  (RecT.codes_iff ρ p P A).mp hp

theorem RecT.Codes.checked (hp : p.Codes ρ P A) (t : Theory) :
    recordOk t (p.eval ρ) = check t P A := by
  rw [hp.eval_eq, recordOk_record]

theorem codes_singleT {O : Origin} (ho : o.eval ρ = O.code) (ha : a.eval ρ = A.code) :
    (singleT o a).Codes ρ (single O A) A := by
  rw [RecT.codes_iff, eval_singleT, ho, ha, singleRecord_eq]

theorem codes_mpT (hp : p.Codes ρ P (.imp A B)) (hq : q.Codes ρ Q A)
    (ha : a.eval ρ = A.code) (hb : b.eval ρ = B.code) :
    (mpT p q a b).Codes ρ (applyMP P Q A B) B := by
  rw [RecT.codes_iff, eval_mpT, hp.1, hp.2.1, hp.2.2.1, hq.1, hq.2.1, hq.2.2.1,
    ha, hb, mpRecord_eq]

theorem codes_genT (x : Nat) (hp : p.Codes ρ P A) (ha : a.eval ρ = A.code) :
    (genT x a p).Codes ρ (applyGen P x A) (.all x A) := by
  rw [RecT.codes_iff, eval_genT, hp.1, hp.2.1, hp.2.2.1, ha, genRecord_eq]

end Correctness

section Substitution
variable (σ : Laver.Arith.Sub n m)

@[simp] theorem sub_pairT (x y : Term n) :
    (pairT x y).sub σ = pairT (x.sub σ) (y.sub σ) := rfl

@[simp] theorem sub_listT (xs : List (Term n)) :
    (listT xs).sub σ = listT (xs.map (Term.sub σ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [listT, sub_pairT, ih, List.map_cons, listT]

@[simp] theorem sub_nodeT (tag : Nat) (xs : List (Term n)) :
    (nodeT tag xs).sub σ = nodeT tag (xs.map (Term.sub σ)) := by
  rw [nodeT, sub_pairT, sub_listT]
  rfl

@[simp] theorem sub_packT (v : Nat) (a b : Term n) :
    (packT v a b).sub σ = packT v (a.sub σ) (b.sub σ) := rfl

@[simp] theorem RecT.sub_lit (p : Tape) (a : Fm) :
    (lit p a).sub σ = lit p a := rfl

@[simp] theorem RecT.sub_packed (r : RecT n) :
    r.packed.sub σ = (r.sub σ).packed := rfl

@[simp] theorem sub_pushT (d w k a rule : Term n) :
    (pushT d w k a rule).sub σ =
      pushT (d.sub σ) (w.sub σ) (k.sub σ) (a.sub σ) (rule.sub σ) := rfl

@[simp] theorem sub_singleT (o a : Term n) :
    (singleT o a).sub σ = singleT (o.sub σ) (a.sub σ) := rfl

@[simp] theorem sub_mpT (p q : RecT n) (a b : Term n) :
    (mpT p q a b).sub σ = mpT (p.sub σ) (q.sub σ) (a.sub σ) (b.sub σ) := rfl

@[simp] theorem sub_genT (x : Nat) (a : Term n) (p : RecT n) :
    (genT x a p).sub σ = genT x (a.sub σ) (p.sub σ) := rfl

@[simp] theorem RecT.eval_sub (ρ : Env m) (r : RecT n) :
    (r.sub σ).eval ρ = r.eval (σ.pull ρ) := by
  simp only [sub, eval, Term.eval_sub]

@[simp] theorem RecT.codes_sub (ρ : Env m) (r : RecT n) (p : Tape) (a : Fm) :
    (r.sub σ).Codes ρ p a ↔ r.Codes (σ.pull ρ) p a := by
  rw [codes_iff, codes_iff, eval_sub]

end Substitution
end LTF.B.Internal
