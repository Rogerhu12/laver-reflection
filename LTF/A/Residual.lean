import LTF.A.Decompose

namespace LTF.A.Outer
open Laver.Arith (Term Form Proof PA Context empty sigma matrix)
variable {n m : Nat} {Γ : Context n}

def suffix (z i a : Term n) := tri (dropG (.var 0) (.var 1) (.var 2)).toFm.out z i a
def bdTruth (c z : Term n) := bin (truthBdG (.var 0) (.var 1)).out c z

theorem suffix_sub (z i a : Term n) (s : Args n m) :
    (suffix z i a).sub s = suffix (z.sub s) (i.sub s) (a.sub s) := tri_sub ..

theorem bdTruth_sub (c z : Term n) (s : Args n m) :
    (bdTruth c z).sub s = bdTruth (c.sub s) (z.sub s) := bin_sub ..

theorem suffix_spec (ρ : Env n) (z i a : Term n) :
    (suffix z i a).eval ρ ↔ i.eval ρ ≤ Code.length (z.eval ρ) ∧
      Code.drop (z.eval ρ) (i.eval ρ) = a.eval ρ := by
  rw [suffix,tri,Form.eval_sub,Fm.eval_out,Bd.eval_toFm,dropG_spec]
  rfl

theorem bdTruth_spec (ρ : Env n) (c z : Term n) :
    (bdTruth c z).eval ρ ↔ BEval.TrueAt (c.eval ρ) (z.eval ρ) := by
  rw [bdTruth,bin,Form.eval_sub,Fm.eval_out,truthBdG_trueAt]
  rfl

set_option maxHeartbeats 1500000 in
theorem tail_expansion : tailTest = Form.and
    (suffix (.var 4) (.var 1) (.var 3)) (bdTruth (.var 0) (.var 4)) := by
  rfl

theorem direct_expansion (i j : Nat) (a z : Term n) :
    direct i j a z = Form.and (suffix z (.num i) a) (bdTruth (.num j) z) := by
  rw [direct,tailBody,tail_expansion,Form.inst,Form.inst]
  simp only [Form.and,Form.sub,suffix_sub,bdTruth_sub]
  simp only [Term.sub]
  change Form.neg (Form.imp
    (suffix ((z.lift.lift.sub (Laver.Arith.Sub.plug (.num j))).sub
      (Laver.Arith.Sub.plug (.num i))) (.num i)
      ((a.lift.lift.sub (Laver.Arith.Sub.plug (.num j))).sub (Laver.Arith.Sub.plug (.num i))))
    (Form.neg (bdTruth (.num j) ((z.lift.lift.sub (Laver.Arith.Sub.plug (.num j))).sub
      (Laver.Arith.Sub.plug (.num i)))))) = _
  simp only [lift_plug]


def splitTwo (a z : Term n) : Form n :=
  .ex (.ex (.eq z.lift.lift (consT (.var 0) (consT (.var 1) a.lift.lift))))

def DropTwo : Form 0 :=
  .all (.all (.iff (suffix (.var 0) (.num 2) (.var 1)) (splitTwo (.var 1) (.var 0))))

theorem split_sub (a z : Term n) (s : Args n m) :
    (splitTwo a z).sub s = splitTwo (a.sub s) (z.sub s) := by
  simp only [splitTwo,Form.ex,Form.sub,consT_sub,lift_sub]
  rfl

theorem split_proof (cut : PA DropTwo) (a z : Term n) :
    Proof Γ (.iff (suffix z (.num 2) a) (splitTwo a z)) := by
  have d := proof_sub cut.fresh.fresh (two z a)
  simp only [Form.iff,Form.and,Form.sub,suffix_sub,split_sub] at d
  exact d.closed

theorem split_intro (a x y : Term n) :
    Proof Γ (splitTwo a (consT y (consT x a))) := by
  apply Proof.exI x
  apply Proof.exI y
  simp only [Form.inst,Form.sub,lift_sub,lift_plug,consT_sub,Term.sub]
  change Proof Γ (.eq (consT y (consT x a)) (consT y (consT (x.lift.sub (.plug y)) a)))
  rw [lift_plug]
  exact .refl _

def dual (c : Nat) (a : Term n) : Form n :=
  .ex (.ex (bdTruth (.num c) (consT (.var 0) (consT (.var 1) a.lift.lift))))

def record (c : Nat) (a : Term n) : Form n :=
  .ex (.and (suffix (.var 0) (.num 2) a.lift) (bdTruth (.num c) (.var 0)))

theorem dual_sub (c : Nat) (a : Term n) (s : Args n m) :
    (dual c a).sub s = dual c (a.sub s) := by
  simp only [dual,Form.ex,Form.sub,bdTruth_sub,consT_sub,lift_sub]
  rfl

theorem record_sub (c : Nat) (a : Term n) (s : Args n m) :
    (record c a).sub s = record c (a.sub s) := by
  simp only [record,Form.ex,Form.and,Form.sub,bdTruth_sub,suffix_sub,lift_sub]
  rfl

theorem dual_intro (c : Nat) (a x y : Term n)
    (h : Proof Γ (bdTruth (.num c) (consT y (consT x a)))) :
    Proof Γ (dual c a) := by
  apply Proof.exI x
  apply Proof.exI y
  simp only [Form.inst,bdTruth_sub,consT_sub,Term.sub,lift_sub,lift_plug]
  change Proof Γ (bdTruth (.num c) (consT y (consT (x.lift.sub (.plug y)) a)))
  rw [lift_plug]
  exact h

theorem change_assignment (c : Nat) {z u : Term n} (e : Proof Γ (.eq z u))
    (h : Proof Γ (bdTruth (.num c) z)) : Proof Γ (bdTruth (.num c) u) := by
  have d := Proof.replace (bdTruth (.num c) (.var 0)) e
  simp only [Form.inst,bdTruth_sub] at d
  exact d h

theorem dual_of_split (c : Nat) (a z : Term n)
    (e : Proof Γ (splitTwo a z)) (h : Proof Γ (bdTruth (.num c) z)) :
    Proof Γ (dual c a) := by
  apply Proof.exE e
  apply Proof.exE (Proof.here _ _)
  have d := wk ((wk h).more (Form.ex (.eq z.lift.lift
      (consT (.var 0) (consT (.var 1) a.lift.lift)))))
  have lift : ∀ {k} (x : Term k), (bdTruth (.num c) x).lift = bdTruth (.num c) x.lift := by
    intro k x
    rw [Form.lift,bdTruth_sub,term_shift,term_shift]
    rfl
  rw [lift, lift] at d
  have up : ∀ {k} (x : Term k), (dual c x).lift = dual c x.lift := by
    intro k x
    rw [Form.lift,dual_sub,term_shift]
  rw [up,up]
  exact dual_intro c a.lift.lift (.var 1) (.var 0)
    (change_assignment c (.here _ _) (d.more _))

theorem record_intro (cut : PA DropTwo) (c : Nat) (a x y : Term n)
    (h : Proof Γ (bdTruth (.num c) (consT y (consT x a)))) : Proof Γ (record c a) := by
  apply Proof.exI (consT y (consT x a))
  simp only [Form.inst,Form.and,Form.sub,suffix_sub,bdTruth_sub,lift_plug]
  exact .pair ((split_proof cut _ _).snd.mp (split_intro a x y)) h

theorem unpack_two (cut : PA DropTwo) (c : Nat) (a : Term n) :
    Proof Γ (.iff (readBlock 2 c a) (dual c a)) := by
  rw [readBlock,direct_expansion]
  change Proof Γ (.iff (record c a) (dual c a))
  apply Proof.pair
  · apply Proof.intro
    apply Proof.exE (Proof.here _ _)
    rw [Form.lift,dual_sub,term_shift]
    exact dual_of_split c a.lift (.var 0)
      ((split_proof cut _ _).fst.mp (.fst (.here _ _))) (.snd (.here _ _))
  · apply Proof.intro
    apply Proof.exE (Proof.here _ _)
    apply Proof.exE (Proof.here _ _)
    have up : ∀ {k} (x : Term k), (record c x).lift = record c x.lift := by
      intro k x
      rw [Form.lift,record_sub,term_shift]
    rw [up,up]
    exact record_intro cut c a.lift.lift (.var 1) (.var 0) (.here _ _)

theorem ex_imp {p q : Form (n+1)} (h : Proof [] (.imp p q)) :
    Proof ([] : Context n) (.imp (.ex p) (.ex q)) := by
  apply Proof.intro
  apply Proof.exE (Proof.here _ _)
  apply Proof.exI (.var 0)
  rw [open_up]
  exact h.closed.mp (.here _ _)

theorem iff_trans {p q r : Form n} (h : Proof [] (.iff p q)) (k : Proof [] (.iff q r)) :
    Proof [] (.iff p r) := .pair (h.fst.chain k.fst) (k.snd.chain h.snd)

def MatrixLaw (c : Nat) (M : Form 3) : Form 0 :=
  .all (.all (.all (.iff
    (bdTruth (.num c) (consT (.var 0) (consT (.var 1) (single (.var 2))))) M)))

def MatrixEquation := MatrixLaw (encodeBd matrix).code matrix.toForm

theorem block_law (cut : PA DropTwo) (c : Nat) (M : Form 3) (bd : PA (MatrixLaw c M)) :
    PA (.all (.iff (truth (.num (Code.cons 2 c)) (single (.var 0))) (.ex (.ex M)))) := by
  have h := bd.fresh.fresh.fresh
  have e : Proof [] (.iff (dual c (single (.var 0))) (.ex (.ex M))) :=
    .pair (ex_imp (ex_imp h.fst)) (ex_imp (ex_imp h.snd))
  exact .gen (iff_trans (readBlock_iff 2 c _) (iff_trans (unpack_two cut c _) e))

/-- Uniform truth for the selected sentence is reduced to a generic
two-element suffix law and the interpretation of its bounded matrix. -/
theorem truth_of_matrix (cut : PA DropTwo) (bd : PA MatrixEquation) : PA TruthEquation :=
  block_law cut (encodeBd matrix).code matrix.toForm bd

end LTF.A.Outer
