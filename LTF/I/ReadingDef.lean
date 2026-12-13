import LTF.I.InternalSatisfaction

/-! Derive definability of the induction predicates from the target
interpretation alone. Both signs may be partial. In particular the
claim on a negative formula need not mean absence of a positive mark. -/
namespace LTF.I.Translate.Internal
open A.Model A.Model.Cutoff Source PAInd
open Laver.Arith (Form Term Context Proof)

variable {M : Type} [Ops M] {n : Nat}
variable {f g h l : (Fin n → M) → M} {P : (Fin n → M) → Prop}

structure Coded (R : Reading M) : Prop where
  graph : Definable₄ R.graph
  yes : Definable₂ (fun p a => R.claim p a True)
  no : Definable₂ (fun p a => R.claim p a False)
  closed : Definable R.closed

private theorem defTrue : DP (M:=M) (n:=n) (fun _ => True) := by
  have d := dp_eq (n:=n) (dt_const (num 0 : M)) (dt_const (num 0 : M))
  simpa using d

private theorem defFalse : DP (M:=M) (n:=n) (fun _ => False) := by
  simpa using dp_not (defTrue (M:=M) (n:=n))

private theorem defNode {f g : (Fin n → M) → M} (i : Nat) (a : DT f) (b : DT g) :
    DT (fun e => node i (f e) (g e)) := dt_pair (dt_const _) (dt_pair a b)

local macro "check_table" : tactic =>
  `(tactic| repeat' first
       | apply dt_var
       | apply dt_const
       | apply dt_pair
       | apply defNode
       | apply dt_add
       | apply dt_pow
       | apply defTrue
       | apply defFalse
       | apply dp_tb
       | apply dp_mark
       | apply dp_eq
       | apply dp_lt
       | apply dp_and
       | apply dp_or
       | apply dp_iff
       | apply dp_imp
       | apply dp_all
       | apply dp_ex)


private theorem acc : Definable₄ (Accurate (M := M)) := by
  unfold Definable₄ Accurate Entry Ready S id
  check_table

private theorem dpDrops (a : DT f) (b : DT g) (c : DT h) :
    DP (fun e => Drops (f e) (g e) (h e)) := by
  have d : Definable₄ (fun x y z (_ : M) => Drops x y z) := by
    unfold Definable₄ Drops DropClosed mark bit pair S
    definable
  exact app₄ d a b c c

variable [IsPA M]

private theorem dpHolds (a : DT f) (b : DT g) :
    DP (fun e => Holds (f e) (g e)) := by
  have eq : (fun e => Holds (f e) (g e)) =
      (fun e => sat (ext (f e) (ext (g e) Fin.elim0))
        (A.truthBdG (.var 0) (.var 1) : A.Fm 2).out) := by
    funext e
    rw [sat_truthBdG]
    rfl
  rw [eq]
  apply dp_sat
  intro i
  refine Fin.cases a (fun j => ?_) i
  exact Fin.cases b (fun r => Fin.elim0 r) j

private theorem dpCanonical : Definable₂ (fun x y : M => Cell x y (Holds x y)) := by
  unfold Definable₂ Cell Large Force Value
  repeat' first
    | apply dpHolds
    | apply dp_closed
    | apply app₄ acc
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_iff
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

omit [IsPA M] in
private theorem dpClaim {R : Reading M} (hd : Coded R) (a : DT f) (b : DT g) (d : DP P) :
    DP (fun e => R.claim (f e) (g e) (P e)) := by
  have eq : (fun e => R.claim (f e) (g e) (P e)) =
      (fun e => (P e ∧ R.claim (f e) (g e) True) ∨ (¬ P e ∧ R.claim (f e) (g e) False)) := by
    funext e
    by_cases h : P e <;> simp [h]
  rw [eq]
  exact dp_or (dp_and d (app₂ hd.yes a b)) (dp_and (dp_not d) (app₂ hd.no a b))

theorem Coded.defined {R : Reading M} (hd : Coded R) : Defined (inv R) := by
  constructor
  all_goals
    dsimp only [inv,Val,Fresh,high,le,Evaluates,Mat,Blk,TrueBlock,PrefixPA.Accept]
    repeat' first
      | apply dpClaim hd
      | apply app₄ hd.graph
      | apply app₁ hd.closed
      | apply dpDrops
      | apply app₂ dpCanonical
      | apply dpHolds
      | apply dp_tb
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply dt_add
      | apply dp_eq
      | apply dp_lt
      | apply dp_or
      | apply dp_and
      | apply dp_iff
      | apply dp_imp
      | apply dp_all
      | apply dp_ex

def Realizes (Γ : Context n) (s : Form (n+1)) : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (e : Fin n → N), SatCtx e Γ →
    ∃ R : Reading N, Laws R ∧ Coded R ∧ ∀ p, R.closed p ↔ sat (ext p e) s

theorem Realizes.interprets {Γ : Context n} {s : Form (n+1)} (H : Realizes Γ s) :
    Interprets Γ s := by
  intro N _ _ e ctx
  obtain ⟨R,L,c,h⟩ := H N e ctx
  exact ⟨R,L,c.defined,h⟩

theorem ordinaryPA {Γ : Context n} (r q : Term n) (s : Form (n+1)) (h : Realizes Γ s) :
    Proof Γ (.imp (A.Outer.bin Translate.ordinary r q)
      (.iff (s.inst q) (A.Outer.truth r (.num 0)))) :=
  sequent r q s h.interprets

#check ordinaryPA
#print axioms ordinaryPA

end LTF.I.Translate.Internal
