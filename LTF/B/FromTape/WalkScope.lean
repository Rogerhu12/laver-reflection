import LTF.B.FromTape.WalkBound

/-! Scope of the two generated formulas. An old variable can coincide
with a local binder of the guard, even when it is not the guard's
parameter. The stability proof stops at that binder. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal member negS impS allS andS exS)
open Translate (high guardAt univAt existAt)
open Translate.Graph (natZ univ exist)
open Change (Result)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {d f g p q C s u x y i t N a b c r : M} {mode : Bool}

def Scope (d f p : M) :=
  Formed f ∧ Formed p ∧ ∀ x, ¬ lt x d → Stable x f ∧ Stable (high x) p

def TermScope (d z y f p : M) :=
  Formed f ∧ Formed p ∧ (∀ x v, ¬ lt x d → x ≠ z → Result x v f f) ∧
    (∀ x v, ¬ lt x d → x ≠ y → Result (high x) v p p)

private theorem typed : Definable₄ (fun d f p (_ : M) => Scope d f p) := by
  have wf := Syntax.formed_def (M := M)
  unfold Definable₄ Scope Stable Result high
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dt_add
    | apply app₄ Fresh.shiftFour
    | apply app₁ wf
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all

theorem dp_scope {n : Nat} {d f p : (Fin n → M) → M}
    (hd : DT d) (hf : DT f) (hp : DT p) :
    DP (fun e => Scope (d e) (f e) (p e)) :=
  app₄ typed hd hf hp (dt_const (num 0))

variable [IsPA M]

theorem Stable.neg (p : Stable i a) : Stable i (negS a) := fun t => (p t).neg
theorem Stable.imp (p : Stable i a) (q : Stable i b) : Stable i (impS a b) :=
  fun t => (p t).imp (q t)
theorem Stable.conj (p : Stable i a) (q : Stable i b) : Stable i (andS a b) :=
  fun t => (p t).conj (q t)
theorem Stable.all (p : x ≠ i → Stable i a) : Stable i (allS x a) :=
  fun t => Result.same (fun ne => p ne t)
theorem Stable.ex (p : x ≠ i → Stable i a) : Stable i (exS x a) :=
  (Stable.all (fun ne => (p ne).neg)).neg

private theorem stay (ne : x ≠ i) : Source.Change i t x x := .inr ⟨ne,rfl⟩

theorem Stable.eqF (p : x ≠ i) (q : y ≠ i) : Stable i (equal x y) :=
  fun _ => Result.eqF (stay p) (stay q)
theorem Stable.mem (p : x ≠ i) (q : y ≠ i) : Stable i (member x y) :=
  fun _ => Result.mem (stay p) (stay q)

private theorem immutable (p : x ≠ i) (a b c d : M) :
    Stable i (Change.test x a b c d) := by
  apply Stable.all
  intro ha
  have start : Stable i (exS b (Change.startBody a b c)) :=
    Stable.ex (fun hb => (Stable.mem hb ha).conj
      (Stable.all (fun hc => (Stable.mem hc hb).neg)))
  have step : Stable i (allS b (Change.stepBody a b c d)) := by
    apply Stable.all
    intro hb
    apply (Stable.mem hb ha).imp
    apply Stable.ex
    intro hc
    apply (Stable.mem hc ha).conj
    apply Stable.all
    intro hd t
    exact (Result.mem (stay hd) (stay hc)).equiv
      ((Result.mem (stay hd) (stay hb)).disj (Result.eqF (stay hd) (stay hb)))
  exact (start.conj step).imp (Stable.mem p ha)

theorem Stable.natural (p : x ≠ i) (a : M) : Stable i (natZ x a) :=
  immutable p a (S a) (S (S a)) (S (S (S a)))

theorem Stable.guard (p : d ≠ i) : Stable (high i) (guardAt d) := by
  have e : high d ≠ high i := fun h => p (add_right_cancel h)
  exact fun t => Result.localize (stay e) (Bounded.highPos i)

theorem Scope.bottom (d : M) : Scope d (MatrixEnv.bot d) (MatrixEnv.bot (num 0)) := by
  have w (x : M) : Formed (MatrixEnv.bot x) := Syntax.neg (Syntax.all x (Syntax.eqF _ _))
  have k (i x : M) : Stable i (MatrixEnv.bot x) :=
    (Stable.all (fun ne => Stable.eqF ne ne)).neg
  exact ⟨w _,w _,fun _ _ => ⟨k _ _,k _ _⟩⟩

theorem Scope.imp (h : Scope d f p) (k : Scope d g q) :
    Scope d (impS f g) (impS p q) :=
  ⟨Syntax.imp h.1 k.1,Syntax.imp h.2.1 k.2.1,fun x hx =>
    ⟨(h.2.2 x hx).1.imp (k.2.2 x hx).1,(h.2.2 x hx).2.imp (k.2.2 x hx).2⟩⟩

theorem Scope.conj (h : Scope d f p) (k : Scope d g q) :
    Scope d (andS f g) (andS p q) :=
  ⟨Syntax.conj h.1 k.1,Syntax.conj h.2.1 k.2.1,fun x hx =>
    ⟨(h.2.2 x hx).1.conj (k.2.2 x hx).1,(h.2.2 x hx).2.conj (k.2.2 x hx).2⟩⟩

namespace Bounded

theorem formedNat (x a : M) : Formed (natZ x a) := by
  let b := S a
  let c := S b
  let d := S c
  have start := Syntax.ex b (Syntax.conj (Syntax.memF b a)
    (Syntax.all c (Syntax.neg (Syntax.memF c b))))
  have suc := Syntax.all d (Syntax.equiv (Syntax.memF d c)
    (Syntax.imp (Syntax.neg (Syntax.memF d b)) (Syntax.eqF d b)))
  have step := Syntax.all b (Syntax.imp (Syntax.memF b a)
    (Syntax.ex c (Syntax.conj (Syntax.memF c a) suc)))
  exact Syntax.all a (Syntax.imp (Syntax.conj start step) (Syntax.memF x a))

theorem formedBody (mode : Bool) (x : M) (wn : Formed N) (wb : Formed b) :
    Formed (body mode x N b) := by
  cases mode with
  | true => exact Syntax.all x (Syntax.imp wn wb)
  | false => exact Syntax.ex x (Syntax.conj wn wb)

theorem formedSide (mode : Bool) (x y : M) (wn : Formed N) (wf : Formed f) (wg : Formed g) :
    Formed (side mode x y N f g) :=
  Syntax.ex y (Syntax.conj wf (formedBody mode x (Syntax.conj wn (Syntax.memF x y)) wg))

private theorem freeze (mode : Bool) (wf : y ≠ i → Stable i f)
    (wg : x ≠ i → Stable i N ∧ Stable i g) : Stable i (side mode x y N f g) := by
  apply Stable.ex
  intro hy
  apply (wf hy).conj
  cases mode with
  | true => exact Stable.all (fun hx =>
      ((wg hx).1.conj (Stable.mem hx hy)).imp (wg hx).2)
  | false => exact Stable.ex (fun hx =>
      ((wg hx).1.conj (Stable.mem hx hy)).conj (wg hx).2)

theorem scope (mode : Bool) (h : Scope (S d) g q) (k : TermScope d (S d) (S d) f p) :
    Scope d (src mode d f g) (dst mode d p q) := by
  refine ⟨formedSide mode _ _ (formedNat d (S (S d))) k.1 h.1,
    formedSide mode _ _ (Translate.guardAt_formed d) k.2.1 h.2.1,?_⟩
  intro i hi
  have above (e : d ≠ i) : ¬ lt i (S d) :=
    fun z => (lt_succ.mp z).elim hi (Ne.symm e)
  constructor
  · exact freeze mode (fun ne v => k.2.2.1 i v hi (Ne.symm ne))
      (fun e => ⟨Stable.natural e _,(h.2.2 i (above e)).1⟩)
  · have cancel {a : M} (ne : high a ≠ high i) : a ≠ i :=
      fun e => ne (congrArg high e)
    exact freeze mode (fun ne v => k.2.2.2 i v hi (Ne.symm (cancel ne)))
      (fun e => ⟨Stable.guard (cancel e),(h.2.2 i (above (cancel e))).2⟩)

end Bounded

theorem Scope.univ (h : Scope (S d) g q) (k : TermScope d (S d) (S d) f p) :
    Scope d (univ d f g) (univAt d p q) := Bounded.scope true h k

theorem Scope.exist (h : Scope (S d) g q) (k : TermScope d (S d) (S d) f p) :
    Scope d (exist d f g) (existAt d p q) := Bounded.scope false h k

#check Scope.univ
#print axioms Scope.exist
end LTF.B.FromTape.Witness.Walk
