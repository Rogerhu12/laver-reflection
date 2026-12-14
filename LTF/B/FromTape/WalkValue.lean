import LTF.B.FromTape.VariableWalk
import LTF.B.FromTape.ZeroWalk

/-! Comparison of value formulas, together with the freshness facts
needed when descending to a subterm. A value can be used with a
different result slot on each side. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open LTF.B.FromTape.Syntax (Formed)
open Source (equal impS)
open Translate (high localZero)
open Change (Result)
open Fresh (Shift)
open MatrixEnv (Bi)
variable {M : Type} [Ops M] {d z j y f p l i t x : M}

def Value (d z y f p : M) :=
  Formed f ∧ Formed p ∧
  (∀ x v, ¬ lt x d → x ≠ z → Result x v f f) ∧
  (∀ x v, ¬ lt x d → x ≠ y → Result (high x) v p p) ∧
  ∀ C s u, Run d f p C s u →
    (∀ x v, ¬ lt x d → lt x z → Result x v s s) ∧
    (∀ x v, ¬ lt x d → lt x y → Result (high x) v u u) ∧
    ∀ t r w, Shift z t s r → Shift (high y) t u w → Bi C r w

def Values (n : M) := ∃ d z j y f p, n = H.pack 1 [d,z,j,y,f,p] ∧
  Paired.Room d z j y ∧ Value d z y f p

variable [IsPA M]

theorem values_def : Definable (Values (M := M)) := by
  let T := fun a : M => a = a
  have dt : Definable T := by unfold T; definable
  have de := defn dt
  have dw := Syntax.formed_def (M := M)
  have di := LTF.B.FromTape.derives_def (M := M)
  unfold Definable Values Paired.Room Value Result Bi Under
  simp only [← env (T := T)]
  unfold Env impS high H.pack
  simp only [List.foldr]
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dt_add
    | apply app₄ Fresh.shiftFour
    | apply app₂ di
    | apply app₁ de
    | apply app₁ dw
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_not
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

private theorem pairEq {a b c d : M} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem values : Values (H.pack 1 [d,z,j,y,f,p]) ↔ Paired.Room d z j y ∧ Value d z y f p := by
  constructor
  · rintro ⟨d',z',j',y',f',p',e,h⟩
    simp [H.pack,pairEq] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    exact h
  · exact fun h => ⟨d,z,j,y,f,p,rfl,h⟩

theorem highNe (h : x ≠ y) : high x ≠ high y := by
  rcases lt_trichotomy x y with e|e|e
  · exact Change.diff (add_lt_add_right e (num 3))
  · exact (h e).elim
  · exact (Change.diff (add_lt_add_right e (num 3))).symm

private theorem keep (v : M) (h : x ≠ i) : Source.Change i v x x := .inr ⟨h,rfl⟩

theorem Value.var (room : Paired.Room d z j y) (hl : lt l d) :
    Value d z y (equal z l) (equal (high l) (high y)) := by
  have small {x : M} (hx : ¬ lt x d) : l ≠ x := fun e => hx (e ▸ hl)
  refine ⟨Syntax.eqF _ _,Syntax.eqF _ _,?_,?_,?_⟩
  · intro x v hx ne
    exact Result.eqF (keep v ne.symm) (keep v (small hx))
  · intro x v hx ne
    exact Result.eqF (keep v (highNe (small hx))) (keep v (highNe ne.symm))
  intro C s u h
  refine ⟨?_,?_,fun _ _ _ => variableView room hl h⟩
  · obtain ⟨r,rz,_,rfl,_,_⟩ := variableImages room hl h
    intro x v _ xz
    exact Result.eqF (keep v (Change.diff xz).symm) (keep v (Change.diff (lt_trans xz rz)).symm)
  · obtain ⟨r,_,ry,_,rfl,_⟩ := variableImages room hl h
    intro x v _ xy
    have e : lt (high x) (high y) := add_lt_add_right xy (num 3)
    exact Result.eqF (keep v (Change.diff (lt_trans e ry)).symm) (keep v (Change.diff e).symm)

theorem Value.zero (room : Paired.Room d z j y) :
    Value d z y (Translate.emptyAt z) (localZero (high y)) := by
  have s (x v : M) (ne : x ≠ z) : Result x v (Translate.emptyAt z) (Translate.emptyAt z) :=
    Result.same (fun e => (Result.mem (keep v e) (keep v ne.symm)).neg)
  have u (x v : M) (ne : x ≠ y) : Result (high x) v (localZero (high y)) (localZero (high y)) :=
    zeroTarget (keep v (highNe ne.symm)) (Slots.outside x).1
  have w : Formed (localZero (high y)) :=
    Syntax.ex _ (Syntax.conj (Syntax.eqF _ _) (Syntax.code (B.nm 0 0)))
  refine ⟨Syntax.all _ (Syntax.neg (Syntax.memF _ _)),w,fun x v _ => s x v,
    fun x v _ => u x v,?_⟩
  intro C a b h
  obtain ⟨rfl,rfl⟩ := zeroImages room h
  exact ⟨fun x v _ h => s x v (Change.diff h),fun x v _ h => u x v (Change.diff h),
    fun _ _ _ => zeroView room h⟩

#check values_def
#print axioms values_def
#check Value.var
#print axioms Value.var
#check Value.zero
#print axioms Value.zero
end LTF.B.FromTape.Witness.Walk
