import LTF.TOP3.LookPath
import LTF.TOP3.RelativeLook

/-! A numeral admits precisely the chains up to its internal length.
The proof only needs the zero and successor clauses. -/
namespace LTF.TOP3.Command.Relative.Look
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Original)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop} {rank : M → M}

open Names (beta Ok Fits fits_iff ordFits)

theorem betaBelow (o : Ok s u (beta n)) (l : lt i n) : Ok s u (beta i) :=
  ⟨o.1,ordFits _ o.2.ordBound.1 (fits_iff.mpr (lt_trans l (fits_iff.mp o.2.ordBound.2)))⟩

theorem betaEdge (base : Original P raw rank) (o : Ok s u (beta n)) :
    raw u x (beta n) ↔ ∃ i, lt i n ∧ x = beta i := by
  rw [base.entry o]
  constructor
  · rintro ⟨_,m⟩
    obtain ⟨j,i,rfl,e⟩ := H6.Names.mem_ord.mp m
    obtain ⟨rfl,k⟩ := Or.resolve_left e (not_lt_zero _)
    exact ⟨i,k,rfl⟩
  rintro ⟨i,k,rfl⟩
  exact ⟨betaBelow o k,H6.Names.comparable.mpr (.inr ⟨rfl,k⟩)⟩

theorem evaluate (base : Original P raw rank)
    (test : M → M → M → Prop)
    (graph : Definable₄ (fun u x n (_ : M) => test u x n))
    (zero : ∀ {u x}, P.ok u x → test u x (num 0))
    (step : ∀ {u x n}, P.ok u x → (test u x (S n) ↔ ∃ y, raw u y x ∧ test u y n))
    (o : Ok s u (beta n)) (i : M) : test u (beta n) i ↔ le i n := by
  let Q := fun i => ∀ n, Ok s u (beta n) → (test u (beta n) i ↔ le i n)
  have dp : Definable Q := by
    unfold Definable Q Ok le
    apply dp_all
    apply dp_imp
    · refine dp_and (dp_lt (dt_const u) (dt_const s)) ?_
      exact app₂ (Names.depthDef u) (dt_const u)
        (dt_pair (dt_const (mul (num 2) (num 0))) (dt_var 0))
    apply dp_iff
    · exact app₄ (R := fun u x n (_ : M) => test u x n) graph (dt_const u)
        (dt_pair (dt_const (mul (num 2) (num 0))) (dt_var 0)) (dt_var 1) (dt_const u)
    exact dp_or (dp_lt (dt_var 1) (dt_var 0)) (dp_eq (dt_var 1) (dt_var 0))
  suffices Q i from this n o
  apply induction_on i dp
  · exact fun n p => ⟨fun _ => zero_le _,fun _ => zero (base.first.mpr p).1⟩
  intro i ih n a
  rw [step (base.first.mpr a).1]
  constructor
  · rintro ⟨y,e,k⟩
    obtain ⟨z,l,rfl⟩ := (betaEdge base a).mp e
    exact succ_le_of_lt (lt_of_le_of_lt ((ih z (betaBelow a l)).mp k) l)
  intro l
  have e := lt_of_lt_of_le (lt_succ_self _) l
  exact ⟨beta i,(betaEdge base a).mpr ⟨i,e,rfl⟩,(ih i (betaBelow a e)).mpr (le_refl _)⟩

theorem betaTest (K : Look P raw) (base : Original P raw rank)
    (o : Ok s u (beta n)) (i : M) : K.test u (beta n) i ↔ le i n :=
  evaluate base K.test K.graph K.zero K.step o i

theorem betaPath (R : Rows P raw) (base : Original P raw rank)
    (o : Ok s u (beta n)) (i : M) : path raw u (beta n) i ↔ le i n :=
  evaluate base (path raw) (pathGraph R) (fun _ => pathZero ..) (fun _ => pathStep) o i

#print axioms betaTest
end LTF.TOP3.Command.Relative.Look
