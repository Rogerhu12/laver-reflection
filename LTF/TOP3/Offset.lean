import LTF.G.TwoLevels
import LTF.A.Arithmetic

/-!
# Adjacent cuts at an internal PA index

The height and every induction index belong to the PA model.
The arity and the two offsets of a fixed external test have natural
number type. No induction on the external order of the model is used.
-/
namespace LTF.TOP3.Offset
open LTF.A.Model
open LTF.G.TwoLevels (Frm Aux holds eval put rel_ok)
variable {M : Type} [Ops M] {d n : Nat}

theorem tailDT {f : (Fin d → M) → M} (a : DT f) :
    DT (fun e : Fin (d+1) → M => f (fun i => e i.succ)) := by
  obtain ⟨l,h⟩ := a
  refine ⟨l,fun ρ cover => ?_⟩
  obtain ⟨t,ht⟩ := h ρ cover
  refine ⟨t.lift,fun e => ?_⟩
  change val (ext (e 0) (join ρ (fun i => e i.succ))) t.lift = _
  rw [val_lift]
  exact ht _

theorem allFin {P : Fin n → (Fin d → M) → Prop}
    (a : ∀ i, DP (P i)) : DP (fun e => ∀ i, P i e) := by
  induction n with
  | zero =>
    have eq : (fun e : Fin d → M => ∀ i, P i e) = fun _ => (num 0 : M) = num 0 :=
      funext fun _ => propext ⟨fun _ => rfl,fun _ => fun i => Fin.elim0 i⟩
    rw [eq]
    exact dp_eq (dt_const _) (dt_const _)
  | succ n ih =>
    have eq : (fun e : Fin d → M => ∀ i, P i e) =
        fun e => P 0 e ∧ ∀ i : Fin n, P i.succ e := by
      funext e
      exact propext ⟨fun h => ⟨h _,fun i => h i.succ⟩,fun h i => Fin.cases h.1 h.2 i⟩
    rw [eq]
    exact dp_and (a _) (ih (P := fun i => P i.succ) (fun i => a i.succ))

/-- Universally close a fixed finite block. The arity is arbitrary,
but the model does not need to recognize codes for assignments. -/
theorem allBlock (P : (Fin d → M) → (Fin n → M) → Prop)
    (a : ∀ {l : Nat} (u : (Fin l → M) → Fin d → M)
      (v : (Fin l → M) → Fin n → M), (∀ i, DT (fun e => u e i)) →
      (∀ i, DT (fun e => v e i)) → DP (fun e => P (u e) (v e))) :
    DP (fun e => ∀ v, P e v) := by
  induction n generalizing d with
  | zero =>
    have eq : (fun e => ∀ v, P e v) = fun e => P e Fin.elim0 := by
      funext e
      apply propext
      refine ⟨fun h => h _,fun h v => ?_⟩
      have same : v = Fin.elim0 := funext fun i => Fin.elim0 i
      exact same.symm ▸ h
    rw [eq]
    exact a id (fun _ => Fin.elim0) (fun i => dt_var i) (fun i => Fin.elim0 i)
  | succ n ih =>
    have eq : (fun e => ∀ v, P e v) = fun e => ∀ x, ∀ v, P e (ext x v) := by
      funext e
      apply propext
      refine ⟨fun h _ _ => h _,fun h v => ?_⟩
      have same : ext (v 0) (fun i => v i.succ) = v := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      exact same ▸ h (v 0) (fun i => v i.succ)
    rw [eq]
    apply dp_all
    refine ih (d := d+1) (fun e v => P (fun i => e i.succ) (ext (e 0) v)) ?_
    intro l u v hu hv
    refine a (fun e i => u e i.succ) (fun e => ext (u e 0) (v e))
      (fun i => hu i.succ) ?_
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact hu 0
    · exact hv k

theorem definableEval {edge cut : M → M → Prop}
    (de : Definable₂ edge) (dc : Definable₂ cut) (f : Frm n)
    {i : (Fin d → M) → M} {v : (Fin d → M) → Fin n → M}
    (hi : DT i) (hv : ∀ k, DT (fun e => v e k)) :
    DP (fun e => eval edge (cut (i e)) (v e) f) := by
  induction f generalizing d with
  | eqv k l => exact dp_eq (hv k) (hv l)
  | mem k l => exact app₂ de (hv k) (hv l)
  | neg p ih => exact dp_not (ih hi hv)
  | imp p q ih jh => exact dp_imp (ih hi hv) (jh hi hv)
  | all k p ih =>
    rw [show (fun e => eval edge (cut (i e)) (v e) (.all k p)) =
      fun e => ∀ x, cut (i e) x → eval edge (cut (i e)) (put (v e) k x) p from rfl]
    apply dp_all
    apply dp_imp (app₂ dc (tailDT hi) (dt_var 0))
    apply ih (v := fun e => put (v (fun j => e j.succ)) k (e 0)) (tailDT hi)
    intro z
    by_cases eq : z = k
    · subst z
      simp only [G.TwoLevels.put_same]
      exact dt_var _
    · simp only [put,if_neg eq]
      exact tailDT (hv z)

structure Family (M : Type) [Ops M] where
  edge : M → M → Prop
  cut : M → M → Prop
  test : M → M → Prop
  h : M → M
  j : M → M
  de : Definable₂ edge
  dc : Definable₂ cut
  dt : Definable₂ test
  fixed : ∀ x, cut (num 0) x → h x = x
  down : ∀ x y, cut (num 0) y → edge x y → cut (num 0) x
  raw : ∀ a p, ∃ b, cut (S (num 0)) b ∧
    ∀ x, edge x b ↔ cut (num 0) x ∧ edge x a ∧ test p x

namespace Family
variable (A : Family M)

abbrev Tag (i : M) := {x // A.cut i x}
def rel (i : M) (x y : A.Tag i) := A.edge x.val y.val

def window (i : M) (k : Nat) := if k = 0 then A.cut i else A.cut (S i)

/-- At i the two cuts are i and its PA successor. -/
def Moves (i : M) (p : Aux n) (q : M) (v : Fin n → M) :=
  holds A.edge (A.window i) A.test 0 q v p ↔
    holds A.edge (A.window (S i)) A.test 0 (A.j q) (A.h ∘ v) p

def Includes (p : Frm n) (i : M) :=
  ∀ v, (∀ k, A.cut i (v k)) →
    (eval A.edge (A.cut i) v p ↔ eval A.edge (A.cut (S i)) v p)

theorem definedIncludes (p : Frm n) : Definable (A.Includes p) := by
  unfold Definable Includes
  apply allBlock (fun e v => (∀ k, A.cut (e 0) (v k)) →
    (eval A.edge (A.cut (e 0)) v p ↔ eval A.edge (A.cut (S (e 0))) v p))
  intro l u v hu hv
  apply dp_imp (allFin (P := fun i e => A.cut (u e 0) (v e i))
    (fun i => app₂ A.dc (hu _) (hv i)))
  exact dp_iff (definableEval A.de A.dc p (hu 0) hv)
    (definableEval A.de A.dc p (dt_add (hu 0) (dt_const (num 1))) hv)

def Rows (i : M) :=
  ∀ p a, A.cut i a → ∃ b, A.cut i b ∧
    ∀ x, A.edge x b ↔ A.edge x a ∧ A.test p x

theorem definedRows : Definable A.Rows := by
  have de := A.de
  have dc := A.dc
  have dt := A.dt
  unfold Rows
  definable

theorem atMove {i : M} (p : Frm n) (v : Fin n → M)
    (s : A.Moves i (G.TwoLevels.rel 0 p) (num 0) v) :
    eval A.edge (A.cut i) v p ↔ eval A.edge (A.cut (S i)) (A.h ∘ v) p := by
  unfold Moves at s
  rw [rel_ok,rel_ok] at s
  exact s

def compareTest (p : Frm n) : Aux n := .close (.bi (G.TwoLevels.rel 0 p) (G.TwoLevels.rel 1 p))

theorem propagate {i : M} (p : Frm n)
    (s : A.Moves i (compareTest p) (num 0) (fun _ => num 0)) :
    A.Includes p i → A.Includes p (S i) := by
  simp only [Moves,compareTest,holds,rel_ok,Nat.zero_add] at s
  exact s.mp

def row : Aux 3 :=
  .ex 1 (.both (.low 0 1) (.all 2
    (.bi (.mem 2 1) (.both (.mem 2 0) (.pred 2)))))

def extendRow : Aux 3 := .params (.all 0 (.imp (.low 0 0) row))

theorem evalRow (i q : M) (v : Fin 3 → M) :
    holds A.edge (A.window i) A.test 0 q v row ↔
    ∃ b, A.cut i b ∧ ∀ x, A.edge x b ↔ A.edge x (v 0) ∧ A.test q x := by
  simp +decide [row,holds,window,put]

theorem baseRow (s : ∀ a p, A.Moves (num 0) row p (fun _ => a)) :
    A.Rows (num 0) := by
  intro p a ha
  have t := s a p
  rw [Moves,evalRow,evalRow] at t
  apply t.mpr
  obtain ⟨b,hb,k⟩ := A.raw a (A.j p)
  refine ⟨b,hb,fun x => (k x).trans ?_⟩
  simp only [Function.comp_apply,A.fixed a ha]
  exact ⟨And.right,fun e => ⟨A.down x a ha e.1,e⟩⟩

theorem stepRow {i : M}
    (s : A.Moves i extendRow (num 0) (fun _ => num 0)) :
    A.Rows i → A.Rows (S i) := by
  simp only [Moves,extendRow,holds,evalRow,put,↓reduceIte] at s
  exact s.mp

variable [IsPA M]

theorem through {P : M → Prop} (m : M) (defn : Definable P)
    (base : P (num 0)) (step : ∀ i, lt i m → P i → P (S i)) : P m := by
  have d : Definable (fun i => le i m → P i) :=
    dp_imp (dp_or (dp_lt (dt_var 0) (dt_const m)) (dp_eq (dt_var 0) (dt_const m))) defn
  refine induction_on m d (fun _ => base) ?_ (.inr rfl)
  intro i ih u
  have hi := lt_of_lt_of_le (lt_succ_self i) u
  exact step i hi (ih (.inl hi))

/-- One relativized test at the bottom and one closing its comparison
with the next cut suffice for each fixed formula. -/
theorem inclusion (m : M) (p : Frm n)
    (base : ∀ v, A.Moves (num 0) (G.TwoLevels.rel 0 p) (num 0) v)
    (advance : ∀ i, lt i m → A.Moves i (compareTest p) (num 0) (fun _ => num 0)) :
    A.Includes p m := by
  refine through m (A.definedIncludes p) ?_ (fun i hi => A.propagate p (advance i hi))
  intro v hv
  have fixed : A.h ∘ v = v := funext fun i => A.fixed _ (hv i)
  have k := A.atMove p v (base v)
  rw [fixed] at k
  exact k

/-- Two three-slot tests suffice for subrows through the internal height. -/
theorem subrow (m : M)
    (base : ∀ a p, A.Moves (num 0) row p (fun _ => a))
    (advance : ∀ i, lt i m → A.Moves i extendRow (num 0) (fun _ => num 0)) :
    A.Rows m :=
  through m A.definedRows (A.baseRow base) (fun i hi => A.stepRow (advance i hi))

#print axioms definedIncludes
#print axioms definedRows
#print axioms inclusion
#print axioms subrow
end Family
end LTF.TOP3.Offset
