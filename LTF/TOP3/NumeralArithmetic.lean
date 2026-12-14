import LTF.TOP3.NumeralGraph

/-!
# Arithmetic recursion in a reading

The interpreted recursion quantifies over functions in the same set
structure. The PA induction establishing uniqueness follows entries of
an arbitrary such function. Its range is allowed to have other numbers.
-/
namespace LTF.TOP3.Reading.Numbers
open LTF.A.Model
open LTF.B.ArithGraph
variable {M α : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {R : Reading a ρ r} (N : R.Numbers)
  {g : M → M} {i n : M} {f : α}

theorem atMostOf (h : le i n) : AtMost r (N.obj i) (N.obj n) :=
  Or.imp N.strict (congrArg N.obj) h

theorem graphValue (h : N.Graph g (S n) f) (hi : le i n) :
    Entry r f (N.obj i) (N.obj (g i)) := by
  obtain ⟨p,hp⟩ := N.makePair (N.obj i) (N.obj (g i))
  exact ⟨p,(h p).mpr ⟨i,lt_succ.mpr hi,hp⟩,hp⟩

theorem finite (h : N.Graph g (S n) f) : FiniteFunction r f (N.obj n) := by
  constructor
  · intro w hw
    obtain ⟨i,hi,pair⟩ := (h w).mp hw
    exact ⟨N.obj i,N.obj (g i),N.atMostOf (lt_succ.mp hi),N.natural _,pair⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := (N.members (S n) x).mp ((N.succ n x).mpr hx)
  refine ⟨N.obj (g i),N.graphValue h (lt_succ.mp hi),?_⟩
  rintro b ⟨p,hp,pair⟩
  obtain ⟨j,_,other⟩ := (h p).mp hp
  obtain ⟨eq,out⟩ := G.op_unique (r := r) (p := p) (x := N.obj i) (y := b)
    (a := N.obj j) (b := N.obj (g j)) pair other
  rw [N.inj eq]
  exact out

private theorem single {F y x b c : α} (h : FiniteFunction r F y) (hx : AtMost r x y)
    (left : Entry r F x b) (right : Entry r F x c) : b = c := by
  obtain ⟨_,_,unique⟩ := h.2 x hx
  exact (unique b left).trans (unique c right).symm

theorem integer (k : Nat) (z : α) : B.IsNum r k z ↔ z = N.obj (num k) := by
  induction k generalizing z with
  | zero =>
    refine ⟨fun hz => N.extn (fun x => ⟨fun e => (hz x e).elim,
      fun e => (N.zero x e).elim⟩),?_⟩
    rintro rfl
    exact N.zero
  | succ k ih =>
    rw [LTF.A.Model.numeral k]
    constructor
    · rintro ⟨x,hx,s⟩
      rw [(ih x).mp hx] at s
      exact N.extn (fun y => (s y).trans (N.succ _ y).symm)
    · rintro rfl
      exact ⟨_,(ih _).mpr rfl,N.succ _⟩

theorem recursion (dg : TermMap g) (x y : M)
    {B : α → α → Prop} {D : α → α → α → Prop}
    (base : ∀ z, B (N.obj x) z ↔ z = N.obj (g (num 0)))
    (next : ∀ i z, D (N.obj x) (N.obj (g i)) z ↔ z = N.obj (g (S i)))
    (z : α) : RecGraph r B D (N.obj x) (N.obj y) z ↔ z = N.obj (g y) := by
  constructor
  · rintro ⟨_,_,f,fn,⟨u,v,zero,init,v0⟩,step,last⟩
    rw [(N.integer 0 u).mp zero,(base v).mp v0] at init
    let P := fun i => le i y → Entry r f (N.obj i) (N.obj (g i))
    have dp : Definable P := by
      unfold P Definable
      apply dp_imp
      · unfold le
        definable
      · exact N.entryDef dg f
    have advance (i : M) (ih : P i) : P (S i) := by
      intro small
      have lo := lt_of_lt_of_le (lt_succ_self i) small
      obtain ⟨b,hb,_⟩ := fn.2 _ (N.atMostOf small)
      have res := step _ (N.strict lo) _ (N.succ i) _ (ih (le_of_lt lo)) _ hb
      rwa [← (next i b).mp res]
    exact single fn (N.atMostOf (le_refl y)) last
      (induction_on y dp (fun _ => init) advance (le_refl y))
  · rintro rfl
    obtain ⟨f,hf⟩ := N.graph dg (S y)
    have fn := N.finite hf
    refine ⟨N.natural x,N.natural y,f,fn,
      ⟨_,_,N.zero,N.graphValue hf (zero_le _),(base _).mpr rfl⟩,?_,
      N.graphValue hf (le_refl _)⟩
    intro u hu v step c hc b hb
    obtain ⟨i,lo,rfl⟩ := (N.members _ _).mp hu
    have eq : v = N.obj (S i) := N.extn (fun j => (step j).trans (N.succ i j).symm)
    subst v
    have cv := single fn (N.atMostOf (le_of_lt lo)) hc (N.graphValue hf (le_of_lt lo))
    have bv := single fn (N.atMostOf (succ_le_of_lt lo)) hb (N.graphValue hf (succ_le_of_lt lo))
    rw [cv]
    exact (next i b).mpr bv

theorem addition (x y : M) (z : α) :
    AddGraph r (N.obj x) (N.obj y) z ↔ z = N.obj (add x y) := by
  apply N.recursion (g := add x) (B := Eq) (D := fun _ => B.IsSucc r)
    (fun h => dt_add (dt_const x) h) x y
  · intro u
    rw [add_zero]
    exact eq_comm
  · intro i u
    rw [add_succ]
    refine ⟨fun h => N.extn (fun t => (h t).trans (N.succ _ t).symm),?_⟩
    rintro rfl
    exact N.succ _

theorem multiplication (x y : M) (z : α) :
    MulGraph r (N.obj x) (N.obj y) z ↔ z = N.obj (mul x y) := by
  apply N.recursion (g := mul x) (B := fun _ => B.IsNum r 0) (D := fun w c b => AddGraph r c w b)
    (fun h => dt_mul (dt_const x) h) x y
  · intro u
    rw [mul_zero]
    exact N.integer 0 u
  · intro i u
    rw [mul_succ]
    exact N.addition (mul x i) x u

theorem exponentiation (x y : M) (z : α) :
    PowGraph r (N.obj x) (N.obj y) z ↔ z = N.obj (pow x y) := by
  apply N.recursion (g := pow x) (B := fun _ => B.IsNum r 1) (D := fun w c b => MulGraph r c w b)
    (fun h => dt_pow (dt_const x) h) x y
  · intro u
    rw [pow_zero]
    exact N.integer 1 u
  · intro i u
    rw [pow_succ]
    exact N.multiplication (pow x i) x u

#print axioms finite
#print axioms recursion
#print axioms addition
#print axioms multiplication
#print axioms exponentiation
end LTF.TOP3.Reading.Numbers
