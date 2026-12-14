import LTF.I.ReferenceRun
import LTF.H.Length
import LTF.A.DefTerm

/-! Raw primitive recursion, evaluated in the original PA model. A
row is required in every table closed through the requested step.
The seed and the number of iterations are independent parameters. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B
variable {M : Type} [Ops M] {n : Nat}
  {a b c f : Raw.A} {x d i j k p q y z : M}

open Laver.Arith (Term)

def Loop (f : Raw.A) (x d k y : M) :=
  ∀ s : M, (mark s (num 0) d ∧ ∀ i, (∃ t, k = add i t) → ∀ z w,
    mark s i z → Runs f (pair x (pair i z)) w → mark s (S i) w) → mark s k y

theorem loopDef (f : Raw.A) (x d : M) : Definable₂ (Loop f x d) := by
  have r := runsDef (M := M) f
  unfold Definable₂ Loop S
  repeat' first
    | apply app₂ r
    | apply dp_mark
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dp_eq
    | apply dp_and
    | apply dt_pair
    | apply dt_const
    | apply dt_var
    | apply dt_add

private theorem leWitness (ρ : Fin n → M) (x y : Term n) :
    sat ρ (B.Order.le x y) ↔ ∃ t, val ρ y = add (val ρ x) t := by
  simp only [B.Order.le,sat_ex,sat,val_lift,val]
  rfl

theorem fromLoop (u : Runs a x d) (v : Runs b x k) (h : Loop f x d k y) :
    Runs (.prim a b f) x y := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo,Raw.bindOne,Raw.recGraph,Raw.closed,Raw.rule,
    Raw.advance,Raw.mark,Raw.stepArg,satBit,leWitness,sat_and,sat_ex,sat,
    satGraph,valNext,valPair,val_lift,val]
  exact ⟨d,u,k,v,h⟩

variable [IsPA M]

theorem loopZero (f : Raw.A) (x d : M) : Loop f x d (num 0) d :=
  fun _ h => h.1

theorem loopStep (a : Loop f x d k y) (b : Runs f (pair x (pair k y)) z) :
    Loop f x d (S k) z := by
  intro s h
  refine h.2 k ⟨num 1,rfl⟩ y z ?_ b
  refine a s ⟨h.1,?_⟩
  rintro i ⟨t,e⟩
  exact h.2 i ⟨S t,by rw [e,add_succ]⟩

theorem loopTotal (r : ∀ w : M, ∃ z, Runs f w z) (x d k : M) : ∃ y, Loop f x d k y := by
  have defn := loopDef f x d
  apply induction_on (P := fun i => ∃ y, Loop f x d i y) k (by definable)
  · exact ⟨_,loopZero f x d⟩
  · rintro i ⟨y,g⟩
    obtain ⟨z,w⟩ := r (pair x (pair i y))
    exact ⟨z,loopStep g w⟩

private def lifted (f : Raw.A) : Raw.A :=
  .prim Raw.A.id.tl.hd Raw.A.id.tl.tl (.comp f (.pair Raw.A.id.hd.hd Raw.A.id.tl))

private theorem extract (h : Loop f x d k y) :
    Runs (lifted f) (pair x (pair d k)) y := by
  have w : Runs Raw.A.id.tl (pair x (pair d k)) (pair d k) := by
    unfold Runs
    rw [Raw.A.graph]
    simp only [Raw.bindOne,Raw.proj,Bool.false_eq_true,↓reduceIte,satUnion,
      sat_ex,sat_and,satGraph,sat,valPair,val_lift,val]
    exact ⟨pair x (pair d k),rfl,.inr ⟨x,rfl⟩⟩
  have hm : Runs Raw.A.id.tl.hd (pair x (pair d k)) d := by
    unfold Runs
    rw [Raw.A.graph]
    simp only [Raw.bindOne,Raw.proj,↓reduceIte,satUnion,sat_ex,sat_and,
      satGraph,sat,valPair,val_lift,val]
    exact ⟨_,w,.inr ⟨_,rfl⟩⟩
  have hn : Runs Raw.A.id.tl.tl (pair x (pair d k)) k := by
    unfold Runs
    rw [Raw.A.graph]
    simp only [Raw.bindOne,Raw.proj,Bool.false_eq_true,↓reduceIte,satUnion,
      sat_ex,sat_and,satGraph,sat,valPair,val_lift,val]
    exact ⟨_,w,.inr ⟨_,rfl⟩⟩
  apply fromLoop hm hn
  intro s t
  refine h s ⟨t.1,?_⟩
  intro i hi z w r g
  apply t.2 i hi z w r
  obtain ⟨u,hu,hf⟩ := runComp g
  obtain ⟨p,q,hp,hq,e⟩ := runPair hu
  rwa [e,hdOf (p := x) (q := pair d k) (fun _ h => fstOf h) hp,sndOf hq] at hf

theorem loopUnique (u : Loop f x d k y) (v : Loop f x d k z) : y = z :=
  runsUnique (extract u) (extract v)

#print axioms loopTotal
#print axioms loopUnique
end LTF.TOP3.Run
