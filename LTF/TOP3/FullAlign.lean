import LTF.TOP3.FullApply

/-! The queried input and output can be changed to equivalent
representatives. The name of the image itself is at a fresh
variable, hence irrelevant to this matrix. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


variable {x' z' f : M}

theorem fullAlign (tbl : Certified c g p v d) (high : lt d H)
    (low : lt a d) (ok : WF a) (small : lt (output a) d)
    (track : Following w y (output a) (num 1) u j)
    (alt : Alt (num 0) u o)
    (x₀ : Env.At d b o.arg (num 0) x) (z₁ : Env.At d b u.arg (num 1) z)
    (time : u.time = w'.time) (col : u.col = w'.col)
    (m : Env.Off d b (num 1) ((Env.slots (finite g p) d).push j w.arg) f)
    (k : Env.Off d b (num 0) f w'.arg)
    (x₀' : Env.At d b w'.arg (num 0) x') (z₁' : Env.At d b w'.arg (num 1) z')
    (xn : Full p raw (u.col (num 0)) x x') (zn : Full p raw (u.col (num 0)) z z') :
    (verdict c g p v high a).pos o ↔ (verdict c g p v high a).pos w' := by
  have rel : ∀ i t s, i ≠ output a → Env.At d b o.arg i t → Env.At d b w'.arg i s →
      Full p raw (u.col (num 0)) t s := by
    intro i t s₁ ne q r
    by_cases a₀ : i = num 0
    · subst i
      rw [Env.Good.unique o.valid q x₀,Env.Good.unique w'.valid r x₀']
      exact xn
    by_cases a₁ : i = num 1
    · subst i
      rw [Env.Good.unique o.valid q ((alt.2.2 _ a₀ _).mp z₁),Env.Good.unique w'.valid r z₁']
      exact zn
    obtain ⟨t₁,old⟩ := Env.Good.get w.valid q.1
    have now := track.kept i ne a₁ _ old
    have moved := Env.moved (finite g p) w.valid track.row
      (track.edge.src.bound (zero_le _)) old
    have also := (k _ a₀ _).mp ((m _ a₁ _).mp moved)
    rw [Env.Good.unique o.valid q ((alt.2.2 _ a₀ _).mp now),Env.Good.unique w'.valid r also]
    exact fullSelf g p (oldOk g (Env.Good.ok u.valid now))
  have span : le (Run.width a) (output a) :=
    le_trans (le_add_right (Run.width a) (num 2)) (le_add_right (input a) (num 1))
  constructor
  · apply fullSync tbl high low ok span small (alt.1.symm.trans time) (alt.2.1.symm.trans col)
    intro i t z h q r
    rw [← alt.2.1]
    exact rel i t z h q r
  apply fullSync tbl high low ok span small (time.symm.trans alt.1) (col.symm.trans alt.2.1)
  intro i t z h q r
  rw [← col]
  exact Full.rev g (rel i z t h r q)

#print axioms fullAlign
end LTF.TOP3.Command.Heredity.Expiry