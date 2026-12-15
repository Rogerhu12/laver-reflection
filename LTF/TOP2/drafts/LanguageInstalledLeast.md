import LTF.TOP2.LanguageFullLeast
import LTF.TOP3.FullSigns

/-!
# An installed minimum in the actual Full program

A current positive membership supplies a minimizer in the admitted
domain. The same representative works against every positive pair
at this column, including assignments unrelated to the original one.
No persistence of this minimum under changing the column is used.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Minimum
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Heredity.Unique
open Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X a x y z l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b} {c : Chain T h H l X}
  {w : Assign c g p d}

variable (tbl : Certified c g p v d) (high : lt d H)
include tbl high

theorem installed (low : lt (holds i j) d) (ij : j ≠ i)
    (atX : Env.At d b w.arg i x) (atA : Env.At d b w.arg j a)
    (hit : (verdict c g p v high (holds i j)).pos w) :
    ∃ y, ∃ u : Assign c g p d, Alt i w u ∧
      Env.At d b u.arg i y ∧ Env.At d b u.arg j a ∧
      (verdict c g p v high (holds i j)).pos u ∧
      ∀ o : Assign c g p d, o.col (num 0) = w.col (num 0) →
        ∀ k z, lt (holds k i) d → lt (holds k j) d →
        Env.At d b o.arg i y → Env.At d b o.arg j a → Env.At d b o.arg k z →
        (verdict c g p v high (holds k i)).pos o →
        ¬ (verdict c g p v high (holds k j)).pos o := by
  have query := (fullMem (w := w) tbl high low atX atA).1.mp hit
  obtain ⟨y,edge,least⟩ := actual g w.front.base query
  have valid := (restrictedRows g p).member (Env.Good.ok w.valid atA) edge
  obtain ⟨arg,ok,off,atY⟩ := Env.install (finite g p) w.valid atX.1 valid
  let u : Assign c g p d := ⟨w.col,w.time,arg,w.bound,w.src,w.front,ok⟩
  have member : Env.At d b u.arg j a := (off _ ij _).mp atA
  refine ⟨y,u,⟨rfl,rfl,off⟩,atY,member,fullEdge (w := u) tbl high low atY member edge,?_⟩
  intro o same k z e f left right atZ yes also
  have toY := (fullMem (w := o) tbl high e atZ left).1.mp yes
  have toA := (fullMem (w := o) tbl high f atZ right).1.mp also
  rw [same] at toY toA
  exact least z toY toA

#print axioms installed
end LTF.TOP3.Command.Heredity.Expiry.Minimum
