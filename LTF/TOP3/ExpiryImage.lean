import LTF.TOP3.ExpiryFamily
import LTF.TOP3.HereditaryInstance

/-! One table with the full domain of quantification, and all
its image collections up to matching of members. No a priori bound
on grades of formula outputs is used. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Family slice)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop}
variable {H l X n a r R f e m c : M} {F G : M → M}
variable {B : Prefix (Env.slots p d) r}

abbrev Assign (C : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) :=
  Point C.series (Env.slots (finite g p) d)

theorem images (C : Chain T h H l X) (pos : lt (num 0) h)
    (hi : lt d H) (mark : le (num 2) d) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : Tri M, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s, ∃ v : M,
      Good C.series (Env.edit (finite g p) d)
        (Env.atom C.series d b raw) v d ∧
      Logic d (Test.top (Point.frame C.series (Env.slots (finite g p) d)))
        (tests C.series (Env.slots (finite g p) d) v hi)
        (Env.edit (finite g p) d).under ∧
      ∀ w z : Assign C g p d, Point.Step (num 1) w z →
        ∀ a, (slots g p).ok (w.col (num 0)) a →
        ∀ n, lt n d → ∀ c, ∀ hc : lt c d, ∃ y,
          Represents g p (w.col H)
            (outputs (finite g p) raw
              (hull C.series (Env.slots (finite g p) d)
                (le_of_lt (affordable hi hc)) (Pos v c))
              w.col H a w.arg) y ∧
          ∃ u : Assign C g p d, (Env.edit (finite g p) d).under n z u ∧
            Env.At d b u.arg n y := by
  obtain ⟨b,P,raw,rank,p,g⟩ := LayerCode.build T pos s
  have r := restrictedRows g p
  have f : Env.Membership (slots g p) raw :=
    ⟨r.graph,fun _ a w z e => r.move a w z e⟩
  obtain ⟨v,tbl,logic⟩ := Env.tables C (finite g p) f hi
  refine ⟨b,P,raw,rank,p,g,v,tbl,logic,?_⟩
  intro w z step a o n small c hc
  have h := Point.forward step zero_lt_one
  have low := succ_le_of_lt h.sep
  have sm := h.dst.bound (zero_le _)
  obtain ⟨y,test⟩ := tapeImage (C := C) g w o (lt_of_le_of_lt low sm) tbl hi mark c hc
  have valid := (slots g p).extend test.1 low sm
  obtain ⟨f,valf,off,atY⟩ := Env.install (finite g p) z.valid small valid
  exact ⟨y,test,⟨z.col,z.time,f,z.bound,z.src,z.front,valf⟩,⟨rfl,rfl,off⟩,atY⟩

#print axioms images
end LTF.TOP3.Command.Heredity.Expiry
