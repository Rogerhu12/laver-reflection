import LTF.TOPQUOT.FoldRules

/-! A surjective coding with fixed first-order equality and membership
tests carries an interpretation of all internal formulas. No uniform
external choice of an assignment is postulated. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

structure Presentation (w : World M X) (T : Language) (Y : Type) where
  proj : X → Y
  rep : ∀ y, ∃ x, proj x = y
  mem : Y → Y → Prop
  eqRead : T.eqTest.Reads w (fun x y => proj x = proj y)
  memRead : T.memTest.Reads w (fun x y => mem (proj x) (proj y))

namespace Presentation
variable {w : World M X} {T : Language} (D : Presentation w T Y)

noncomputable def sectionOf (y : Y) : X := Classical.choose (D.rep y)

theorem section_eq (y : Y) : D.proj (D.sectionOf y) = y :=
  Classical.choose_spec (D.rep y)

theorem eqDef : Definable₂ (fun a b => D.proj (w.read a) = D.proj (w.read b)) := by
  have spec (a b : M) : D.proj (w.read a) = D.proj (w.read b) ↔
      w.holds (num T.eqTest.direct.code) (pair a (pair b (num 0))) := by
    have k : Lookup (pair a (pair b (num 0))) (num 1) b := by
      rw [numeral 0]
      exact (Assignment.tail a _ (num 0) b).mpr (Assignment.first _ _)
    rw [D.eqRead.1,w.ofLookup k,w.ofLookup (Assignment.first _ _)]
  simp only [spec]
  exact app₂ w.defined (dt_const _) (dt_pair (dt_var 0) (dt_pair (dt_var 1) (dt_const _)))

noncomputable def names : Naming M Y where
  read a := D.proj (w.read a)
  quote y := w.quote (D.sectionOf y)
  read_quote y := by rw [w.read_quote,D.section_eq]
  equality := D.eqDef

theorem proj_value (e i : M) :
    D.names.value e i = D.proj (w.value e i) := rfl

theorem proj_put (e i : M) (y : Y) :
    D.names.put e i y = w.put e i (D.sectionOf y) := rfl

theorem evalDef (w : World M X) (T : Language) :
    Definable₂ (fun q e => w.holds (T.code q) e) := by
  have spec (q e : M) : w.holds (T.code q) e ↔
      ∃ u, T.code q = u ∧ w.holds u e :=
    ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩
  simp only [spec]
  unfold Definable₂
  apply dp_ex
  apply dp_and
  · apply app₂ T.defined <;> apply dt_var
  apply app₂ w.defined <;> apply dt_var

noncomputable def reading : Reading M Y where
  names := D.names
  mem := D.mem
  eval q e := w.holds (T.code q) e
  defined := evalDef w T
  eqAt i j e := by
    rw [T.eqOp,D.proj_value,D.proj_value]
    exact Binary.readAt D.eqRead i j e
  memAt i j e := by
    rw [T.memOp,D.proj_value,D.proj_value]
    exact Binary.readAt D.memRead i j e
  negAt a e := by rw [T.negOp,w.negAt]
  impAt a b e := by rw [T.impOp,w.impAt]
  inst i q e h x := by
    rw [T.allOp,w.allAt] at h
    exact h (D.sectionOf x)
  gen i q e h := by
    rw [T.allOp,w.allAt]
    exact fun x => h _ (Off.ofChange _ (w.writes e i x))

noncomputable def world : World M Y := D.reading.world

theorem value (e i : M) :
    D.world.value e i = D.proj (w.value e i) := rfl

theorem transfer {q : M} (good : WF q) (e : M) :
    D.world.holds q e ↔ w.holds (T.code q) e :=
  D.reading.atWF good e

theorem valid {q : M} (good : WF q) :
    D.world.Valid q ↔ w.Valid (T.code q) :=
  forall_congr' (D.transfer good)

theorem agrees (q : M) {e f : M}
    (h : ∀ i, D.proj (w.value e i) = D.proj (w.value f i)) :
    D.world.holds q e ↔ D.world.holds q f :=
  D.reading.congr _ h

#print axioms world
#print axioms transfer
end Presentation
end LTF.TOPQUOT
