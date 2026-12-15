import LTF.TOP3.FullFixed

/-! No admissible representative belongs to the original zero,
even after moving a column. The same zero starts the infinity line. -/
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


open Names (beta omega holds basePoint)

variable (tbl : Certified c g p v d) (logic : Legal c g p v hi) (pos : lt (num 0) h)
include tbl logic pos

theorem emptyOld (low : lt (quant k (opposite (holds k i))) d) (ne : i ≠ k)
    (e : atOld w i (beta (num 0))) (step : Point.Step (num 2) w o) :
    (verdict c g p v hi (quant k (opposite (holds k i)))).pos o := by
  let D := atFixed c g p d i (beta (num 0)) (fun _ hs r => Names.betaPush pos hs r _)
  apply logic.allYes (D := D) (k := 1) low step e
  intro w u z path m a
  have r := insideNeg (subLow low)
  rw [logic.flip (subLow low)]
  apply (verdict c g p v hi _).reject.now (P := D) _ path
    ((show atOld w i _ from m).edit a ne)
  intro v' t yes
  obtain ⟨x,b⟩ := Env.Good.get v'.valid (varLow low)
  have old : atOld v' i (beta (num 0)) := t
  obtain ⟨y,mem,_⟩ := (fullMem (w := v') tbl hi r b old.1).1.mp yes
  exact H6.History.empty y ((g.base.entry old.2 y).mp mem).2

theorem fullEmptyCode (low : lt (existsC i (quant k (opposite (holds k i)))) d)
    (ne : i ≠ k) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 4) (existsC i (quant k (opposite (holds k i)))) := by
  apply validAt
  intro w o step
  obtain ⟨u,alt,e⟩ := installOld (x := beta (num 0)) w (exLow low).1
    ⟨w.front.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le pos w.front.start)⟩
  apply logic.exLater (k := 2) low step alt
  intro z l
  exact emptyOld tbl logic pos (exLow low).2 ne e l

theorem fullEmpty (hc : lt (num B.ZAx.empty.form.code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 4) (num B.ZAx.empty.form.code) := by
  have eq : (num B.ZAx.empty.form.code : M) =
      existsC (num 0) (quant (num 7) (opposite (holds (num 7) (num 0)))) :=
    H6.Literal.emptyLabelCode
  rw [eq] at hc ⊢
  intro u v' path bad
  exact fullEmptyCode tbl logic pos hc (fun z =>
    (show (0 : Nat) ≠ 7 by decide) (num_inj.mp z)) path bad

theorem fullBase (hc : lt (basePoint i j r) d) (ij : i ≠ j) (jr : j ≠ r)
    (a : atOld w i (omega M)) (e : Point.Step (num 6) w o) :
    (verdict c g p v hi (basePoint i j r)).pos o := by
  obtain ⟨u,hit,b⟩ := installOld (x := beta (num 0)) w (exLow hc).1
    ⟨w.front.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le pos w.front.start)⟩
  apply logic.exLater (k := 4) hc e hit
  intro y step
  obtain ⟨q,m,t⟩ := Frame.parts (i := 2) (j := 2) step
  have l := (exLow hc).2
  apply logic.andYes l t
  · exact emptyOld tbl logic pos (conjLow l).1 jr b m
  exact readOld tbl hi (conjLow l).2 (b.later m) ((a.edit hit ij).later m)
    (Names.memOmega.mpr ⟨_,rfl⟩)

#print axioms fullEmpty
#print axioms fullBase
end LTF.TOP3.Command.Heredity.Expiry