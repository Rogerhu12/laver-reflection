import LTF.TOP2.LanguagePathLow

/-!
# The original two has no three-edge path

Membership may choose a different representative at each edge.
Transport the path across both equalities before using the
height bound of the old name.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Shadow
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (Ok beta holds)
open Relative (Look)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U V a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def heightC (r i j k : M) :=
  quant i (quant j (quant k
    (arrow (holds i r) (arrow (holds j i) (opposite (holds k j))))))

private theorem heightFalse (tbl : Certified c g p v d) (high : lt d H)
    (l : lt (holds i r) d) (m : lt (holds j i) d) (n : lt (holds k j) d)
    (own : atOld w r (beta (S (S (num 0)))))
    (a : (verdict c g p v high (holds i r)).pos w)
    (b : (verdict c g p v high (holds j i)).pos w)
    (e : (verdict c g p v high (holds k j)).pos w) : False := by
  obtain ⟨x,hx⟩ := Env.Good.get w.valid (Names.lhs (j := 1) r l)
  obtain ⟨y,hy⟩ := Env.Good.get w.valid (Names.lhs (j := 1) i m)
  obtain ⟨z,hz⟩ := Env.Good.get w.valid (Names.lhs (j := 1) j n)
  obtain ⟨_,mx,ex⟩ := (fullMem (w := w) tbl high l hx own.1).1.mp a
  obtain ⟨_,my,ey⟩ := (fullMem (w := w) tbl high m hy hx).1.mp b
  obtain ⟨_,mz,_⟩ := (fullMem (w := w) tbl high n hz hy).1.mp e
  have p₁ : Look.path raw (w.col (num 0)) y (S (num 0)) :=
    Look.pathStep.mpr ⟨_,mz,Look.pathZero ..⟩
  have p₂ : Look.path raw (w.col (num 0)) x (S (S (num 0))) :=
    Look.pathStep.mpr ⟨_,my,Full.path g w.front.base ey _ p₁⟩
  have p₃ : Look.path raw (w.col (num 0)) (beta (S (S (num 0)))) (S (S (S (num 0)))) :=
    Look.pathStep.mpr ⟨_,mx,Full.path g w.front.base ex _ p₂⟩
  exact not_lt_of_le ((Look.betaPath g.context.rows g.base own.2 _).mp p₃) (lt_succ_self _)

theorem heightAt (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 0) h) (lo : lt (heightC r i j k) d)
    (ri : r ≠ i) (rj : r ≠ j) (rk : r ≠ k)
    (own : atOld w r (beta (S (S (num 0))))) (step : Point.Step (num 6) w o) :
    (verdict c g p v hi (heightC r i j k)).pos o := by
  let D := atFixed c g p d r (beta (S (S (num 0)))) (fun _ l f => Names.betaPush pos l f _)
  apply logic.allYes (k := 5) (D := D) lo step own
  intro w₁ u₁ o₁ time t change
  apply logic.allYes (k := 4) (D := D) (subLow lo) time
    ((show atOld w₁ r _ from t).edit change ri)
  intro w₂ u₂ o₂ path₂ q edit
  apply logic.allYes (k := 3) (D := D) (subLow (subLow lo)) path₂
    ((show atOld w₂ r _ from q).edit edit rj)
  intro w₃ u₃ o₃ path₃ s move
  have l := subLow (subLow (subLow lo))
  rw [numeral 2] at path₃
  apply (logic.imp l).abstracted (P := D) _ path₃ ((show atOld w₃ r _ from s).edit move rk)
  rintro u z path ⟨old,hx,no⟩
  refine (verdict c g p v hi (arrow (holds j i) (opposite (holds k j)))).reject.clash ?_
    ((verdict c g p v hi _).neg.stable path no)
  rw [numeral 1] at path
  let B := D.both (verdict c g p v hi (holds i r)).pos
  apply (logic.imp (argR l)).abstracted (P := B) _ path ⟨old,hx⟩
  rintro u' z' tail ⟨known,hy,no'⟩
  refine (verdict c g p v hi (opposite (holds k j))).reject.clash ?_
    ((verdict c g p v hi _).neg.stable tail no')
  rw [logic.flip (argR (argR l))]
  apply (verdict c g p v hi (holds k j)).reject.now
    (P := B.both (verdict c g p v hi (holds j i)).pos) _ tail ⟨known,hy⟩
  rintro u'' ⟨⟨own',a⟩,b⟩ e
  exact heightFalse tbl hi (argL l) (argL (argR l)) (insideNeg (argR (argR l))) own' a b e

#print axioms heightAt
end LTF.TOP3.Command.Heredity.Expiry.Shadow
