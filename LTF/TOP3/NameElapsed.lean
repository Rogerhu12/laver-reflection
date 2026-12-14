import LTF.TOP3.NameDelivers
import LTF.TOP3.NameFixed
import LTF.TOP3.CommandOut

/-! Numeral availability after an internal interval. The column
endpoints are the image coordinates in the original trial. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

variable {X : M}

def Grows (L : Series T h H l) (p : lt (num 0) h) (d n : M) :=
  ∀ {w z : World L p d}, (frame L p d).Step n w z →
    le (add (w.col (num 0)) n) (z.col (num 0))

private theorem growsDef (C : Chain T h H l X) (p : lt (num 0) h) (d : M) :
    Definable (Grows C.series p d) := by
  have dom := (Env.liftFinite (finite T p) d).dom
  have eq : Grows C.series p d = (fun n => ∀ i j x u y,
      Inside C.series (domain T p d) n i j x →
      Coord C.series i j (num 0) u → Coord C.series (add i n) j (num 0) y →
      le (add u n) y) := by
    funext n
    apply propext
    constructor
    · rintro f i j x _ _ path ⟨_,rfl⟩ ⟨_,rfl⟩
      obtain ⟨w,z,e,_,_,src,_,_,dst⟩ := path.ends
      have result := f e
      rw [src,dst] at result
      exact result
    · intro f w z e
      obtain ⟨j,r,src,dst⟩ := Point.Step.inside e
      rw [src,dst]
      exact f _ _ _ _ _ r ⟨r.2.1.small,rfl⟩ ⟨r.2.1.small,rfl⟩
  rw [eq]
  unfold Definable le
  repeat' first
    | apply app₄ (insideDef (P := domain T p d) C dom)
    | apply app₄ (coordDef C)
    | apply dp_all
    | apply dp_imp
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_var
    | apply dt_const
    | apply dt_add

theorem grows (C : Chain T h H l X) (p : lt (num 0) h) (d n : M) :
    Grows C.series p d n := by
  apply induction_on n (growsDef C p d)
  · intro w z step
    rw [add_zero,Point.same step]
    exact le_refl _
  intro k ih w z step
  obtain ⟨y,u,v⟩ := Frame.last step
  rw [add_succ]
  exact le_trans (upLe (ih u)) (later v)

theorem heightLe (e : (frame L p d).Step n w z) :
    le (w.col (num 0)) (z.col (num 0)) := by
  rcases zero_le n with h|h
  · exact le_of_lt ((Point.forward e h).before (zero_le _) (zero_le _))
  subst n
  rw [Point.same e]
  exact le_refl _

#print axioms grows
end LTF.TOP3.Command.Names
