import LTF.TOP3.DigitInitial

/-! The moving initial segment and the old limit have the same
comparison at every level. There is no assertion that their two
literal member rows agree. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Digits
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Family Seen Scale Look spanSize)
open Names (Fits Ok beta)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m U E H l N X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {Q : M → M → Prop} {D : M → Prop} {C : M → M}

variable {F : M → M} {R : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {L : Series T h H l} {J : Scale L R K N}
open Names (omega)
open Relative (spanStep spanStart)

open Relative (same miss)

theorem viewed (J : Scale L R K N)
    (a : Complete g p (F (num 0)) E y) (low : le (F (num 0)) E)
    (base : lt (num 1) h) (row : Row T h j)
    (edge : Edge T h H (image T j F) C)
    (size : le (T.action j (S E)) (C (num 0)))
    (lo : le n N) (seen : Seen L (spanSize n) C)
    (high : le (S (S (spanSize n))) H) :
    (same (J.mem n)).holds (omega M,P.push j y) C := by
  intro q w lim
  obtain ⟨k,co⟩ := compose T q j
  obtain ⟨e,sz⟩ := projected edge size high lim co
  have t := e.dst.bound (zero_le _)
  have b := e.dst.start
  have m := edge.dst.bound (zero_le _)
  have v := moveOmega g base edge.dst.start m w t
  have f := P.mul a.row.1 w row co (lt_of_le_of_lt sz t)
  have r := co.row w row
  have stop := e.dst.cut (le_of_lt (lt_succ_self _))
  have seen' : Seen L (spanSize n) (image T q C) := seen.map w (stop.bound (le_of_lt (lt_succ_self _)))
  change miss (J.mem n) (image T q C) (P.push q (omega M)) (P.push q (P.push j y)) ∨
    miss (J.mem n) (image T q C) (P.push q (P.push j y)) (P.push q (omega M)) → False
  rw [v,f]
  rintro (⟨z,oz,⟨x,hit,eq⟩,no⟩|⟨z,oz,⟨x,hit,eq⟩,no⟩)
  · obtain ⟨i,rfl,fit⟩ := (readOmega g base b t).mp hit
    exact Chosen.noNegative (J := J) a (always T h E) (lt_trans zero_lt_one base)
      lo seen' r e sz (lt_succ_self _) fit trivial oz eq no
  have p₀ := Chosen.oldRow a low base b t r sz hit
  exact (J.mem n).clash (x := (z,omega M)) stop
    ⟨oz,oldPresent g p (oldOmega base b t)⟩ ⟨x,p₀,eq⟩ no

theorem allLevels (J : Scale L R K N)
    (a : Complete g p (F (num 0)) E y) (low : le (F (num 0)) E)
    (base : lt (num 1) h) (row : Row T h j)
    (edge : Edge T h H (image T j F) C)
    (size : le (T.action j (S E)) (C (num 0)))
    (lo : le n N) (seen : Seen L (spanSize n) C) :
    (J.level n).holds (omega M,P.push j y) C := by
  have t := edge.dst.bound (zero_le _)
  have a₀ := oldPresent g p (oldOmega base edge.dst.start t)
  have a₁ := (slots g p).extend ((slots g p).valid a.ok row
    (lt_of_le_of_lt size t)) size t
  apply (J.law lo seen a₀ a₁).mpr
  refine ⟨initialAt K a base row edge size J.start,?_⟩
  intro i b
  have hi := spanStep b
  exact viewed J a low base row edge size (le_trans (le_of_lt b) lo)
    (seen.cut (J.low lo) (Relative.spanLe (le_of_lt b))) (le_trans hi (J.low lo))

#print axioms allLevels
end LTF.TOP3.Command.Heredity.Expiry.Digits
