import LTF.TOP3.AgePrice
import LTF.TOP3.CommandTrial
import LTF.TOP3.RelativeProduce

/-! At the selected trial the clock and the observations run on
the same columns. The numerical condition concerns only the time
of this first guard. Four steps always fit the fixed overhead. -/
namespace LTF.TOP3.Command.Age
open Laver.Arith
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X W : Type} [Ops M] [IsPA M] {s t h H l n r m j K : M}
  {T : Table s t} {P : Slots T h X} {L : Series T h H l} {F : Frame M W}

open Relative (Scale Look spanSize)
open Heredity (Rows)
variable {Q : Slots T h M} {raw : M → M → M → Prop} {d a b c : M}

theorem enoughLength {d : M} (p : paid n d) : le n (add d (num 323)) := by
  have b : le n (S (S (S (S n)))) := by
    exact le_of_lt (lt_succ.mpr (le_of_lt (lt_succ.mpr
      (le_of_lt (lt_succ.mpr (le_of_lt (lt_succ_self _)))))))
  have q := le_trans b (le_of_lt (lt_two_pow_self _))
  have v : lt (num 256 : M) (num 323) := num_lt.mpr (by decide)
  exact le_trans (le_trans q p) (add_le_add_left (le_of_lt v) d)

structure Start (L : Series T h H l) (R : Rows Q raw) (A : Look Q raw) (n : M)
    (J : Scale L R A (S (load n))) : Prop where
  read : J.Readable
  full : ∀ {x y}, Q.ok (L.col (num 0) (num 0)) x → Q.ok (L.col (num 0) (num 0)) y →
    ∃ w z : Joint L (Relative.duo Q) (dial (load n)),
      (frame L (Relative.duo Q) (dial (load n))).Step n w z ∧
        w.1.time = num 0 ∧ w.1.arg = (x,y) ∧ w.2 = beginAt n
  eq : J.Disjoint J.equals (num 4)
  mem : J.Disjoint J.belongs (num 3)

theorem startAt (trial : Chain T h H l a) (p : Env.Finite Q b) (R : Rows Q raw)
    (A : Look Q raw) (sized : paid n d) (clock : le (add d (num 323)) l)
    (room : lt (add d (num 323)) H) :
    ∃ J : Scale trial.series R A (S (load n)), Start trial.series R A n J := by
  obtain ⟨J,u⟩ := Relative.Stages.produce trial p R A (lt_trans (fit sized) room)
  refine ⟨J,u,?_,J.eqDisjoint,J.memDisjoint⟩
  intro x y o v
  obtain ⟨w,z,h,k,r,_⟩ := Point.start trial.series (Relative.duo Q)
    (x := (x,y)) ⟨o,v⟩ (le_trans (enoughLength sized) clock)
  obtain ⟨i,e⟩ := runAt n
  exact ⟨(w,beginAt _),(z,i),⟨h,e⟩,k,r,rfl⟩

theorem atSelected {σ : Fin 8 → M} (sel : SatCtx σ H6.Pieces.selected) :
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = σ 3 ∧ η 32 = σ 4 ∧
    ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (σ 4)) (η 29) (η 20),
      ∀ {P : Slots (actual η ok) (S (η 21)) M} {a : M} {raw : M → M → M → Prop},
      Env.Finite P a → ∀ (R : Rows P raw) (A : Look P raw) (n : M), paid n (σ 5) →
        ∃ J : Scale c.toChain.series R A (S (load n)), Start c.toChain.series R A n J := by
  obtain ⟨η,ok,trial,count,high,c⟩ := original sel
  refine ⟨η,ok,trial,count,c,?_⟩
  intro P a raw p R A n sized
  have cnt : σ 4 = add (add (σ 5) (num 323)) (add (σ 7) (σ 6)) :=
    soundCtx H6.Pieces.count σ sel
  have bound : le (add (σ 5) (num 323)) (σ 4) := by rw [cnt]; exact le_add_right ..
  exact startAt c.toChain p R A sized (le_of_lt (lt_succ.mpr bound))
    (lt_of_le_of_lt bound high)

#print axioms atSelected
end LTF.TOP3.Command.Age
