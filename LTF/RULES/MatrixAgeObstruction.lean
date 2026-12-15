import LTF.TOP3.MatrixTrial

/-! A necessary age bound for the original profile-count replay.
Unlike a chronological length bound, it follows by removing each actual
guard of the same live stack. In particular, at peaks six through eight
the old fullTime cannot run on the old age carrier, even though it fits
the original chronological columns. This is not a counterexample to the
original local context, nor to any of the three Origin targets. -/
namespace LTF.RULES.MatrixAgeObstruction
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command LTF.TOP3.Command.Age
open LTF.TOP3.Command.Age.Stack
open LTF.TOP3.Command.Age.Matrix
open Syntax (tower peak limit count box window spread)
variable {M : Type} [Ops M] [IsPA M]

private theorem reserveGrows {n : M} (positive : lt (num 0) n) (g : M) :
    le (pow (num 2) n) (reserve n g) := by
  have one : le (num 1) n := by
    rw [numeral 0]
    exact succ_le_of_lt positive
  have ticksBound : le (num 1) (ticks n g) :=
    le_trans one (ticksLarge n g)
  have clockBound : le (pow (num 2) n) (S (advance n g)) := by
    rw [clock,mul_comm]
    exact le_mul_of_pos_right _ (zero_lt_succ g)
  have rest : le (S (advance n g)) (reserve n g) := by
    unfold reserve
    rw [add_comm (ticks n g) (advance n g)]
    simpa only [numeral 0,add_succ,add_zero] using
      (add_le_add_left ticksBound (advance n g))
  exact le_trans clockBound rest

private theorem peel {K i n x y : M}
    (left : Live K (S i) x) (right : Live K (S i) y)
    (walk : Walk (S i) n x y) :
    ∃ g u v, Live K i u ∧ Live K i v ∧ Walk i (reserve n g) u v := by
  obtain ⟨u,g,z,rfl,live,_⟩ := liveStep.mp left
  obtain ⟨v,finish,path⟩ :=
    (roomNext (n := n) (g := g) live).mpr ⟨left,y,right,walk⟩
  exact ⟨g,u,v,live,finish,path⟩

private def Bound (K i : M) :=
  ∀ r n u v x y, tower r = u → tower (add r i) = v →
    lt u n → Live K i x → Live K i y → Walk i n x y → lt v K

private theorem boundDefined (K : M) : Definable (Bound K) := by
  unfold Definable Bound
  repeat' first
    | apply app₂ (Syntax.towerDef (M := M))
    | apply app₂ (liveDef K)
    | apply app₄ walkDef
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

/-- Every guard costs an actual exponential, uniformly for internal
stack heights. No external induction on a standard formula or height
is substituted for the PA induction. -/
private theorem bound (K i : M) : Bound K i := by
  apply induction_on i (boundDefined K)
  · intro r n u v x y first last small left right path
    rw [add_zero] at last
    have value : v = u := last.symm.trans first
    rw [value]
    exact lt_of_lt_of_le small (short left right path)
  intro i previous r n u v x y first last small left right path
  have low : lt (tower r) n := first.symm ▸ small
  have positive : lt (num 0) n := lt_of_le_of_lt (zero_le _) low
  obtain ⟨g,a,b,start,finish,lower⟩ := peel left right path
  have jump : lt (tower (S r)) (reserve n g) := by
    rw [Syntax.rise]
    exact lt_of_lt_of_le (pow_lt_pow_two low) (reserveGrows positive g)
  have output : tower (add (S r) i) = v := by
    rw [succ_add,← add_succ]
    exact last
  exact previous (S r) (reserve n g) _ v a b rfl output jump start finish lower

theorem pathAbove {K i n x y r : M}
    (left : Live K i x) (right : Live K i y) (path : Walk i n x y)
    (low : lt (tower r) n) : lt (tower (add r i)) K :=
  bound K i r n _ _ x y rfl rfl low left right path

private theorem profilesLarge {p : M} (large : le (num 6) p) :
    lt (tower (num 7)) (count (add p p)) := by
  let m := add p p
  have twelve : le (num 12) m := by
    rw [num_add 6 6]
    exact Wire.plusMono large large
  have thirteen : le (num 13) (S m) := by
    rw [numeral 12]
    exact Wire.succMono twelve
  have exponent : lt (num 16) (add (S m) (S m)) := by
    have twentySix : le (num 26) (add (S m) (S m)) := by
      rw [num_add 13 13]
      exact Wire.plusMono thirteen thirteen
    exact lt_of_lt_of_le (num_lt.mpr (by decide : 16 < 26)) twentySix
  have spreadBound : lt (tower (num 5)) (spread (S m)) := by
    rw [numeral 4,Syntax.rise,Syntax.towerFour]
    exact pow_lt_pow_two exponent
  have boxBound : lt (tower (num 5)) (box m) :=
    lt_of_lt_of_le
      (lt_trans spreadBound (snd_lt_pair (S (S m)) (spread (S m))))
      (le_add_left (num 5) (window m))
  have indexBound : lt (tower (num 6)) (pair (box m) (box m)) := by
    rw [numeral 5,Syntax.rise]
    exact lt_of_lt_of_le (pow_lt_pow_two boxBound) (Syntax.powPair ..)
  have totalBound : lt (tower (num 7)) (count m) := by
    rw [numeral 6,Syntax.rise]
    exact pow_lt_pow_two indexBound
  exact totalBound

/-- The published fullTime and the original Blank stack can coexist,
above the actual local-context floor six, only at peak at least nine. -/
theorem readyNeedsNine {d : M} (large : le (num 6) (peak d))
    (ready : Ready (limit d) (S (peak d)) (fullTime d)) :
    le (num 9) (peak d) := by
  apply le_of_not_lt
  intro low
  have small : le (peak d) (num 8) := by
    rw [numeral 8] at low
    exact lt_succ.mp low
  have length : lt (tower (num 7)) (fullTime d) :=
    lt_of_lt_of_le (profilesLarge large) (le_add_right ..)
  obtain ⟨x,y,_,left,right,path⟩ := ready
  have impossible := pathAbove left right path length
  have indices : le (add (peak d) (peak d)) (add (num 7) (S (peak d))) := by
    rw [add_succ,← succ_add,← numeral 7,add_comm (num 8) (peak d)]
    exact add_le_add_left small (peak d)
  exact not_lt_of_le (Syntax.towerMono indices) impossible

theorem noSmallReady {d : M} (large : le (num 6) (peak d))
    (small : lt (peak d) (num 9)) :
    ¬ Ready (limit d) (S (peak d)) (fullTime d) :=
  fun ready => not_lt_of_le (readyNeedsNine large ready) small

open LTF.E.Coded.PAQuery (Table)
variable {s t h H l b : M} {T : Table s t} {L : Series T h H l}
  {P : Slots T h M} {p : Env.Finite P b}

theorem routeNeedsNine {d : M} (large : le (num 6) (peak d))
    (run : Route L p d) : le (num 9) (peak d) := by
  obtain ⟨w,z,path,_,blank,_,_⟩ := run
  exact readyNeedsNine large
    ⟨w.2.val,z.2.val,blank,w.2.property,z.2.property,path.2⟩

#print axioms pathAbove
#print axioms readyNeedsNine
#print axioms routeNeedsNine
end LTF.RULES.MatrixAgeObstruction
