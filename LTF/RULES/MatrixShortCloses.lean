import LTF.RULES.MatrixShortSource
import LTF.TOP3.MatrixContest

/-! Equality contests on the peak carrier.  The numerical contest
already accepts an arbitrary stack height.  Its equivalence with an
actual two-assignment interval now uses the rank bound of the checked
formula, while retaining the original book, rows and assignment edits. -/
namespace LTF.RULES.MatrixShortCloses
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
open Env (slots edit)
open Relative (Scale Look spanSize)
open Heredity (Rows)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b n m K R B v d X u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {U : M → M → Prop}
  {p : Env.Finite P b} {C : Chain T h H l X}
  {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}

private theorem positive (two : le (num 2) (peak d)) : lt (num 0) (peak d) :=
  lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 2)) two

private theorem room (hi : le (add R (S (S (peak d)))) H) :
    le (add R (peak d)) H :=
  le_trans (add_le_add_left
    (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) R) hi

def ClosesAt (J : Scale L E A (S K)) (p : Env.Finite P b) (d B v n a : M) :=
  ∀ w z w' : StateAt L (slots p d) K (peak d), Joint J p d (peak d) w z →
    (Space L (slots p d) K (peak d)).Step n w w' →
    Positive B v a w → Negative B v a z → False

theorem ClosesAt.later (f : ClosesAt J p d B v n a) (order : le n m) :
    ClosesAt J p d B v m a := by
  intro w z w' same path yes no
  obtain ⟨u,first,_⟩ := Frame.cut path order
  exact f w z u same first yes no

theorem ClosesAt.flip (f : ClosesAt J p d B v n a)
    (g : Lines L (edit p d) (atomAt L raw U d b) K R B v d)
    (hi : le (add R (S (S (peak d)))) H) (low : lt (opposite a) d) :
    ClosesAt J p d B v n (opposite a) := by
  intro w z w' same path yes no
  obtain ⟨u,next⟩ := same.step path
  exact f z w u same.reverse next ((g.flipped z low (wideOf hi low)).2.mp no)
    ((g.flipped w low (wideOf hi low)).1.mp yes)

theorem ClosesAt.joined (f : ClosesAt J p d B v n a) (r : ClosesAt J p d B v n u)
    (g : Lines L (edit p d) (atomAt L raw U d b) K R B v d)
    (hi : le (add R (S (S (peak d)))) H) (two : le (num 2) (peak d))
    (low : lt (arrow a u) d) (bound : MatrixCheckedRank.CodeBound (peak d) (arrow a u)) :
    ClosesAt J p d B v n (arrow a u) := by
  intro w z w' same path yes no
  obtain ⟨left,right⟩ := (MatrixShortImmediate.indicated g hi two z low bound).2.mp no
  rcases (MatrixShortImmediate.indicated g hi two w low bound).1.mp yes with h|h
  · obtain ⟨y,next⟩ := same.step path
    exact f z w y same.reverse next left h
  exact r w z w' same path h right

theorem ClosesAt.bind (f : ClosesAt J p d B v n a)
    (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (two : le (num 2) (peak d))
    (leaves : Leaves L (slots p d) (atomAt L raw U d b) K (spanSize (S K)) d)
    (low : lt (quant i a) d) (bound : MatrixCheckedRank.CodeBound (peak d) (quant i a))
    (dec : Choice L (slots p d) K (peak d) (spanSize (S K)) B v a) :
    ClosesAt J p d B v (add (depth a) n) (quant i a) := by
  intro w z w' same path yes no
  have q := room hi
  obtain ⟨z₁,change,neg⟩ := (g.instanceAt z low (wideOf hi low)).mp no
  obtain ⟨w₁,change',both⟩ := same.install (varLow low) change
  obtain ⟨w₂,path',_⟩ := change'.lift path
  obtain ⟨o,y,reach,edge,result⟩ := dec n w₁ w₂ path'
  rcases result with pos|neg'
  · obtain ⟨r,joined,src⟩ := both.share q reach
    have child := subLow low
    exact f o r y joined edge pos
      (src.carry q (g _ child).2.1 (MatrixCheckedRank.fits (positive two) (subLow bound)).2 neg)
  have fresh : Independent L p d K (spanSize (S K)) B v i (quant i a) :=
    fun h => twinShadow g hi h
  have old := (MatrixShortSource.keepAt hi low fresh change').mp yes
  have pos := reach.carry q (g _ low).1.1 (MatrixCheckedRank.fits (positive two) bound).1 old
  have stay : Update (edit p d) i o o :=
    ⟨⟨rfl,rfl,(edit p d).refl i o.1.arg⟩,rfl⟩
  exact MatrixShortImmediate.noBoth g hi two leaves o low bound pos
    ((g.instanceAt o low (wideOf hi low)).mpr ⟨o,stay,neg'⟩)

def Tested (L : Series T h H l) (p : Env.Finite P b) (K B v d : M)
    (U : M → M → Prop) (n a : M) :=
  Contest L p K (peak d) B v d U n a (Rank.yes a) (Rank.no a)

theorem testedDef (c : Chain T h H l X) (p : Env.Finite P b) (K B v d : M)
    (g : Definable₂ U) : Definable₂ (Tested c.series p K B v d U) := by
  let Y := Contest c.series p K (peak d) B v d U
  have eq : Tested c.series p K B v d U = fun n a =>
      ∀ r s, Rank.Graph a r s → Y n a r s := by
    funext n a
    apply propext
    constructor
    · intro f i j q
      obtain ⟨rfl,rfl⟩ := Rank.unique (Rank.value a) q
      exact f
    exact fun f => f _ _ (Rank.value a)
  rw [eq]
  have f : Definable₄ Y := contestDef c p K (peak d) B v d g
  unfold Definable₂
  repeat' first
    | apply app₄ f
    | apply Rank.dpGraph
    | apply dp_all
    | apply dp_imp
    | apply dt_var

theorem tested (book : Book J U)
    (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (two : le (num 2) (peak d)) (low : lt a d)
    (bound : MatrixCheckedRank.CodeBound (peak d) a) :
    ClosesAt J p d B v n a ↔ Tested L p K B v d U n a := by
  have q := room hi
  have small := MatrixCheckedRank.fits (positive two) bound
  constructor
  · intro close x i r e f k ticket ok link same yes no
    obtain ⟨w,w',address,path⟩ := ticket.realize
    have cross := (book.cross (w := w) (k := k) address (by
      unfold Index
      rw [address.1]
      exact link) ok).mp same
    obtain ⟨age,t,row,col,y⟩ := address
    obtain ⟨ti,tr,te⟩ := addr_inj y
    subst i r e
    have valid : (slots p d).ok (w.1.col (num 0)) f := by
      rw [col]
      exact ok.2.2.2
    let z : Point L (slots p d) := ⟨w.1.col,w.1.time,f,w.1.bound,w.1.src,w.1.front,valid⟩
    rw [← age] at yes no link
    exact close w (z,w.2) w' ⟨rfl,rfl,rfl,k,link,cross⟩ path
      ((g.sameRow w low small q row col).1.mpr yes)
      ((g.sameRow (z,w.2) low small q row col).2.mpr no)
  intro code w z w' same path yes no
  obtain ⟨time,col,age,k,link,cross⟩ := same
  obtain ⟨x,m,address,ticket⟩ := Ticket.start path
  obtain ⟨rfl,t,row,c,rfl⟩ := address
  have dz : z.1.col = image T t (L.col z.1.time) := by rw [← time,← col,c]
  have ok := z.1.active (le_refl _) row dz
  have bad := (g.sameRow z low small q row dz).2.mp no
  rw [← time] at ok
  rw [← time,← age] at bad
  have co : AtRow w w.2.val (addr w.1.time t w.1.arg) := ⟨rfl,t,row,c,rfl⟩
  exact code _ _ _ _ _ _ ticket ok link ((book.cross co link ok).mpr cross)
    ((g.sameRow w low small q row c).1.mp yes) bad

#print axioms ClosesAt.bind
#print axioms testedDef
#print axioms tested
end LTF.RULES.MatrixShortCloses
