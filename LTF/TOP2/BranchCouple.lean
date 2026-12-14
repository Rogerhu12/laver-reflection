import LTF.TOP2.BranchGuard
import LTF.TOP3.FullPair
import LTF.TOP3.ExpiryAt

/-!
# Reading a doubleton from the dynamic comparison table

At the common index the stored family gives the disjunction of
two comparisons. Its positive sign rules out a negative equality by
the first guard. In the reverse direction an equality at the next
index restricts to a comparison at the common index.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Graded couple pairFamily Following trackName enter)
open Heredity.Expiry (Tri slots finite restrictedLocal CoupleAt makeCouple)
open Relative (Look Scale spanSize)
open Names (holds pairBody pairCode)
open Syntax (peak)
open Env (At)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k r x y z q n v l H X K B d : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b} {c : Chain T h H l X}
  {A : Look (slots g p) raw} {R : Rows (slots g p) raw}
  {J : Scale c.series R A (S K)} {U : M → M → Prop}
  {w u o : StateAt c.series (Env.slots (finite g p) d) K (S (peak d))}

private theorem readTwo {a : M} (rep : CoupleAt w.1 x y z)
    (path : Following w.1 z k r u.1 q)
    (left : (slots g p).ok (w.1.col (num 0)) x)
    (right : (slots g p).ok (w.1.col (num 0)) y)
    (ok : (slots g p).ok (u.1.col (num 0)) a) (code : J.Readable) (low : le n (S K)) :
    (J.mem n).holds (a,P.push q z) u.1.col ↔
      (J.level n).holds (a,P.push q x) u.1.col ∨
      (J.level n).holds (a,P.push q y) u.1.col := by
  have v := w.1.front.mono (zero_le _) (le_refl _)
  have family := pairFamily (finite g p) (restrictedLocal g p)
    ((slots g p).extend left v w.1.front.top) ((slots g p).extend right v w.1.front.top)
  rw [rep.read (c := c) (J := J) code low (sight (w := u) (J.low low)) path.row path.fits
    (fun _ _ h => (family.small h).2.2) ok]
  constructor
  · rintro ⟨b,⟨_,_,e⟩,yes⟩
    rcases e with rfl|rfl
    · exact .inl yes
    exact .inr yes
  rintro (yes|yes)
  · exact ⟨_,⟨path.row,path.edge.src.top,.inl rfl⟩,yes⟩
  exact ⟨_,⟨path.row,path.edge.src.top,.inr rfl⟩,yes⟩

variable (bk : Book J U)
  (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include bk f hi

theorem Book.pairAgainst (lo : lt (pairBody i j k r) d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r) (jr : j ≠ r)
    (a : At d b w.1.arg i x) (e : At d b w.1.arg j y)
    (rep : CoupleAt w.1 x y z) (path : Following w.1 z k r u.1 q)
    (step : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (S n) u o)
    (bad : Negative B v (pairBody i j k r) u) : False := by
  obtain ⟨τ,view,room⟩ := margin (d := d) step
  have low := Scale.under τ.base
  have pos := Scale.incLe τ.base.property
  have l := iffLow lo
  have p₁ := (disjLow l.2).1
  have p₂ := (disjLow l.2).2
  have good : Env.Good (slots g p) d b (u.1.col (num 0)) u.1.arg := u.1.valid
  obtain ⟨w₀,h₀⟩ := good.get (namesLow p₁).1
  have h₁ := path.kept i ik ir x a
  have h₂ := path.kept j jk jr y e
  have code : J.Readable := by
    refine ⟨U,bk.dp,?_⟩
    intro i a j x y lo ax ay
    exact bk.read i lo ax ay
  have test := readTwo (c := c) (J := J) (w := w) (u := u) rep path
    (Env.Good.ok w.1.valid a) (Env.Good.ok w.1.valid e) (good.ok h₀) code low
  have pair := (bk.memHere (w := u) f l.1 view.index h₀ path.value).trans test
  have either := f.disjunction hi u l.2
  rcases f.failedIff hi u lo bad with ⟨yes,no⟩|⟨yes,no⟩
  · have deny := either.2.mp no
    rcases pair.mp yes with m|m
    · exact bk.guardEq (w := u) f p₁ view room h₀ h₁ m deny.1
    exact bk.guardEq (w := u) f p₂ view room h₀ h₂ m deny.2
  refine f.noBoth hi (bk.leaves (finite g p) d) u l.1 ?_ no
  apply pair.mpr
  have lower {t} (ot : (slots g p).ok (u.1.col (num 0)) t)
      (v : (J.level (S τ.base.val)).holds (w₀,t) u.1.col) :=
    J.restrict pos (le_of_lt (lt_succ_self _)) (sight (w := u) (J.low pos))
      (good.ok h₀) ot v
  rcases either.1.mp yes with m|m
  · exact .inl (lower (good.ok h₁) ((bk.eqHere (w := u) f p₁ view.index h₀ h₁).mp m))
  exact .inr (lower (good.ok h₂) ((bk.eqHere (w := u) f p₂ view.index h₀ h₂).mp m))

#print axioms Book.pairAgainst
end LTF.TOP3.Command.Age.Matrix