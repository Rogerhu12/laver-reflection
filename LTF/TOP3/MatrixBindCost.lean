import LTF.TOP3.MatrixShared

/-! A disagreement between two signs on related assignments
closes on an actual interval. Passing a universal binder costs
one formula choice, using the initial part of that interval. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' z' : StateAt L (slots p d) K j}


def ClosesAt (J : Scale L E A (S K)) (p : Env.Finite P b) (d B v n a : M) :=
  ∀ w z w' : StateAt L (slots p d) K (S (peak d)), Joint J p d (S (peak d)) w z →
    (Space L (slots p d) K (S (peak d))).Step n w w' →
    Positive B v a w → Negative B v a z → False

theorem ClosesAt.later (f : ClosesAt J p d B v n a) (l : le n m) :
    ClosesAt J p d B v m a := by
  intro w z w' t path yes no
  obtain ⟨u,k,_⟩ := Frame.cut path l
  exact f w z u t k yes no

theorem ClosesAt.flip (f : ClosesAt J p d B v n a)
    (g : Lines L (edit p d) (atomAt L raw U d b) K R B v d)
    (hi : le (add R (S (S (peak d)))) H) (l : lt (opposite a) d) :
    ClosesAt J p d B v n (opposite a) := by
  intro w z w' t path yes no
  obtain ⟨u,k⟩ := t.step path
  exact f z w u t.reverse k ((g.flipped z l (wideOf hi l)).2.mp no)
    ((g.flipped w l (wideOf hi l)).1.mp yes)

theorem ClosesAt.joined (f : ClosesAt J p d B v n a) (r : ClosesAt J p d B v n u)
    (g : Lines L (edit p d) (atomAt L raw U d b) K R B v d)
    (hi : le (add R (S (S (peak d)))) H) (l : lt (arrow a u) d) :
    ClosesAt J p d B v n (arrow a u) := by
  intro w z w' t path yes no
  obtain ⟨m₁,m₂⟩ := (g.indicated hi z l).2.mp no
  rcases (g.indicated hi w l).1.mp yes with h|h
  · obtain ⟨y,k⟩ := t.step path
    exact f z w y t.reverse k m₁ h
  exact r w z w' t path h m₂

theorem ClosesAt.bind (f : ClosesAt J p d B v n a)
    (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (leaves : Leaves L (slots p d) (atomAt L raw U d b) K (spanSize (S K)) d)
    (l : lt (quant i a) d)
    (dec : Choice L (slots p d) K (S (peak d)) (spanSize (S K)) B v a) :
    ClosesAt J p d B v (add (depth a) n) (quant i a) := by
  intro w z w' t path yes no
  have q := le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) (spanSize (S K))) hi
  obtain ⟨z₁,k,neg⟩ := (g.instanceAt z l (wideOf hi l)).mp no
  obtain ⟨w₁,k',both⟩ := t.install (varLow l) k
  obtain ⟨w₂,path',_⟩ := k'.lift path
  obtain ⟨o,y,reach,edge,h⟩ := dec n w₁ w₂ path'
  rcases h with h|h
  · obtain ⟨r,same,src⟩ := both.share q reach
    have l' := subLow l
    exact f o r y same edge h (src.carry q (g _ l').2.1 (Rank.fits l').2 neg)
  have eq : Independent L p d K (spanSize (S K)) B v i (quant i a) :=
    fun h => twinShadow g hi h
  have old := (keepAt hi l eq k').mp yes
  have pos := reach.carry q (g _ l).1.1 (Rank.fits l).1 old
  have stay : Update (edit p d) i o o :=
    ⟨⟨rfl,rfl,(edit p d).refl i o.1.arg⟩,rfl⟩
  exact g.noBoth hi leaves o l pos ((g.instanceAt o l (wideOf hi l)).mpr ⟨o,stay,h⟩)

#print axioms ClosesAt.joined
#print axioms ClosesAt.bind
end LTF.TOP3.Command.Age.Matrix