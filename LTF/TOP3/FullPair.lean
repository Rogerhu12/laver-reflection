import LTF.TOP3.ActivationPair
import LTF.TOP3.FullApply
import LTF.TOP3.FullOr
import LTF.TOP3.NameDouble

/-! Choose a single pair at the old column. Both entries may
already be sets from any available layer. -/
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


abbrev CoupleAt (w : Assign c g p d) (x z y : M) :=
  Represents g p (w.col H) (couple (slots g p) (w.col H) x z) y

theorem makeCouple (w : Assign c g p d) (bound : le (num 2) H)
    (small : lt (S (w.col H)) s)
    (ox : (slots g p).ok (w.col (num 0)) x) (oz : (slots g p).ok (w.col (num 0)) z) :
    ∃ y, CoupleAt w x z y := by
  have l := w.front.mono (zero_le _) (le_refl _)
  have f := pairFamily (finite g p) (restrictedLocal g p)
    ((slots g p).extend ox l w.front.top) ((slots g p).extend oz l w.front.top)
  apply collectLow g f (twoSteps w.front bound) (le_trans w.front.start l) small
  rintro j t ⟨row,lim,eq⟩
  have low := lt_of_le_of_lt (T.act_mono l) lim
  rcases eq with rfl|rfl
  · exact (slots g p).valid ox row low
  exact (slots g p).valid oz row low

theorem readCouple (rep : CoupleAt w x z y)
    (track : Following w y k r u q) (n : M) :
    presentIn p raw (u.col (num 0)) n (P.push q y) ↔
      Full p raw (u.col (num 0)) n (P.push q x) ∨
      Full p raw (u.col (num 0)) n (P.push q z) := by
  have t := track.edge.src.top
  rw [rep.fullRead track.row track.fits (u.front.bound (zero_le _))]
  constructor
  · rintro ⟨a,⟨_,_,b⟩,eq⟩
    rcases b with rfl|rfl
    · exact .inl eq
    exact .inr eq
  intro eq
  rcases eq with eq|eq
  · exact ⟨_,⟨track.row,t,.inl rfl⟩,eq⟩
  exact ⟨_,⟨track.row,t,.inr rfl⟩,eq⟩

variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem coupleTest (low : lt (Names.pairBody i j k r) d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r) (jr : j ≠ r)
    (a : Env.At d b w.arg i x) (f : Env.At d b w.arg j z)
    (rep : CoupleAt w x z y) (orig : trackName w rep.1 k r u)
    (step : Point.Step (num 5) u o) :
    (verdict c g p v hi (Names.pairBody i j k r)).pos o := by
  apply logic.iffOrBy (D := trackName w rep.1 k r) low _ step orig
  rintro u ⟨q,track⟩
  have r₀ := iffLow low
  obtain ⟨n,h⟩ := Env.Good.get u.valid (Names.lhs (j := 1) k r₀.1)
  rw [(fullMem (w := u) tbl hi r₀.1 h track.value).1,
    fullEq (w := u) tbl hi (disjLow r₀.2).1 h (track.kept _ ik ir _ a),
    fullEq (w := u) tbl hi (disjLow r₀.2).2 h (track.kept _ jk jr _ f)]
  exact readCouple rep track n

#print axioms coupleTest
end LTF.TOP3.Command.Heredity.Expiry