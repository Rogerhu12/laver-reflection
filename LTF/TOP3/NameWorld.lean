import LTF.TOP3.NameLogic
import LTF.TOP3.CommandForms

/-! Reading and changing internal assignments on a fixed trial. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}

abbrev World (L : Series T h H l) (p : lt (num 0) h) (d : M) :=
  Point L (domain T p d)

noncomputable abbrev frame (L : Series T h H l) (p : lt (num 0) h) (d : M) :=
  Point.frame L (domain T p d)

noncomputable abbrev signs (L : Series T h H l) (p : lt (num 0) h) (v : M) (f : lt d H) :=
  tests L (domain T p d) v f

def Load (w : World L p d) (i x : M) := Env.At d (cap T p) w.arg i x

variable {w z : World L p d}

theorem proper (w : World L p d) :
    Env.Good (slots T p) d (cap T p) (w.col (num 0)) w.arg := w.valid

theorem get (w : World L p d) (small : lt i d) : ∃ x, Load w i x :=
  (proper w).get small

theorem Load.ok (a : Load w i x) : Ok s (w.col (num 0)) x := (proper w).ok a

theorem Load.stable {n : M} (a : Load w i x) (e : (frame L p d).Step n w z) : Load z i x := by
  change Point.Step n w z at e
  unfold Load
  rw [e.2.1]
  exact a

theorem Load.alt (a : Load w i x) (e : (edits T p d).under k w z) (ne : i ≠ k) :
    Load z i x := (e.2.2 i ne x).mp a

theorem install (w : World L p d) (low : lt k d)
    (ok : Ok s (w.col (num 0)) y) :
    ∃ u : World L p d, (edits T p d).under k w u ∧ Load u k y := by
  obtain ⟨a,g,q,r⟩ := Env.install (finite T p) (proper w) low ok
  exact ⟨⟨w.col,w.time,a,w.bound,w.src,w.front,g⟩,⟨rfl,rfl,q⟩,r⟩

theorem later (e : (frame L p d).Step (num 1) w z) :
    le (S (w.col (num 0))) (z.col (num 0)) :=
  succ_le_of_lt ((Point.forward e zero_lt_one).before (zero_le _) (zero_le _))

theorem changes (L : Series T h H l) (p : lt (num 0) h) (d k : M) :
    Changes (Test.top (frame L p d)) ((edits T p d).under k) :=
  (edits T p d).changes L k

theorem lift {n : M} {u : World L p d} (e : (frame L p d).Step n w z)
    (a : (edits T p d).under k w u) :
    ∃ y, (frame L p d).Step n u y ∧ (edits T p d).under k z y :=
  (changes L p d k).lift e trivial a

theorem lhs {j : Nat} (k : M) (l : lt (LTF.H.pack j [i,k]) d) : lt i d :=
  lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) l

theorem rhs {j : Nat} (i : M) (l : lt (LTF.H.pack j [i,k]) d) : lt k d :=
  lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) l

#print axioms install
#print axioms lift
end LTF.TOP3.Command.Names
