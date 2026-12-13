import LTF.B.HeadModel

/-! Evaluate internal codes below a model bound. The two atomic
relations are empty and binding a name preserves the child's value.
Each induction step builds a new table with one more entry. -/
namespace LTF.LZ
open LTF.A.Model
open LTF.B.HeadCheck (one)

set_option maxRecDepth 4096

def two {M : Type} [Ops M] (k : Nat) (x y : M) :=
  pair (num k) (pair x (pair y (num 0)))

structure Eval {M : Type} [Ops M] (T : M → Prop) (q : M) : Prop where
  atom : ∀ (k : Nat), k < 2 → ∀ x y : M, lt (two k x y) q → ¬ T (two k x y)
  neg : ∀ x, lt (one 2 x) q → (T (one 2 x) ↔ ¬ T x)
  imp : ∀ x y, lt (two 3 x y) q → (T (two 3 x y) ↔ (T x → T y))
  all : ∀ i y, lt (two 4 i y) q → (T (two 4 i y) ↔ T y)

namespace Boolean
variable {M : Type} [Ops M]

private def rule (T : M → Prop) (c : M) : Prop :=
  (∃ x, c = one 2 x ∧ ¬ T x) ∨
  (∃ x y, c = two 3 x y ∧ (T x → T y)) ∨
  (∃ i y, c = two 4 i y ∧ T y)

private def filled (q : M) : Prop :=
  ∃ t : M, ∀ c, lt c q → (bit t c ↔ rule (bit t) c)

variable [IsPA M]

private theorem defRule (t : M) : Definable (rule (bit t)) := by
  change Definable (fun c => rule (bit t) c)
  unfold rule one two bit pair S
  definable

private theorem defFilled : Definable (filled (M := M)) := by
  change Definable (fun q : M => filled q)
  unfold filled rule one two bit pair S
  definable

theorem smallerOne (k : Nat) (x : M) : lt x (one k x) :=
  lt_trans (fst_lt_pair x (num 0)) (snd_lt_pair (num k) _)

theorem smallerLeft (k : Nat) (x y : M) : lt x (two k x y) :=
  lt_trans (fst_lt_pair x (pair y (num 0))) (snd_lt_pair (num k) _)

theorem smallerRight (k : Nat) (x y : M) : lt y (two k x y) :=
  lt_trans (fst_lt_pair y (num 0)) (lt_trans (snd_lt_pair x _) (snd_lt_pair (num k) _))

private theorem changeTable {T U : M → Prop} {c : M}
    (same : ∀ x, lt x c → (T x ↔ U x)) : rule T c → rule U c := by
  rintro (⟨x,rfl,h⟩ | ⟨x,y,rfl,h⟩ | ⟨i,y,rfl,h⟩)
  · exact .inl ⟨x,rfl,fun e => h ((same x (smallerOne 2 x)).mpr e)⟩
  · exact .inr (.inl ⟨x,y,rfl,fun e => (same y (smallerRight 3 x y)).mp
      (h ((same x (smallerLeft 3 x y)).mpr e))⟩)
  · exact .inr (.inr ⟨i,y,rfl,(same y (smallerRight 4 i y)).mp h⟩)

private theorem extend (q : M) (h : filled q) : filled (S q) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,_,hu⟩ := comprehension (defRule t) (S q)
  refine ⟨u,?_⟩
  intro c hc
  have same (x : M) (hx : lt x c) : bit t x ↔ bit u x := by
    have small := lt_of_lt_of_le hx (lt_succ.mp hc)
    exact (ht x small).trans (hu x (lt_trans hx hc)).symm
  exact (hu c hc).trans ⟨changeTable same,changeTable (fun x l => (same x l).symm)⟩

private theorem existsTable (q : M) : filled q := by
  apply induction_on q defFilled
  · exact ⟨num 0,fun c h => (not_lt_zero c h).elim⟩
  · exact extend

private theorem indexEq {i j : Nat} (e : (num i : M) = num j) : i = j := by
  apply Classical.byContradiction
  intro ne
  have h : (num i : M) ≠ num j :=
    sound (A.Outer.neNum (x := i) (y := j) ne) (M := M) Fin.elim0
  exact h e

private theorem tag {i j : Nat} {u v : M} (e : pair (num i) u = pair (num j) v) :
    i = j := indexEq (pair_inj e).1

private theorem fields {k : Nat} {a b x y : M} (e : two k a b = two k x y) :
    a = x ∧ b = y :=
  ⟨(pair_inj (pair_inj e).2).1,(pair_inj (pair_inj (pair_inj e).2).2).1⟩

private theorem laws {q : M} {T : M → Prop}
    (ok : ∀ c, lt c q → (T c ↔ rule T c)) : Eval T q := by
  constructor
  · intro k hk x y h t
    rcases (ok _ h).mp t with ⟨a,e,_⟩ | ⟨a,b,e,_⟩ | ⟨a,b,e,_⟩
    · have he := tag e
      omega
    · have he := tag e
      omega
    · have he := tag e
      omega
  · intro x h
    apply (ok _ h).trans
    constructor
    · rintro (⟨a,e,t⟩ | ⟨a,b,e,_⟩ | ⟨a,b,e,_⟩)
      · have he : x = a := (pair_inj (pair_inj e).2).1
        rw [he]
        exact t
      · exact absurd (tag e) (by decide)
      · exact absurd (tag e) (by decide)
    · exact fun t => .inl ⟨x,rfl,t⟩
  · intro x y h
    apply (ok _ h).trans
    constructor
    · rintro (⟨a,e,_⟩ | ⟨a,b,e,t⟩ | ⟨a,b,e,_⟩)
      · exact absurd (tag e) (by decide)
      · obtain ⟨rfl,rfl⟩ := fields e
        exact t
      · exact absurd (tag e) (by decide)
    · exact fun t => .inr (.inl ⟨x,y,rfl,t⟩)
  · intro i y h
    apply (ok _ h).trans
    constructor
    · rintro (⟨a,e,_⟩ | ⟨a,b,e,_⟩ | ⟨a,b,e,t⟩)
      · exact absurd (tag e) (by decide)
      · exact absurd (tag e) (by decide)
      · rw [(fields e).2]
        exact t
    · exact fun t => .inr (.inr ⟨i,y,rfl,t⟩)

end Boolean

theorem boolean {M : Type} [Ops M] [IsPA M] (q : M) :
    ∃ T : M → Prop, Definable T ∧ Eval T q := by
  obtain ⟨t,ht⟩ := Boolean.existsTable q
  refine ⟨bit t,?_,Boolean.laws ht⟩
  change Definable (fun j => bit t j)
  unfold bit pair S
  definable

#print axioms boolean
end LTF.LZ
