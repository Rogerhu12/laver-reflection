import LTF.TOP2.BranchHorizonSeed

/-!
# Restriction and substitution on the cumulative ladder

The two-step argument is uniform over all observations and all
indices. In particular it has no rank bound on the middle term.
-/
namespace LTF.TOP3.Command.Relative.Horizon
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {F : Seed L P} {X : M}

namespace Ladder
variable (J : Ladder L R F m)

abbrev mem (J : Ladder L R F m) (i : M) := through R (J.level i)

theorem low (J : Ladder L R F m) (h : le i m) : le (spanSize i) H :=
  le_trans (spanLe h) (le_of_lt J.high)

theorem start (J : Ladder L R F m) : le (S (num 0)) H :=
  le_trans (spanStart _) (le_of_lt J.high)

theorem refl (J : Ladder L R F m) (q : le i m)
    (f : Seen L (spanSize i) C) (a : P.ok (C (num 0)) x) :
    (J.level i).holds (x,x) C := by
  have g := f.front (J.low q)
  exact (J.law q f a a).mpr
    ⟨F.refl g a,fun k h => sameRefl (J.mem k) (g.cut (spanStep h)) a⟩

theorem symm (J : Ladder L R F m) (q : le i m)
    (f : Seen L (spanSize i) C) (a : P.ok (C (num 0)) x)
    (b : P.ok (C (num 0)) y) (p : (J.level i).holds (x,y) C) :
    (J.level i).holds (y,x) C := by
  obtain ⟨r,t⟩ := (J.law q f a b).mp p
  exact (J.law q f b a).mpr ⟨F.symm r,fun k h => sameSymm (J.mem k) (t k h)⟩

theorem restrict (J : Ladder L R F m) (q : le i m) (l : le k i)
    (f : Seen L (spanSize i) C) (a : P.ok (C (num 0)) x)
    (b : P.ok (C (num 0)) y) (p : (J.level i).holds (x,y) C) :
    (J.level k).holds (x,y) C := by
  obtain ⟨r,t⟩ := (J.law q f a b).mp p
  exact (J.law (le_trans l q) (f.cut (J.low q) (spanLe l)) a b).mpr
    ⟨F.restrict l r,fun j h => t j (lt_of_lt_of_le h l)⟩

def Readable (J : Ladder L R F m) :=
  ∃ U : M → M → Prop, Definable₂ U ∧ ∀ {i a j x y}, le i m →
    Active L P (spanSize i) a j x → Active L P (spanSize i) a j y →
    (U i (addr a j (pair x y)) ↔ (J.level i).holds (x,y) (image T j (L.col a)))

theorem after (J : Ladder L R F m) (q : le i m) (e : Trace L (S (S n)) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) z) (p : (J.level i).holds (x,y) C)
    (r : (J.level i).holds (y,z) C) : (J.level i).holds (x,z) D := by
  have f := e.starts (J.low q)
  obtain ⟨p₀,t⟩ := (J.law q f a b).mp p
  obtain ⟨r₀,u⟩ := (J.law q f b c).mp r
  refine (J.law q (e.ends (J.low q)) (e.keep a) (e.keep c)).mpr
    ⟨F.after (J.low q) e a b c p₀ r₀,?_⟩
  intro k hk
  exact sameAfter (A := J.mem k) e (le_trans (spanStep hk) (J.low q)) a b c (t k hk) (u k hk)

theorem forbid (J : Ladder L R F m) (q : le i m) :
    le (S (spanSize i)) H :=
  succ_le_of_lt (lt_of_le_of_lt (spanLe q) J.high)

theorem trans (J : Ladder L R F m) (q : le i m) (e : Trace L (S (S n)) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) z) (p : (J.level i).holds (x,y) C)
    (r : (J.level i).holds (y,z) C) (d : (J.level i).deny.holds (x,z) C) : False :=
  (J.level i).clash (x := (x,z)) (e.stop.cut (J.forbid q)) ⟨e.keep a,e.keep c⟩
    (J.after q e a b c p r) (e.retain (A := (J.level i).deny) (J.forbid q) a c d)

theorem leftArg (J : Ladder L R F m) (q : le i m) (e : Trace L (S (S n)) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) z) (p : (J.level i).holds (x,y) C)
    (r : (J.mem i).holds (y,z) C) (d : (J.mem i).deny.holds (x,z) C) : False := by
  obtain ⟨v,t,k⟩ := r
  exact J.trans q e a b (R.member c t) p k (excludes R (J.level i) (e.start.cut (J.forbid q)) c t d)

theorem restrictMem (J : Ladder L R F m) (q : le i m) (l : le k i)
    (f : Seen L (spanSize i) C) (a : P.ok (C (num 0)) x)
    (b : P.ok (C (num 0)) y) (p : (J.mem i).holds (x,y) C) :
    (J.mem k).holds (x,y) C := by
  obtain ⟨v,t,r⟩ := p
  exact ⟨v,t,J.restrict q l f a (R.member b t) r⟩

theorem hit (J : Ladder L R F m) (q : le i m) (f : Seen L (spanSize i) C)
    (b : P.ok (C (num 0)) y) (t : raw (C (num 0)) x y) :
    (J.mem i).holds (x,y) C :=
  ⟨x,t,J.refl q f (R.member b t)⟩

theorem rightArg (J : Ladder L R F m) (q : le i m) (l : lt k i)
    (e : Trace L (S n) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) z) (p : (J.level i).holds (y,z) C)
    (r : (J.mem k).holds (x,y) C) :
    ∃ j G, Row T h j ∧ Trace L n (image T j C) G ∧
      (J.mem k).holds (P.push j x,P.push j z) (image T j C) :=
  LTF.TOP3.Command.Relative.align (A := J.mem k) e (le_trans (spanStep l) (J.low q)) b c a
    (((J.law q (e.starts (J.low q)) b c).mp p).2 k l) r

#print axioms leftArg
#print axioms rightArg
#print axioms restrictMem
end Ladder
end LTF.TOP3.Command.Relative.Horizon

