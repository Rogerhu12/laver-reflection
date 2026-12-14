import LTF.TOP3.LookBuild
import LTF.TOP3.RelativeAgreement

/-!
# The first infinite block at the actual finite observation indices

All ordinals ω + a have every chain length that fits the local width.
Every allowed row fixes them when the protected prefix includes 1.
The test also allows arbitrary third names. Both assertions matter
because the membership comparison uses a moving witness.
-/
namespace LTF.TOP3.Command.Relative.Block
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Original)
open Names (Ok Fits fits_iff ordFits)
open LTF.H6.Names (ord comparable mem_ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l j i n N m r u a b x y z X : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C : M → M}
  {raw : M → M → M → Prop} {rank : M → M} {R : Rows P raw}
  {A : Look P raw} {Q : Relation P r}

def term (a : M) := ord (num 1) a

theorem visible (p : lt (num 1) h) (f : Front s h r C)
    (v : Fits (C (num 0)) a) : Ok s (C (num 0)) (term a) :=
  ⟨f.bound (zero_le _),ordFits _ (lt_of_lt_of_le p f.start) v⟩

def Constant (L : Series T h H l) (n : M) (Q : Relation P r) :=
  ∀ ⦃C x a b⦄, le r H → Seen L r C → P.ok (C (num 0)) x →
    Fits (C (num 0)) a → Fits (C (num 0)) b → le n a → le n b →
      (Q.holds (x,term a) C ↔ Q.holds (x,term b) C)

variable (base : Original P raw rank) (p : lt (num 1) h)
include base p

theorem fixed (f : Front s h r C) (v : Fits (C (num 0)) a)
    (w : Row T h j) (t : lt (T.action j (C (num 0))) s) :
    P.push j (term a) = term a := by
  have d := lt_trans (lt_of_lt_of_le p f.start) (f.bound (zero_le _))
  rw [base.step (visible p f v) w t]
  exact Names.push_eq (Names.ordMove ((T.graph w.small _ _).mpr ⟨d,d,w.fix _ p⟩) a)

theorem lengths (A : Look P raw) (f : Front s h r C)
    (v : Fits (C (num 0)) a) (q : Fits (C (num 0)) n) :
    A.test (C (num 0)) (term a) n := by
  have o := visible p f v
  have active := (base.first.mpr o).1
  rcases zero_or_succ n with rfl|⟨k,rfl⟩
  · exact A.zero active
  have sm : Fits (C (num 0)) k := fits_iff.mpr (lt_trans (lt_succ_self _) (fits_iff.mp q))
  have w : Ok s (C (num 0)) (Names.beta k) :=
    ⟨o.1,ordFits _ (lt_trans zero_lt_one o.2.ordBound.1) sm⟩
  exact (A.step active).mpr ⟨_,(base.entry o _).mpr ⟨w,comparable.mpr (.inl zero_lt_one)⟩,
    (A.betaTest base w _).mpr (le_refl _)⟩

theorem Constant.reject (w : Constant L n Q) : Constant L n Q.deny := by
  intro C x a b hi seen o v t l k
  have cut := le_of_lt (lt_succ_self r)
  have f := seen.front hi
  have eq (j : M) (row : Row T h j) (lim : lt (T.action j (C (S r))) s) :
      Q.holds (P.push j x,P.push j (term a)) (image T j C) ↔
      Q.holds (P.push j x,P.push j (term b)) (image T j C) := by
    have sm := (f.map lim).bound (zero_le _)
    have up := T.act_ge (le_of_lt (f.bound (zero_le _))) j
    rw [fixed base p f v row sm, fixed base p f t row sm]
    exact w (le_trans cut hi) ((seen.map row lim).cut hi cut)
      (P.valid o row sm) (v.mono up) (t.mono up) l k
  exact ⟨fun z j row lim hit => z j row lim ((eq j row lim).mpr hit),
    fun z j row lim hit => z j row lim ((eq j row lim).mp hit)⟩

theorem initial (L : Series T h H l) (A : Look P raw) (n : M) :
    Constant L n A.initial := by
  apply Constant.reject base p
  intro C x a b hi seen o v t l k
  have f := seen.front hi
  have possible {a : M} (u : Fits (C (num 0)) a) :
      ¬ A.gap (C (num 0)) x (term a) := by
    rintro ⟨m,q,_,bad⟩
    exact A.noHit (base.first.mpr (visible p f u)).1 (f.bound (zero_le _)) f.start bad
      (lengths base p A f u q)
  have swap {a b : M} (u : Fits (C (num 0)) b) :
      A.gap (C (num 0)) (term a) x → A.gap (C (num 0)) (term b) x := by
    rintro ⟨m,q,_,bad⟩
    exact ⟨m,q,lengths base p A f u q,bad⟩
  exact or_congr (iff_of_false (possible v) (possible t)) ⟨swap t,swap v⟩

#print axioms lengths
#print axioms initial
end LTF.TOP3.Command.Relative.Block
