import LTF.TOP2.BranchBlock

/-!
# Replacing the second argument in an actual comparison

At depth n, all additional members of ω + a over ω + b,
where both offsets are at least n, can be matched by ω + j
for a comparison at j < n. The two discrepancy directions use
the same argument and its rejection on the guarded images.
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

variable (base : Original P raw rank) (p : lt (num 1) h)
include base p

private theorem changeMember (R : Rows P raw) (w : Constant L i Q)
    (lo : lt i n) (hi : le r H) (seen : Seen L r C) (o : P.ok (C (num 0)) x)
    (v : Fits (C (num 0)) a) (t : Fits (C (num 0)) b) (l : le n b) :
    (through R Q).holds (x,term a) C → (through R Q).holds (x,term b) C := by
  rintro ⟨z,m,eq⟩
  have f := seen.front hi
  obtain ⟨ok,hit⟩ := (base.entry (visible p f v) z).mp m
  obtain ⟨j,k,rfl,test⟩ := mem_ord.mp hit
  rcases test with small|⟨rfl,limit⟩
  · exact ⟨_,(base.entry (visible p f t) _).mpr ⟨ok,comparable.mpr (.inl small)⟩,eq⟩
  by_cases u : lt k b
  · exact ⟨_,(base.entry (visible p f t) _).mpr ⟨ok,comparable.mpr (.inr ⟨rfl,u⟩)⟩,eq⟩
  have q := lt_of_lt_of_le lo l
  have z : Fits (C (num 0)) i := fits_iff.mpr (lt_trans q (fits_iff.mp t))
  refine ⟨term i,(base.entry (visible p f t) _).mpr
    ⟨visible p f z,comparable.mpr (.inr ⟨rfl,q⟩)⟩,?_⟩
  exact (w hi seen o ok.2.ordBound.2 z
    (le_trans (le_of_lt q) (le_of_not_lt u)) (le_refl _)).mp eq

theorem Constant.edge (w : Constant L i Q) (R : Rows P raw) (lo : lt i n) :
    Constant L n (through R Q) := by
  intro C x a b hi seen o v t l k
  exact ⟨changeMember base p R w lo hi seen o v t k,
    changeMember base p R w lo hi seen o t v l⟩

theorem Constant.compare (w : Constant L n Q) : Constant L n (same Q) := by
  apply Constant.reject base p
  intro C x a b hi seen o v t l k
  have lt₀ := le_of_lt (lt_succ_self r)
  have pos {z} (q : P.ok (C (num 0)) z) :=
    w (le_trans lt₀ hi) (seen.cut hi lt₀) q v t l k
  have neg {z} (q : P.ok (C (num 0)) z) :=
    Constant.reject base p w hi seen q v t l k
  apply or_congr
  · constructor
    · rintro ⟨z,q,u,e⟩
      exact ⟨z,q,u,(neg q).mp e⟩
    rintro ⟨z,q,u,e⟩
    exact ⟨z,q,u,(neg q).mpr e⟩
  constructor
  · rintro ⟨z,q,u,e⟩
    exact ⟨z,q,(pos q).mp u,e⟩
  rintro ⟨z,q,u,e⟩
  exact ⟨z,q,(pos q).mpr u,e⟩

theorem nextLevel (J : Scale L R A N) (lo : le n N)
    (prior : ∀ i, lt i n → Constant L i (J.level i)) :
    Constant L n (J.level n) := by
  intro C x a b hi seen o v t l k
  have f := seen.front hi
  have ok := (base.first.mpr (visible p f v)).1
  have ok' := (base.first.mpr (visible p f t)).1
  rw [J.law lo seen o ok,J.law lo seen o ok']
  apply and_congr (initial base p L A n J.start (seen.cut hi (spanStart _)) o v t l k)
  have part (i : M) (q : lt i n) :=
    Constant.compare base p (Constant.edge base p (prior i q) R q)
      (le_trans (spanStep q) hi) (seen.cut hi (spanStep q)) o v t l k
  exact ⟨fun e i q => (part i q).mp (e i q), fun e i q => (part i q).mpr (e i q)⟩

#print axioms Constant.edge
#print axioms nextLevel
end LTF.TOP3.Command.Relative.Block
