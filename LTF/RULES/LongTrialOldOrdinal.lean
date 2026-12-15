import LTF.RULES.LongTrialOrdinal

/-! If an old name at u matches an ordinal at a strictly later
coordinate, the name is that ordinal. Even the last coordinate of
the table works. A bag already existed at u, so it cannot acquire
the new block-zero ordinal visible at the next coordinate. -/
namespace LTF.RULES.LongTrial.Guard
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord bag mem mem_ord mem_bag comparable)
open LTF.TOP3.Command.Names (Ok Depth Fits)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}

private theorem oldDef (g : Graded P raw rank m) (p : Env.Finite P b) (u v : M) :
    Definable (fun x => Depth u u x → ∀ i k, Ok s v (ord i k) →
      Full p raw v x (ord i k) → x = ord i k) := by
  unfold Definable Ok ord
  repeat' first
    | apply (fullDef g p).dp
    | apply app₂ (Names.depthDef v)
    | apply app₂ (Names.depthDef u)
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_lt
    | apply dp_eq
    | apply dt_pair
    | apply dt_mul
    | apply dt_const
    | apply dt_var

variable (G : Graded P raw rank m) (base : le h s)
include G base

theorem oldOrdinal (earlier : lt u v) (a : Depth u u x) (q : Ok s v (ord i k))
    (e : Full p raw v x (ord i k)) : x = ord i k := by
  suffices ∀ x, Depth u u x → ∀ i k, Ok s v (ord i k) →
      Full p raw v x (ord i k) → x = ord i k from this x a i k q e
  intro x
  apply strong_induction_on x (oldDef G p u v)
  intro x ih old i k ok eq
  have here : Ok s v x := ⟨ok.1,old.mono (le_of_lt earlier) (le_of_lt earlier)⟩
  rcases old.view with ⟨j,n,rfl,_⟩|⟨d,c,rfl,dep,norm,children⟩
  · exact ordinalRigid G base here ok eq
  have early (z : M) (f : bit c z) : Depth u u z :=
    (children z f).mono (le_refl _) (le_of_lt dep)
  have forward (z : M) (f : bit c z) : mem z (ord i k) := by
    have ze : Ok s v z :=
      ⟨ok.1,(early z f).mono (le_of_lt earlier) (le_of_lt earlier)⟩
    obtain ⟨y,member,matched⟩ :=
      (eq.now base).1 z ((G.base.entry here z).mpr ⟨ze,mem_bag.mpr f⟩)
    obtain ⟨oy,m⟩ := (G.base.entry ok y).mp member
    obtain ⟨b,l,rfl,_⟩ := mem_ord.mp m
    rw [ih z (Names.child f) (early z f) b l oy matched]
    exact m
  have backward (z : M) (oz : Ok s v z) (hit : mem z (ord i k)) : bit c z := by
    obtain ⟨y,member,matched⟩ :=
      (eq.now base).2 z ((G.base.entry ok z).mpr ⟨oz,hit⟩)
    have f := mem_bag.mp ((G.base.entry here y).mp member).2
    obtain ⟨b,l,rfl,_⟩ := mem_ord.mp hit
    rw [← ih y (Names.child f) (early y f) b l oz matched]
    exact f
  rcases zero_le i with pos|zero
  · have low := succ_le_of_lt earlier
    have fresh : Ok s v (ord (num 0) (Names.width u)) :=
      ⟨ok.1,(Names.newOrdinal u).mono low low⟩
    exact (Names.fresh u (early _ (backward _ fresh (comparable.mpr (.inl pos))))).elim
  have bounded : Names.Bounded v (ord i k) := by
    rcases Names.oldOrLarge ok.2 with small|⟨j,l,id,large⟩
    · exact small
    rw [← (H6.Names.ord_inj id).1,← zero] at large
    exact (lt_irrefl _ large).elim
  exfalso
  apply norm.1
  refine ⟨i,k,fun z => ?_⟩
  rw [← mem_ord]
  exact ⟨forward z,fun h => backward z ⟨ok.1,bounded z h⟩ h⟩

#print axioms oldOrdinal
end LTF.RULES.LongTrial.Guard
