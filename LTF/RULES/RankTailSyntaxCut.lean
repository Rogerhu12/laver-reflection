import LTF.RULES.RankTailAtomicPrefix

/-! A fixed syntactic bound for genuine strict-tail masks.
Atomic sources are retained at every code. Universal sources above
the chosen bound are removed; each retained universal reads only
smaller source codes in its actual local body table. -/
namespace LTF.RULES.RankTail.SyntaxCut
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s u v a d bound c e r k t : M} {P : Prop}

/-- Keep all atoms, so later atomic-prefix preparation remains possible. -/
def Keep (bound c : M) := AtomicPrefix.Atomic c ∨ lt c bound

def Cut (p bound out : M) :=
  ∀ c e, mark out c e ↔ mark p c e ∧ Keep bound c

def Bounded (bound p s : M) :=
  ∀ c e, mark p c e ∨ mark s c e → Keep bound c

theorem keepDefined (bound : M) : Definable (Keep bound) := by
  unfold Definable Keep
  exact dp_or (app₁ AtomicPrefix.atomicDefined (dt_var 0))
    (dp_lt (dt_var 0) (dt_const bound))

theorem boundedDefined (bound : M) : Definable₂ (Bounded bound) := by
  unfold Definable₂ Bounded
  apply dp_all
  apply dp_all
  exact dp_imp
    (dp_or (dp_mark (dt_var 2) (dt_var 1) (dt_var 0))
      (dp_mark (dt_var 3) (dt_var 1) (dt_var 0)))
    (app₁ (keepDefined bound) (dt_var 1))

theorem Keep.universal {i body : M}
    (selected : Keep bound (atom 4 i body)) :
    lt (atom 4 i body) bound := by
  rcases selected with ⟨x,y,equal | equal⟩ | small
  · have impossible : (4 : Nat) = 0 := num_inj.mp (pair_inj equal).1
    cases impossible
  · have impossible : (4 : Nat) = 1 := num_inj.mp (pair_inj equal).1
    cases impossible
  · exact small

/-- The result is an actual internal bit code, bounded using the
original support code. No bound on its assignment entries is imposed. -/
theorem clip (p bound : M) :
    ∃ out, lt out (pow (num 2) p) ∧ Cut p bound out := by
  let Q := fun index : M =>
    ∃ c e, index = pair c e ∧ mark p c e ∧ Keep bound c
  have defined : Definable Q := by
    unfold Definable Q
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_and (dp_mark (dt_const p) (dt_var 1) (dt_var 0))
        (app₁ (keepDefined bound) (dt_var 1)))
  obtain ⟨out,small,matching⟩ := Coded.boundedCode defined p (by
    rintro index ⟨c,e,rfl,hit,_⟩
    exact Names.bit_lt hit)
  refine ⟨out,small,?_⟩
  intro c e
  change bit out (pair c e) ↔ _
  rw [matching]
  constructor
  · rintro ⟨a,d,equal,hit,selected⟩
    obtain ⟨rfl,rfl⟩ := pair_inj equal
    exact ⟨hit,selected⟩
  · rintro ⟨hit,selected⟩
    exact ⟨c,e,rfl,hit,selected⟩

theorem Cut.forget (part : Cut p bound u) (hit : mark u c e) : mark p c e :=
  ((part c e).mp hit).1

theorem Cut.keeps (part : Cut p bound u)
    (selected : Keep bound c) (hit : mark p c e) : mark u c e :=
  (part c e).mpr ⟨hit,selected⟩

theorem Cut.member (part : Cut p bound u) (hit : mark u c e) : Keep bound c :=
  ((part c e).mp hit).2

theorem Cut.atomic (part : Cut p bound u) (shape : AtomicPrefix.Atomic c) :
    mark u c e ↔ mark p c e :=
  ⟨part.forget,part.keeps (.inl shape)⟩

theorem Cut.below (part : Cut p bound u) (small : lt c bound) :
    mark u c e ↔ mark p c e :=
  ⟨part.forget,part.keeps (.inr small)⟩

/-- Every point in a pre-existing window below the syntax bound is
retained, including its exact sign in both finite projections. -/
theorem Cut.pointAgreement {window : M} (part : Cut p bound u)
    (room : le window bound) (point : lt (pair c e) window) :
    mark u c e ↔ mark p c e :=
  part.below (lt_of_lt_of_le (lt_trans (fst_lt_pair c e) point) room)

theorem includes (left : Cut p bound u) (right : Cut s bound v) :
    Free.Includes u v p s :=
  ⟨fun _ _ hit => left.forget hit,fun _ _ hit => right.forget hit⟩

theorem bounded (left : Cut p bound u) (right : Cut s bound v) :
    Bounded bound u v :=
  fun _ _ hit => hit.elim left.member right.member

/-- The two exact filters commute; no uniqueness of their codes is used. -/
theorem Cut.rank {old new : M} (part : Cut p bound u)
    (before : RankSlice.Slice p r old) (after : RankSlice.Slice u r new) :
    Cut old bound new := by
  intro c e
  rw [after,part,before]
  constructor
  · rintro ⟨⟨hit,selected⟩,member⟩
    exact ⟨⟨hit,member⟩,selected⟩
  · rintro ⟨⟨hit,member⟩,selected⟩
    exact ⟨⟨hit,selected⟩,member⟩

/-- At a raw cutoff below the fixed syntactic bound, every original
source assertion is still present in the same table. -/
theorem restoreFamily (left : Cut p bound u) (right : Cut s bound v)
    (room : le k bound) (table : CheckedTables.Family u v e k t) :
    CheckedTables.Family p s e k t := by
  refine ⟨⟨table.1.1,?_⟩,table.2⟩
  intro q small
  have selected : Keep bound q := .inr (lt_of_lt_of_le small room)
  exact ⟨fun hit => (table.1.2 q small).1 (left.keeps selected hit),
    fun hit => (table.1.2 q small).2 (right.keeps selected hit)⟩

theorem localForces (left : Cut p bound u) (right : Cut s bound v)
    (room : le (S c) bound) (forced : LocalForces p s c e P) :
    LocalForces u v c e P :=
  fun t table => forced t (restoreFamily left right room table)

theorem tail (left : Cut p bound u) (right : Cut s bound v)
    (room : le (S c) bound) (forced : TailForces p s r c e P) :
    TailForces u v r c e P := by
  obtain ⟨a,d,oldLeft,oldRight,body⟩ := forced
  obtain ⟨a',newLeft⟩ := RankSlice.clip u r
  obtain ⟨d',newRight⟩ := RankSlice.clip v r
  exact ⟨a',d',newLeft,newRight,
    localForces (left.rank oldLeft newLeft) (right.rank oldRight newRight) room body⟩

/-- Unlike a point-window projection, this is itself a genuine Mask.
Both quantifier signs keep their actual selector and least-update data. -/
theorem mask (source : Mask h b p s)
    (left : Cut p bound u) (right : Cut s bound v) : Mask h b u v := by
  intro c e hit
  have selected : Keep bound c := hit.elim left.member right.member
  obtain ⟨formed,leaf,atoms,bind⟩ :=
    source c e (hit.imp left.forget right.forget)
  refine ⟨formed,leaf,?_,?_⟩
  · intro i j x y hx hy
    have old := atoms i j x y hx hy
    exact ⟨fun equal => ⟨fun yes => (old.1 equal).1 (left.forget yes),
        fun no => (old.1 equal).2 (right.forget no)⟩,
      fun equal => ⟨fun yes => (old.2 equal).1 (left.forget yes),
        fun no => (old.2 equal).2 (right.forget no)⟩⟩
  · intro i body degree equal rank
    have rootSmall : lt (atom 4 i body) bound :=
      Keep.universal (equal ▸ selected)
    have room : le (S body) bound :=
      succ_le_of_lt (lt_trans (Choice.rightSmall 4 i body) rootSmall)
    constructor
    · intro yes x allowed domain
      obtain ⟨updated,next,forced⟩ :=
        (bind i body degree equal rank).1 (left.forget yes) x allowed domain
      exact ⟨updated,next,tail left right room forced⟩
    · intro no
      obtain ⟨x,domain,allowed,updated,next,forced⟩ :=
        (bind i body degree equal rank).2 (right.forget no)
      exact ⟨x,domain,allowed,updated,next,tail left right room forced⟩

theorem Bounded.universal {i body : M} (source : Bounded bound p s)
    (hit : mark p (atom 4 i body) e ∨ mark s (atom 4 i body) e) :
    lt (atom 4 i body) bound :=
  (source _ e hit).universal

theorem Bounded.variables {i body : M} (source : Bounded bound p s)
    (hit : mark p (atom 4 i body) e ∨ mark s (atom 4 i body) e) :
    lt i bound ∧ lt body bound :=
  ⟨lt_trans (Choice.leftSmall 4 i body) (source.universal hit),
    lt_trans (Choice.rightSmall 4 i body) (source.universal hit)⟩

theorem seedBound (p s : M) : Bounded (S (add p s)) p s := by
  intro c e hit
  apply Or.inr
  have small : lt (pair c e) (add p s) := hit.elim
    (fun yes => lt_of_lt_of_le (Names.bit_lt yes) (le_add_right p s))
    (fun no => lt_of_lt_of_le (Names.bit_lt no) (le_add_left p s))
  exact lt_trans (lt_trans (fst_lt_pair c e) small) (lt_succ_self _)

theorem preservesSeed {seedP seedS : M}
    (seed : Bounded bound seedP seedS)
    (keep : Free.Includes seedP seedS p s)
    (left : Cut p bound u) (right : Cut s bound v) :
    Free.Includes seedP seedS u v :=
  ⟨fun c e hit => left.keeps (seed c e (.inl hit)) (keep.1 c e hit),
    fun c e hit => right.keeps (seed c e (.inr hit)) (keep.2 c e hit)⟩

/-- The bound is fixed from the seed, before the challenge and the
responding Mask are chosen. The resulting positive and negative
supports may still change with the challenge. -/
theorem liveExtension (source : Live h p s) (seed : Bounded bound p s) (b : M) :
    ∃ u v, Mask h b u v ∧ Free.Includes p s u v ∧ Bounded bound u v := by
  obtain ⟨a,d,response,keep⟩ := source b
  obtain ⟨u,_,left⟩ := clip a bound
  obtain ⟨v,_,right⟩ := clip d bound
  exact ⟨u,v,mask response left right,preservesSeed seed keep left right,
    bounded left right⟩

theorem fixedExtension (source : Live h p s) (b : M) :
    ∃ u v, Mask h b u v ∧ Free.Includes p s u v ∧
      Bounded (S (add p s)) u v :=
  liveExtension source (seedBound p s) b

theorem rankedExtension (source : RankedLive h r p s)
    (seed : Bounded bound p s) (b : M) :
    ∃ u v, Mask h b u v ∧ Free.Includes p s u v ∧
      RankPersistent.Closed r u v ∧ Bounded bound u v := by
  obtain ⟨a,d,response,keep,closed⟩ := source b
  obtain ⟨u,_,left⟩ := clip a bound
  obtain ⟨v,_,right⟩ := clip d bound
  exact ⟨u,v,mask response left right,preservesSeed seed keep left right,
    fun c e hit => closed c e (hit.imp left.forget right.forget),
    bounded left right⟩

/-- An existing complete atomic prefix survives the same genuine
Mask pruning, even when its atomic codes exceed the syntax bound. -/
theorem covers {queryCut : M} (old : AtomicPrefix.Covers queryCut p s)
    (left : Cut p bound u) (right : Cut s bound v) :
    AtomicPrefix.Covers queryCut u v := by
  intro c e small shape
  have asserted := old c e small shape
  exact ⟨fun yes => left.keeps (.inl shape) (asserted.1 yes),
    fun no => right.keeps (.inl shape) (asserted.2 no)⟩

#print axioms clip
#print axioms mask
#print axioms fixedExtension
#print axioms rankedExtension
end LTF.RULES.RankTail.SyntaxCut
