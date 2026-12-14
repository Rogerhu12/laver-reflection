import LTF.RULES.RankTailReachPath
import LTF.RULES.RankTailLocality
import LTF.RULES.RankTailSyntaxCut

/-! Prune a genuine Mask to the internally finite dependency closure.
Atoms remain untouched. Every retained universal keeps all assertions
at each permitted actual body query, with its exact strict rank filter. -/
namespace LTF.RULES.RankTail.Dependency
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s seed reached u v c e r : M}

def Keep (reached c e : M) :=
  AtomicPrefix.Atomic c ∨ bit reached (pair c e)

def Cut (p reached out : M) :=
  ∀ c e, mark out c e ↔ mark p c e ∧ Keep reached c e

def Roots (seedP seedS seed : M) :=
  ∀ c e, mark seed c e ↔ mark seedP c e ∨ mark seedS c e

def Pruned (h b p s seedP seedS outP outS : M) :=
  ∃ seed reached, Roots seedP seedS seed ∧ Codes h b p s seed reached ∧
    Cut p reached outP ∧ Cut s reached outS

theorem keepDefined (reached : M) : Definable₂ (Keep reached) := by
  unfold Definable₂ Keep
  exact dp_or (app₁ AtomicPrefix.atomicDefined (dt_var 0))
    (dp_bit (dt_const reached) (dt_pair (dt_var 0) (dt_var 1)))

theorem Keep.universal {i body : M}
    (selected : Keep reached (atom 4 i body) e) :
    bit reached (pair (atom 4 i body) e) := by
  rcases selected with ⟨x,y,equal | equal⟩ | hit
  · have impossible : (4 : Nat) = 0 := num_inj.mp (pair_inj equal).1
    cases impossible
  · have impossible : (4 : Nat) = 1 := num_inj.mp (pair_inj equal).1
    cases impossible
  · exact hit

theorem clip (p reached : M) :
    ∃ out, lt out (pow (num 2) p) ∧ Cut p reached out := by
  let Q := fun point : M =>
    ∃ c e, point = pair c e ∧ mark p c e ∧ Keep reached c e
  have defined : Definable Q := by
    unfold Definable Q
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_and (dp_mark (dt_const p) (dt_var 1) (dt_var 0))
        (app₂ (keepDefined reached) (dt_var 1) (dt_var 0)))
  obtain ⟨out,small,matching⟩ := Coded.boundedCode defined p (by
    rintro point ⟨c,e,rfl,hit,_⟩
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

theorem Cut.forget (part : Cut p reached u) (hit : mark u c e) : mark p c e :=
  ((part c e).mp hit).1

theorem Cut.keeps (part : Cut p reached u)
    (selected : Keep reached c e) (hit : mark p c e) : mark u c e :=
  (part c e).mpr ⟨hit,selected⟩

theorem Cut.member (part : Cut p reached u) (hit : mark u c e) :
    Keep reached c e := ((part c e).mp hit).2

theorem Cut.atomic (part : Cut p reached u) (shape : AtomicPrefix.Atomic c) :
    mark u c e ↔ mark p c e :=
  ⟨part.forget,part.keeps (.inl shape)⟩

theorem includes (left : Cut p reached u) (right : Cut s reached v) :
    Free.Includes u v p s :=
  ⟨fun _ _ hit => left.forget hit,fun _ _ hit => right.forget hit⟩

/-- Actual permitted updates, not guessed uses of a particular proof,
supply the whole low-code sign set required by the body's local table. -/
theorem mask (source : Mask h b p s) (code : Codes h b p s seed reached)
    (left : Cut p reached u) (right : Cut s reached v) : Mask h b u v := by
  intro c e hit
  have selected : Keep reached c e := hit.elim left.member right.member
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
    have root : bit reached (pair (atom 4 i body) e) :=
      Keep.universal (equal ▸ selected)
    have rootRank : KeyDegree.Degree (atom 4 i body) degree := equal ▸ rank
    constructor
    · intro yes x allowed domain
      have oldYes : mark p c e := left.forget yes
      obtain ⟨updated,next,forced⟩ :=
        (bind i body degree equal rank).1 oldYes x allowed domain
      refine ⟨updated,next,Locality.tailForces forced ?_⟩
      intro d small member
      constructor
      · intro marked
        exact left.keeps (.inr (code.positiveChild root rootRank
          (equal ▸ oldYes) allowed domain next (.inl marked) member small)) marked
      · intro marked
        exact right.keeps (.inr (code.positiveChild root rootRank
          (equal ▸ oldYes) allowed domain next (.inr marked) member small)) marked
    · intro no
      have oldNo : mark s c e := right.forget no
      obtain ⟨x,domain,allowed,updated,next,forced⟩ :=
        (bind i body degree equal rank).2 oldNo
      refine ⟨x,domain,allowed,updated,next,Locality.tailForces forced ?_⟩
      intro d small member
      constructor
      · intro marked
        exact left.keeps (.inr (code.negativeChild root rootRank
          (equal ▸ oldNo) allowed domain next (.inl marked) member small)) marked
      · intro marked
        exact right.keeps (.inr (code.negativeChild root rootRank
          (equal ▸ oldNo) allowed domain next (.inr marked) member small)) marked

theorem preservesSeed {seedP seedS : M}
    (roots : Roots seedP seedS seed) (code : Codes h b p s seed reached)
    (keep : Free.Includes seedP seedS p s)
    (left : Cut p reached u) (right : Cut s reached v) :
    Free.Includes seedP seedS u v := by
  constructor
  · intro c e hit
    have selected := (roots c e).mpr (.inl hit)
    have original := keep.1 c e hit
    exact left.keeps (.inr (code.root selected (.inl original))) original
  · intro c e hit
    have selected := (roots c e).mpr (.inr hit)
    have original := keep.2 c e hit
    exact right.keeps (.inr (code.root selected (.inr original))) original

/-- Both signed outputs are real finite codes. Only the dependency
closure code is auxiliary; the outputs retain their original signs. -/
theorem prune (h b p s seedP seedS : M) :
    ∃ u v, lt u (pow (num 2) p) ∧ lt v (pow (num 2) s) ∧
      Pruned h b p s seedP seedS u v := by
  obtain ⟨seed,roots⟩ := Join.combine seedP seedS
  obtain ⟨reached,code,_⟩ := construct h b p s seed
  obtain ⟨u,leftSmall,left⟩ := clip p reached
  obtain ⟨v,rightSmall,right⟩ := clip s reached
  exact ⟨u,v,leftSmall,rightSmall,seed,reached,roots,code,left,right⟩

theorem Pruned.mask {seedP seedS : M}
    (part : Pruned h b p s seedP seedS u v) (source : Mask h b p s) :
    Mask h b u v := by
  obtain ⟨seed,reached,_,code,left,right⟩ := part
  exact _root_.LTF.RULES.RankTail.Dependency.mask source code left right

theorem Pruned.keeps {seedP seedS : M}
    (part : Pruned h b p s seedP seedS u v)
    (keep : Free.Includes seedP seedS p s) : Free.Includes seedP seedS u v := by
  obtain ⟨seed,reached,roots,code,left,right⟩ := part
  exact preservesSeed roots code keep left right

theorem Pruned.forget {seedP seedS : M}
    (part : Pruned h b p s seedP seedS u v) : Free.Includes u v p s := by
  obtain ⟨_,_,_,_,left,right⟩ := part
  exact includes left right

theorem Pruned.atoms {seedP seedS : M}
    (part : Pruned h b p s seedP seedS u v)
    (shape : AtomicPrefix.Atomic c) :
    (mark u c e ↔ mark p c e) ∧ (mark v c e ↔ mark s c e) := by
  obtain ⟨_,_,_,_,left,right⟩ := part
  exact ⟨left.atomic shape,right.atomic shape⟩

theorem Pruned.covers {seedP seedS queryCut : M}
    (part : Pruned h b p s seedP seedS u v)
    (old : AtomicPrefix.Covers queryCut p s) :
    AtomicPrefix.Covers queryCut u v := by
  intro c e small shape
  have same := part.atoms (e := e) shape
  have signs := old c e small shape
  exact ⟨fun yes => same.1.mpr (signs.1 yes),
    fun no => same.2.mpr (signs.2 no)⟩

/-- Every retained non-atomic, non-seed source has a retained
universal parent in the pruned Mask itself, with its original
permitted value and actual Next. The two strict decreases are explicit. -/
theorem Pruned.auxiliary {seedP seedS : M}
    (part : Pruned h b p s seedP seedS u v)
    (nonAtomic : ¬ AtomicPrefix.Atomic c)
    (hit : mark u c e ∨ mark v c e)
    (new : ¬ (mark seedP c e ∨ mark seedS c e)) :
    ∃ i body degree parentEnv x,
      KeyDegree.Degree (atom 4 i body) degree ∧
      Request h b u v i body parentEnv x ∧ Choice.Next parentEnv i x e ∧
      RankSlice.Family degree c ∧ lt c (atom 4 i body) := by
  obtain ⟨seed,reached,roots,code,left,right⟩ := part
  have selected : Keep reached c e := hit.elim left.member right.member
  have retained : bit reached (pair c e) := selected.resolve_left nonAtomic
  have unseeded : ¬ bit seed (pair c e) :=
    fun marked => new ((roots c e).mp marked)
  obtain ⟨i,body,degree,parentEnv,x,parent,rank,request,next,_,member,small⟩ :=
    code.auxiliary retained unseeded
  refine ⟨i,body,degree,parentEnv,x,rank,⟨request.1,?_⟩,next,member,small⟩
  rcases request.2 with yes | no
  · exact .inl ⟨left.keeps (.inr parent) yes.1,yes.2⟩
  · exact .inr ⟨right.keeps (.inr parent) no.1,no.2⟩

/-- A signed point prefix is preserved when it was explicitly
included among the roots. It is not inferred from an arbitrary
projection of the later Mask. -/
theorem Pruned.protectedPrefix {seedP seedS window : M}
    (part : Pruned h b p s seedP seedS u v)
    (keep : Free.Includes seedP seedS p s)
    (rooted : ∀ c e, lt (pair c e) window →
      (mark p c e → mark seedP c e) ∧ (mark s c e → mark seedS c e)) :
    ∀ c e, lt (pair c e) window →
      (mark u c e ↔ mark p c e) ∧ (mark v c e ↔ mark s c e) := by
  intro c e small
  have retained := part.keeps keep
  have original := part.forget
  exact ⟨⟨original.1 c e,fun hit => retained.1 c e ((rooted c e small).1 hit)⟩,
    ⟨original.2 c e,fun hit => retained.2 c e ((rooted c e small).2 hit)⟩⟩

/-- The actual internal path begins at the fixed signed seed. -/
theorem Pruned.path {seedP seedS : M}
    (part : Pruned h b p s seedP seedS u v)
    (nonAtomic : ¬ AtomicPrefix.Atomic c)
    (hit : mark u c e ∨ mark v c e) :
    ∃ seed reached, Roots seedP seedS seed ∧ Codes h b p s seed reached ∧
      Cut p reached u ∧ Cut s reached v ∧ Path h b p s seed reached (pair c e) := by
  obtain ⟨seed,reached,roots,code,left,right⟩ := part
  have selected : Keep reached c e := hit.elim left.member right.member
  exact ⟨seed,reached,roots,code,left,right,
    code.path (selected.resolve_left nonAtomic)⟩

theorem Pruned.seedAncestor {seedP seedS : M}
    (part : Pruned h b p s seedP seedS u v)
    (nonAtomic : ¬ AtomicPrefix.Atomic c)
    (hit : mark u c e ∨ mark v c e) :
    ∃ root rootEnv, (mark seedP root rootEnv ∨ mark seedS root rootEnv) ∧
      le c root := by
  obtain ⟨seed,reached,roots,code,left,right⟩ := part
  have selected : Keep reached c e := hit.elim left.member right.member
  obtain ⟨root,rootEnv,marked,small⟩ :=
    code.seedAncestor (selected.resolve_left nonAtomic)
  exact ⟨root,rootEnv,(roots root rootEnv).mp marked,small⟩

/-- The syntactic bound follows from the actual ancestry. It is chosen
from the original seed, without first bounding the later Mask. -/
theorem Pruned.syntaxBound {seedP seedS : M}
    (part : Pruned h b p s seedP seedS u v) :
    SyntaxCut.Bounded (S (add seedP seedS)) u v := by
  intro c e hit
  by_cases shape : AtomicPrefix.Atomic c
  · exact .inl shape
  obtain ⟨root,rootEnv,marked,below⟩ := part.seedAncestor shape hit
  have pointSmall : lt (pair root rootEnv) (add seedP seedS) :=
    sourceBound marked
  have rootSmall : lt root (S (add seedP seedS)) :=
    lt_trans (lt_trans (fst_lt_pair root rootEnv) pointSmall) (lt_succ_self _)
  exact .inr (lt_of_le_of_lt below rootSmall)

#print axioms mask
#print axioms prune
#print axioms Pruned.mask
#print axioms Pruned.keeps
#print axioms Pruned.auxiliary
#print axioms Pruned.path
#print axioms Pruned.syntaxBound
end LTF.RULES.RankTail.Dependency
