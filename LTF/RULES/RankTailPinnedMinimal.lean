import LTF.RULES.RankTailPinnedFamily
import LTF.RULES.RankTailMinimalMask
import LTF.RULES.RankTailSyntaxCut

/-! Genuine minimal representations of the same pinned table family.
The original seed and both complete source projections are kept as roots.
The graph, old histories, own clauses, and negative-safety fields are
retained on the same table. No new continuation family is assumed. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS rootP rootS k old l base rows goalCut columns q chosen
  keyCut limit graph a d requested table : M}

/-- Exact strict-slice projections survive any genuine submask
which retains every point of the fixed projection. -/
theorem replacementProjection {p newP u newU : M}
    (before : RankSlice.Slice p r u) (after : RankSlice.Slice newP r newU)
    (part : WindowProjection.Cut limit u a)
    (smaller : ∀ c e, mark newP c e → mark p c e)
    (fixed : ∀ c e, mark a c e → mark newP c e) :
    WindowProjection.Cut limit newU a := by
  intro c e
  constructor
  · intro hit
    exact ⟨after.keeps (before.member (part.forget hit)) (fixed c e hit),
      part.small hit⟩
  · rintro ⟨hit,small⟩
    exact part.keeps small (before.keeps (after.member hit)
      (smaller c e (after.forget hit)))

theorem replacementRecord {u v newU newV : M}
    (record : Record h rows goalCut k columns q chosen old keyCut u v graph)
    (positive : WindowProjection.Cut limit u a)
    (negative : WindowProjection.Cut limit v d)
    (newPositive : WindowProjection.Cut limit newU a)
    (newNegative : WindowProjection.Cut limit newV d)
    (room : le goalCut limit) :
    Record h rows goalCut k columns q chosen old keyCut newU newV graph := by
  have first (z index : M) :
      First h u v rows goalCut k columns q chosen old z index ↔
        First h newU newV rows goalCut k columns q chosen old z index :=
    (firstProjection positive negative room).trans
      (firstProjection newPositive newNegative room).symm
  refine ⟨record.1,?_,record.2.2⟩
  intro entry
  constructor
  · intro hit
    obtain ⟨z,index,equal,small,failed⟩ := (record.2.1 entry).mp hit
    exact ⟨z,index,equal,small,(first z index).mp failed⟩
  · rintro ⟨z,index,equal,small,failed⟩
    exact (record.2.1 entry).mpr ⟨z,index,equal,small,(first z index).mpr failed⟩

def MinimalWitness (h r seedP seedS rootP rootS k old l base rows goalCut columns q chosen
    keyCut limit graph a d requested table p s : M) :=
  ∃ actual beforeP beforeS u v,
    le requested actual ∧ le l actual ∧ le goalCut actual ∧ le limit actual ∧
    le (pair requested requested) actual ∧
    MinimalMask.Minimal h actual rootP rootS beforeP beforeS p s ∧
    SyntaxCut.Bounded (S (add rootP rootS)) beforeP beforeS ∧
    Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v actual table ∧ AtomicResponses.AtomicTable h actual table ∧
    ExtendibleTables.Prefix l base table ∧
    Record h rows goalCut k columns q chosen old keyCut u v graph ∧
    WindowProjection.Cut limit u a ∧ WindowProjection.Cut limit v d ∧
    OwnResponses.OwnReady h requested chosen table ∧
    ResponsePrefixes.NoNegativeBelow h requested s chosen

def MinimalFamily (h r seedP seedS rootP rootS k old l base rows goalCut columns q chosen
    keyCut limit graph a d requested table : M) :=
  ∃ p s, MinimalWitness h r seedP seedS rootP rootS k old l base rows goalCut columns
    q chosen keyCut limit graph a d requested table p s

local notation "Original" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d
local notation "Reduced" =>
  MinimalFamily h r seedP seedS rootP rootS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

theorem MinimalFamily.forget (actual : Reduced requested table) :
    Original requested table := by
  obtain ⟨p,s,stage,beforeP,beforeS,u,v,large,above,goalRoom,windowRoom,box,
    minimal,bounded,keep,left,right,joint,atoms,history,record,positive,negative,
    ready,safe⟩ := actual
  exact ⟨stage,p,s,u,v,large,above,goalRoom,windowRoom,box,minimal.mask,keep,
    left,right,joint,atoms,history,record,positive,negative,ready,safe⟩

/-- The roots and syntactic bound are fixed before the response.
Every original witness is replaced by an actual minimal submask. -/
theorem minimalRepresentation
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (room : le goalCut limit) (actual : Original requested table) :
    Reduced requested table := by
  obtain ⟨stage,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,
    left,right,joint,atoms,history,record,positive,negative,ready,safe⟩ := actual
  have roots : Free.Includes rootP rootS p s := by
    constructor
    · intro c e hit
      exact ((positiveRoots c e).mp hit).elim (keep.1 c e)
        (fun fixed => left.forget (positive.forget fixed))
    · intro c e hit
      exact ((negativeRoots c e).mp hit).elim (keep.2 c e)
        (fun fixed => right.forget (negative.forget fixed))
  let bound := S (add rootP rootS)
  obtain ⟨beforeP,_,cutP⟩ := SyntaxCut.clip p bound
  obtain ⟨beforeS,_,cutS⟩ := SyntaxCut.clip s bound
  have beforeMask := SyntaxCut.mask mask cutP cutS
  have beforeKeep := SyntaxCut.preservesSeed (SyntaxCut.seedBound rootP rootS)
    roots cutP cutS
  obtain ⟨newP,newS,minimal⟩ := MinimalMask.choose beforeMask beforeKeep
  obtain ⟨newU,newLeft⟩ := RankSlice.clip newP r
  obtain ⟨newV,newRight⟩ := RankSlice.clip newS r
  have smaller : Free.Includes newP newS p s :=
    ⟨fun c e hit => cutP.forget (minimal.1.2.2.1 _ hit),
      fun c e hit => cutS.forget (minimal.1.2.2.2 _ hit)⟩
  have newKeep : Free.Includes seedP seedS newP newS :=
    ⟨fun c e hit => minimal.seed.1 c e ((positiveRoots c e).mpr (.inl hit)),
      fun c e hit => minimal.seed.2 c e ((negativeRoots c e).mpr (.inl hit))⟩
  have fixedP : ∀ c e, mark a c e → mark newP c e :=
    fun c e hit => minimal.seed.1 c e ((positiveRoots c e).mpr (.inr hit))
  have fixedS : ∀ c e, mark d c e → mark newS c e :=
    fun c e hit => minimal.seed.2 c e ((negativeRoots c e).mpr (.inr hit))
  have newPositive := replacementProjection left newLeft positive smaller.1 fixedP
  have newNegative := replacementProjection right newRight negative smaller.2 fixedS
  have sliced : Free.Includes newU newV u v :=
    ⟨fun c e hit => left.keeps (newLeft.member hit) (smaller.1 c e (newLeft.forget hit)),
      fun c e hit => right.keeps (newRight.member hit) (smaller.2 c e (newRight.forget hit))⟩
  refine ⟨newP,newS,stage,beforeP,beforeS,newU,newV,large,above,goalRoom,windowRoom,
    box,minimal,SyntaxCut.bounded cutP cutS,newKeep,newLeft,newRight,joint.pull sliced,
    atoms,history,replacementRecord record positive negative newPositive newNegative room,
    newPositive,newNegative,ready,?_⟩
  intro i body env small typed origin hit
  exact safe i body env small typed origin (smaller.2 _ _ hit)

/-- Equality of actual table families, including every pinned
coefficient, follows pointwise. No table is changed or thinned. -/
theorem minimalFamilyIff
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (room : le goalCut limit) :
    Reduced requested table ↔ Original requested table :=
  ⟨MinimalFamily.forget,minimalRepresentation positiveRoots negativeRoots room⟩

theorem minimalFamilyEq
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (room : le goalCut limit) : Reduced = Original := by
  funext requested table
  exact propext (minimalFamilyIff positiveRoots negativeRoots room)

theorem minimalWitnessDefined (h r seedP seedS rootP rootS k old l base rows goalCut columns
    q chosen keyCut limit graph a d : M) :
    Definable₄ (MinimalWitness h r seedP seedS rootP rootS k old l base rows goalCut columns
      q chosen keyCut limit graph a d) := by
  unfold Definable₄ MinimalWitness MinimalMask.Minimal MinimalMask.Candidate
    MinimalMask.Subset Free.Includes ResponsePrefixes.NoNegativeBelow Diagonal.atom le
  repeat' first
    | apply app₃ (recordDefined h rows goalCut k columns q chosen old keyCut)
    | apply app₂ (WindowProjection.cutDefined limit)
    | apply app₂ (SyntaxCut.boundedDefined (S (add rootP rootS)))
    | apply app₃ (OwnResponses.ownReadyDefined h)
    | apply app₄ (tableDefined h)
    | apply app₂ (AtomicResponses.atomicDefined h)
    | apply app₂ (ExtendibleTables.prefixDefined l)
    | apply app₄ Key.defGraph
    | apply SelfInner.admittedDef
    | apply maskDef h
    | apply sliceDef
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

/-- The very same support codes and table witness remain valid when
only the requested continuation bound is decreased. -/
theorem MinimalWitness.lower {p s smaller : M}
    (source : MinimalWitness h r seedP seedS rootP rootS k old l base rows goalCut columns
      q chosen keyCut limit graph a d requested table p s)
    (below : le smaller requested) :
    MinimalWitness h r seedP seedS rootP rootS k old l base rows goalCut columns
      q chosen keyCut limit graph a d smaller table p s := by
  obtain ⟨stage,beforeP,beforeS,u,v,large,above,goalRoom,windowRoom,box,
    minimal,bounded,keep,left,right,joint,atoms,history,record,positive,negative,
    ready,safe⟩ := source
  have pairBelow : le (pair smaller smaller) (pair requested requested) := by
    rcases below with low | equal
    · exact .inl (pair_lt_pair low low)
    · rw [equal]
      exact le_refl _
  refine ⟨stage,beforeP,beforeS,u,v,le_trans below large,above,goalRoom,windowRoom,
    le_trans pairBelow box,minimal,bounded,keep,left,right,joint,atoms,history,record,
    positive,negative,OwnResponses.OwnReady.lower ready below,?_⟩
  intro i body env small typed origin
  exact safe i body env (lt_of_lt_of_le small below) typed origin

theorem MinimalWitness.mask {p s : M}
    (source : MinimalWitness h r seedP seedS rootP rootS k old l base rows goalCut columns
      q chosen keyCut limit graph a d requested table p s) :
    Mask h requested p s := by
  obtain ⟨stage,beforeP,beforeS,u,v,large,_,_,_,_,minimal,_⟩ := source
  exact weakenBound minimal.mask large

theorem MinimalWitness.original {p s : M}
    (source : MinimalWitness h r seedP seedS rootP rootS k old l base rows goalCut columns
      q chosen keyCut limit graph a d requested table p s) :
    Original requested table :=
  MinimalFamily.forget ⟨p,s,source⟩

theorem minimalFamilyDefined
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (room : le goalCut limit) : Definable₂ Reduced := by
  rw [minimalFamilyEq positiveRoots negativeRoots room]
  exact familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

theorem minimalFamilyClosed
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (room : le goalCut limit) : ExtendibleTables.Closed Reduced := by
  rw [minimalFamilyEq positiveRoots negativeRoots room]
  exact familyClosed h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

theorem minimalStableIff {prefixCut current : M}
    (positiveRoots : ∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e)
    (negativeRoots : ∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e)
    (room : le goalCut limit) :
    ExtendibleTables.Extendible Reduced prefixCut current ↔
      ExtendibleTables.Extendible Original prefixCut current := by
  rw [minimalFamilyEq positiveRoots negativeRoots room]

/-- Construct the two fixed root codes once, before all later
challenges and masks, and retain the original stable history. -/
theorem minimalRoots (room : le goalCut limit)
    (stable : ExtendibleTables.Extendible Original l base) :
    ∃ rootP rootS,
      (∀ c e, mark rootP c e ↔ mark seedP c e ∨ mark a c e) ∧
      (∀ c e, mark rootS c e ↔ mark seedS c e ∨ mark d c e) ∧
      ExtendibleTables.Extendible
        (MinimalFamily h r seedP seedS rootP rootS k old l base rows goalCut columns
          q chosen keyCut limit graph a d) l base := by
  obtain ⟨rootP,positive⟩ := Join.combine seedP a
  obtain ⟨rootS,negative⟩ := Join.combine seedS d
  exact ⟨rootP,rootS,positive,negative,
    (minimalStableIff positive negative room).mpr stable⟩

#print axioms replacementProjection
#print axioms replacementRecord
#print axioms minimalRepresentation
#print axioms minimalFamilyEq
#print axioms minimalWitnessDefined
#print axioms MinimalWitness.lower
#print axioms MinimalWitness.mask
#print axioms minimalRoots
end LTF.RULES.RankTail.FiniteRefutation.Pinned
