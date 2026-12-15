import LTF.RULES.RankTailSyntaxCut
import LTF.RULES.RankTailAtomicResponses

/-! Every actual response has a representation with a fixed bound
on universal source codes. The finite table, all its prefix bits,
and its atomic truth remain literally unchanged. -/
namespace LTF.RULES.RankTail.SyntaxCut
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS bound cut table k old : M}

def ResponseFamily (h r seedP seedS bound cut table : M) :=
  ∃ p s u v, Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v cut table ∧ Bounded bound p s

def AtomicFamily (h r seedP seedS bound cut table : M) :=
  ResponseFamily h r seedP seedS bound cut table ∧
    AtomicResponses.AtomicTable h cut table

theorem responseDefined (h r seedP seedS bound : M) :
    Definable₂ (ResponseFamily h r seedP seedS bound) := by
  unfold Definable₂ ResponseFamily Free.Includes
  repeat' first
    | apply maskDef h
    | apply sliceDef
    | apply app₄ (tableDefined h)
    | apply app₂ (boundedDefined bound)
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem atomicDefined (h r seedP seedS bound : M) :
    Definable₂ (AtomicFamily h r seedP seedS bound) := by
  unfold Definable₂ AtomicFamily
  exact dp_and (app₂ (responseDefined h r seedP seedS bound) (dt_var 0) (dt_var 1))
    (app₂ (AtomicResponses.atomicDefined h) (dt_var 0) (dt_var 1))

theorem ResponseFamily.forget
    (response : ResponseFamily h r seedP seedS bound cut table) :
    ResponsePrefixes.Family h r seedP seedS cut table := by
  obtain ⟨p,s,u,v,source,keep,left,right,joint,_⟩ := response
  exact ⟨p,s,u,v,source,keep,left,right,joint⟩

theorem response (seed : Bounded bound seedP seedS)
    (old : ResponsePrefixes.Family h r seedP seedS cut table) :
    ResponseFamily h r seedP seedS bound cut table := by
  obtain ⟨p,s,u,v,source,keep,left,right,joint⟩ := old
  obtain ⟨p',_,positive⟩ := clip p bound
  obtain ⟨s',_,negative⟩ := clip s bound
  obtain ⟨u',newLeft⟩ := RankSlice.clip p' r
  obtain ⟨v',newRight⟩ := RankSlice.clip s' r
  have lowerKeep : Free.Includes u' v' u v :=
    includes (positive.rank left newLeft) (negative.rank right newRight)
  exact ⟨p',s',u',v',mask source positive negative,
    preservesSeed seed keep positive negative,newLeft,newRight,
    joint.pull lowerKeep,bounded positive negative⟩

theorem responseIff (seed : Bounded bound seedP seedS) :
    ResponseFamily h r seedP seedS bound cut table ↔
      ResponsePrefixes.Family h r seedP seedS cut table :=
  ⟨ResponseFamily.forget,response seed⟩

theorem atomicIff (seed : Bounded bound seedP seedS) :
    AtomicFamily h r seedP seedS bound cut table ↔
      AtomicResponses.Family h r seedP seedS cut table := by
  constructor
  · rintro ⟨actual,atoms⟩
    exact ⟨actual.forget,atoms⟩
  · rintro ⟨actual,atoms⟩
    exact ⟨response seed actual,atoms⟩

theorem responseClosed (h r seedP seedS bound : M) :
    ExtendibleTables.Closed (ResponseFamily h r seedP seedS bound) := by
  intro small large table room actual
  obtain ⟨p,s,u,v,source,keep,left,right,joint,boundedSource⟩ := actual
  exact ⟨p,s,u,v,weakenBound source room,keep,left,right,joint.restrict room,boundedSource⟩

theorem atomicClosed (h r seedP seedS bound : M) :
    ExtendibleTables.Closed (AtomicFamily h r seedP seedS bound) :=
  fun room actual =>
    ⟨responseClosed h r seedP seedS bound room actual.1,actual.2.restrict room⟩

/-- This is the same family of finite tables, not a separately chosen
subfamily. Hence every existing extendible history is retained. -/
theorem atomicStableIff (seed : Bounded bound seedP seedS) :
    ExtendibleTables.Extendible (AtomicFamily h r seedP seedS bound) k old ↔
      ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) k old := by
  constructor
  · intro stable later room
    obtain ⟨fresh,actual,matching⟩ := stable later room
    exact ⟨fresh,(atomicIff seed).mp actual,matching⟩
  · intro stable later room
    obtain ⟨fresh,actual,matching⟩ := stable later room
    exact ⟨fresh,(atomicIff seed).mpr actual,matching⟩

theorem fixedAtomicStable
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) k old) :
    ExtendibleTables.Extendible
      (AtomicFamily h r seedP seedS (S (add seedP seedS))) k old :=
  (atomicStableIff (seedBound seedP seedS)).mpr stable

#print axioms response
#print axioms atomicStableIff
#print axioms fixedAtomicStable
end LTF.RULES.RankTail.SyntaxCut
