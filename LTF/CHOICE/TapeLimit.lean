import LTF.CHOICE.Scope
import LTF.CHOICE.TapeBelow
import LTF.CHOICE.TapeSegment
import LTF.CHOICE.TapeCollection
import LTF.TOP2.LanguagePartial

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

open G Henkin.ZFData
open TOP2.RangeCut (Point Inside)
open TOP2.RangeCut.Transitive (inside_entry inside_maps inside_pair inside_double)
variable {l a b V W x y : X}

theorem isNumber (x : X) : r x D.omega ↔ Arithmetic.Natural r x := by
  rw [D.natural,TOP3.Critical.natural]
  constructor
  · intro n t ind
    apply n t
    · intro z h
      obtain ⟨u,k,e⟩ := ind.1
      rwa [D.base.ext z u (fun q => iff_of_false (h q) (e q))]
    intro z m v h
    obtain ⟨u,k,e⟩ := ind.2 z m
    rwa [D.base.ext v u (fun q => (h q).trans (e q).symm)]
  intro n t empty step
  apply n t
  constructor
  · obtain ⟨z,h⟩ := D.empty
    exact ⟨z,empty _ h,h⟩
  intro z h
  obtain ⟨u,k⟩ := TOP3.Critical.adjoin D.base.rows z z
  exact ⟨u,step _ h _ k,k⟩

theorem inductiveOmega : InductiveSet r D.omega := by
  obtain ⟨z,h⟩ := D.empty
  refine ⟨⟨z,(D.isNumber _).mpr (Arithmetic.zero D.base h),h⟩,?_⟩
  intro a m
  obtain ⟨u,k⟩ := TOP3.Critical.adjoin D.base.rows a a
  exact ⟨u,(D.isNumber _).mpr (Arithmetic.succ D.base ((D.isNumber _).mp m) k),k⟩

include D in
theorem zf : Henkin.ZFData r where
  pair := D.base.rows.two
  sep := D.base.sep
  ext := D.base.ext
  foundation := D.base.foundation
  union := D.base.union
  power := D.base.power
  infinity := ⟨D.omega,D.inductiveOmega⟩
  repl := by
    intro F d a h
    obtain ⟨b,t⟩ := D.base.collect _ d a
    have pure : TypedPure r id (ImageOf r F a) := by
      unfold ImageOf
      apply TypedPure.ex
      exact .both (.mem .top (.param _)) (d .top (.wk .root))
    obtain ⟨c,u⟩ := D.base.sep _ pure b
    refine ⟨c,fun y => (u y).trans ⟨And.right,fun g => ⟨?_,g⟩⟩⟩
    obtain ⟨i,m,k⟩ := g
    obtain ⟨x,j,q⟩ := t i m ⟨y,k⟩
    obtain ⟨z,_,l⟩ := h i m
    rwa [(l y k).trans (l x q).symm]

theorem levelOfStage (ord : Ordinal r l) (stage : RankStage r l V) : LevelAt r l V := by
  obtain ⟨t,H,d,pairs,values,top,law⟩ := stage
  refine ⟨H,?_,top⟩
  intro i v read
  have it : r i t := by
    obtain ⟨p,m,h⟩ := read
    obtain ⟨x,y,e,k⟩ := pairs p m
    exact (op_unique h k).1.symm ▸ e
  refine ⟨?_,law i v read⟩
  intro j m
  have jl : r j l := by
    rcases (d i).mp it with small|rfl
    · exact ord.1 _ small _ m
    exact m
  obtain ⟨w,h,_⟩ := values j ((d j).mpr (.inl jl))
  exact ⟨w,h⟩

include D in
theorem rankBelow (ord : Ordinal r l) (stage : RankStage r l V)
    (low : r a l) (small : RankStage r a W) : r W V :=
  (D.zf.member (levelOfStage ord stage) W).mpr
    ⟨a,W,low,levelOfStage (ord.down low) small,fun _ h => h⟩

include D in
theorem ordinalBelow (ord : Ordinal r l) (stage : RankStage r l V) (low : r a l) :
    r a V := D.zf.contained (levelOfStage ord stage) a low

include D in
theorem bound (lim : Limit r l) (stage : RankStage r l V) : TOP2.RankBound r V :=
  TOP2.rankBound lim (Scheme.stageIff.mpr stage)

variable (A : X) (x₀ : Point r A)

theorem infSegment (lim : Limit r l) (stage : RankStage r l A) (large : r D.omega l) :
    ∃ t, InductiveSet (D.world A x₀).mem t := by
  have cl := (D.bound lim stage).closed
  have low := D.ordinalBelow lim.1 stage large
  obtain ⟨⟨z,e,h⟩,step⟩ := D.inductiveOmega
  refine ⟨⟨D.omega,low⟩,⟨⟨z,cl _ low _ e⟩,e,fun x => h x.val⟩,?_⟩
  intro a m
  obtain ⟨b,k,s⟩ := step a.val m
  refine ⟨⟨b,cl _ low _ k⟩,k,?_⟩
  intro y
  exact (s y.val).trans (or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩)

#print axioms rankBelow
#print axioms infSegment
end LTF.CHOICE.TapeModel.Data
