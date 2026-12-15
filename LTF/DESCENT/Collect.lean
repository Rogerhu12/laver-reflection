import LTF.DESCENT.Adjacent

/-! Collect intermediate rows at the higher level. Only five kinds of
slices occur. No image, union, power-set or arbitrary lower separation
witness is assumed as input. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.DESCENT.World (unionBody powerBody sliceBody premise imageBody)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M X Y : Type} [Ops M] [IsPA M] {L : World M X} {U : World M Y}

namespace Adjacent
variable (d : Adjacent L U)

def twoStep (U : World M Y) (a x : Y) := ∃ y, U.mem y a ∧ U.mem x y

/-- Only these predicates from the high reading are needed. -/
inductive Request (U : World M Y) : (Y → Prop) → Prop where
  | twice (a : Y) : Request U (twoStep U a)
  | subsets (a : Y) : Request U (fun z => G.Sub U.mem z a)
  | unary (p e : M) : WF p → Request U (U.test p e)
  | range (p e : M) (a : Y) : WF p → Request U (G.ImageOf U.mem (U.binary p e) a)

structure Cuts (d : Adjacent L U) : Prop where
  high : ∀ P, Request U P → G.Slice U.mem P
  low : ∀ z, G.Slice L.mem (fun x => U.mem (d.inc x) z)

theorem collect {P : Y → Prop} (slice : G.Slice U.mem P)
    (small : ∀ y, P y → ∃ x, d.inc x = y) : G.Row U.mem P := by
  obtain ⟨b,bound⟩ := d.boundary
  obtain ⟨t,cut⟩ := slice b
  exact ⟨t,fun y => (cut y).trans ⟨And.right,fun h => ⟨(bound y).mpr (small y h),h⟩⟩⟩

theorem unionAbove (cuts : d.Cuts) (a : X) :
    G.Row U.mem (twoStep U (d.inc a)) := by
  apply d.collect (cuts.high _ (.twice (d.inc a)))
  rintro x ⟨y,hy,hx⟩
  obtain ⟨b,_,rfl⟩ := (d.trace a y).mp hy
  obtain ⟨c,_,e⟩ := (d.trace b x).mp hx
  exact ⟨c,e⟩

theorem pullSubset (cuts : d.Cuts) {z : Y} {a : X}
    (sub : G.Sub U.mem z (d.inc a)) : ∃ t, d.inc t = z := by
  obtain ⟨t,cut⟩ := cuts.low z a
  refine ⟨t,d.ext _ _ ?_⟩
  intro y
  rw [d.trace]
  constructor
  · rintro ⟨x,m,rfl⟩
    exact ((cut x).mp m).2
  intro h
  obtain ⟨x,hx,rfl⟩ := (d.trace a y).mp (sub y h)
  exact ⟨x,(cut x).mpr ⟨hx,h⟩,rfl⟩

theorem powerAbove (cuts : d.Cuts) (a : X) :
    G.Row U.mem (fun z => G.Sub U.mem z (d.inc a)) :=
  d.collect (cuts.high _ (.subsets (d.inc a))) (fun _ => d.pullSubset cuts)

theorem imageAbove (cuts : d.Cuts) {p e f : M} (w : WF p)
    (r : Related L U d.inc e f) (a : X)
    (lo : G.FunctionalOn L.mem (L.binary p e) a)
    (hi : G.FunctionalOn U.mem (U.binary p f) (d.inc a)) :
    G.Row U.mem (G.ImageOf U.mem (U.binary p f) (d.inc a)) := by
  apply d.collect (cuts.high _ (.range p f (d.inc a) w))
  rintro z ⟨y,hy,hz⟩
  obtain ⟨x,hx,rfl⟩ := (d.trace a y).mp hy
  obtain ⟨v,hv,_⟩ := lo x hx
  obtain ⟨t,_,unique⟩ := hi (d.inc x) hy
  exact ⟨v,(unique _ ((d.binary w r x v).mp hv)).trans (unique z hz).symm⟩

end Adjacent
end LTF.DESCENT
