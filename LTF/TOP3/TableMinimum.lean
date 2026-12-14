import LTF.TOP3.CarrierReading
import LTF.TOP3.TableDiagonal
import LTF.TOP3.FiniteBody

/-!
# Full tables exclude minimization of arbitrary definable label classes

A represented target of sufficient rank has a reading on the original
labels. If every nonempty definable class had an edge-minimal name, its
naturals would be exhausted by the PA numerals. This contradicts the
existence of its tables even at standard widths.
-/
namespace LTF.TOP3
open LTF.A.Model
open LTF.B.ArithGraph (InOmega)
open LTF.TOP3.Separator (Obj Inside)
variable {M α : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {w V W : α}

namespace Reading

theorem noTableMinimum (R : Reading a ρ r) (boundary : R.Boundary W)
    (bound : TOP2.RankBound r W) (hw : r w W) (ord : G.Ordinal r w)
    (omega : ∀ i, r i w ↔ InOmega r i) (empty : ∃ z, ∀ i, ¬ r i z)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
    (put : Critical.Adjoin r)
    (tables : ∀ n, InOmega r n → ∃ F T, TOP2.Language r n F ∧ TOP2.FullTable r n W F T) :
    ¬ LabelMinimum a ρ := by
  intro small
  let A := R.restricted boundary
  let o : Obj r W := ⟨w,hw⟩
  have zero : ∃ z, ∀ i, ¬ Inside r W i z := by
    obtain ⟨z,hz⟩ := empty
    exact ⟨⟨z,bound.empty z hz⟩,fun i => hz i.val⟩
  obtain ⟨N⟩ := Numbers.existsAt A zero (insideExtensional bound.closed extn) (insidePut bound put)
  let K := G.Numerals.ofExists empty put
  apply TableDiagonal.noTables R A N K (fun h => h)
  · intro z hz
    have nat := insideOmega bound o omega
    have ow := (Separator.absOrd bound.closed o).mpr ord
    obtain ⟨i,t⟩ := (A.omega_iff_numeral small.inside ow nat N.extn N.put z).mp
      ((nat z).mpr hz)
    exact ⟨i,t.unique (N.path i) N.extn⟩
  · intro n
    obtain ⟨F,T,lang,table⟩ := tables _ (Enumerate.natural K n)
    exact ⟨F,T,lang.1,table⟩

#print axioms noTableMinimum
end Reading

namespace Offset.Scheme
open Family (top dst src)
variable {D : Display} (S : Scheme D ρ)

include S in
theorem noLabelMinimum : ¬ Reading.LabelMinimum D.levels ρ := by
  obtain ⟨V,W,e,f,left,right,vw,row,_⟩ :=
    S.catalog.graphAt S.orbit S.forward S.level S.fits.guard
  obtain ⟨U,base,name,_⟩ := S.lowerBound
  obtain ⟨l,t,ll,tt,⟨w,wl,nat⟩,_,source,target⟩ := S.levels base name left right vw
  have one : le (LTF.A.Model.S (num 0)) (src (ρ 0)) := succ_le_of_lt (zero_lt_succ _)
  have it : le (src (ρ 0)) (top (ρ 0)) :=
    le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))
  have uv : S.level.mem U V := by
    obtain ⟨b,old,x⟩ := name
    exact (left U).mpr ⟨b,(S.A.embed S.orbit.toFilters.rise one it ⟨b,old⟩).property,x⟩
  have wv := Reading.underStage (A := w) source uv (fun i hi => base.natural ((nat i).mp hi))
  have bound := TOP2.rankBound tt target
  have ww := bound.closed V vw w wv
  have boundary : S.read.Boundary W :=
    S.read.boundaryOfRow (cut := S.A.cut (dst (ρ 0))) row S.fits.copyAt
  have rows := S.catalog.worldRows S.level
  have reg := S.catalog.minimal S.level
  refine S.read.noTableMinimum boundary bound ww (ll.1.down wl) nat
    (Stage.emptyAt rows reg V) (fun {_ _} d => S.level.extensional d)
    (Critical.adjoin rows) ?_
  intro n hn
  obtain ⟨F,_,T,lang,_,tab⟩ := TOP2.tablesOfTests ll source tt target hn S.seven
  exact ⟨F,T,lang,tab⟩

#print axioms noLabelMinimum
end Offset.Scheme
end LTF.TOP3
