import LTF.RULES.RankTail
import LTF.H6.FreeRestrict

/-! Adjacent descent of the new, strictly sliced certificates.
Filtering both supports by lower-level admissibility preserves each
finite checked forcing family at every retained assignment. The
degree slice commutes with this assignment filter. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Tower (names selector)
open RankSlice (Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s u v c e r k t : M} {P : Prop}

theorem restoreChecked
    (left : Descent.Filter (names h) p u)
    (right : Descent.Filter (names h) s v)
    (admitted : Assignment.Admissible (names h) e)
    (table : CheckedTables.Family u v e k t) :
    CheckedTables.Family p s e k t :=
  ⟨Free.restore left right admitted table.1,table.2⟩

theorem LocalForces.restrict (forced : LocalForces p s c e P)
    (left : Descent.Filter (names h) p u)
    (right : Descent.Filter (names h) s v)
    (admitted : Assignment.Admissible (names h) e) :
    LocalForces u v c e P :=
  fun t table => forced t (restoreChecked left right admitted table)

theorem filterSlice {old out : M}
    (filtered : Descent.Filter (names h) p u)
    (first : Slice p r old) (second : Slice u r out) :
    Descent.Filter (names h) old out := by
  intro c e
  constructor
  · intro hit
    obtain ⟨source,member⟩ := (second c e).mp hit
    obtain ⟨source,admitted⟩ := (filtered c e).mp source
    exact ⟨(first c e).mpr ⟨source,member⟩,admitted⟩
  · rintro ⟨hit,admitted⟩
    obtain ⟨source,member⟩ := (first c e).mp hit
    exact (second c e).mpr
      ⟨(filtered c e).mpr ⟨source,admitted⟩,member⟩

theorem TailForces.restrict (forced : TailForces p s r c e P)
    (left : Descent.Filter (names h) p u)
    (right : Descent.Filter (names h) s v)
    (admitted : Assignment.Admissible (names h) e) :
    TailForces u v r c e P := by
  obtain ⟨a,d,oldLeft,oldRight,body⟩ := forced
  obtain ⟨a',newLeft⟩ := RankSlice.clip u r
  obtain ⟨d',newRight⟩ := RankSlice.clip v r
  exact ⟨a',d',newLeft,newRight,body.restrict
    (filterSlice left oldLeft newLeft)
    (filterSlice right oldRight newRight) admitted⟩

theorem Mask.restrict (source : Mask (S h) b p s)
    (left : Descent.Filter (names h) p u)
    (right : Descent.Filter (names h) s v) : Mask h b u v := by
  intro c e hit
  have pos := (left c e).mp
  have neg := (right c e).mp
  have admitted : Assignment.Admissible (names h) e :=
    hit.elim (fun yes => (pos yes).2) (fun no => (neg no).2)
  obtain ⟨formed,leaf,atoms,binders⟩ :=
    source c e (hit.imp (fun yes => (pos yes).1) (fun no => (neg no).1))
  have atom {Q : Prop} (asserts : Free.Asserts p s c e Q) :
      Free.Asserts u v c e Q :=
    ⟨fun yes => asserts.1 (pos yes).1,fun no => asserts.2 (neg no).1⟩
  refine ⟨formed,leaf,?_,?_⟩
  · intro i j x y first second
    obtain ⟨equal,member⟩ := atoms i j x y first second
    exact ⟨fun eq => atom (equal eq),fun eq => atom (member eq)⟩
  · intro i a degree eq rank
    obtain ⟨positive,negative⟩ := binders i a degree eq rank
    constructor
    · intro yes x permitted domain
      obtain ⟨f,next,body⟩ :=
        positive (pos yes).1 x permitted (Names.inc domain)
      exact ⟨f,next,body.restrict left right
        (Assignment.preserves admitted domain next.1)⟩
    · intro no
      obtain ⟨x,_,selected,f,next,body⟩ := negative (neg no).1
      have domain : names h x :=
        ((Tower.eligible i a e x).mp selected).2 h admitted
      exact ⟨x,domain,selected,f,next,body.restrict left right
        (Assignment.preserves admitted domain next.1)⟩

theorem Live.restrict (source : Live (S h) p s)
    (left : Descent.Filter (names h) p u)
    (right : Descent.Filter (names h) s v) : Live h u v := by
  intro challenge
  obtain ⟨a,d,certificate,keep⟩ := source challenge
  obtain ⟨a',newLeft⟩ := Descent.filterMask (Tower.defined h) a
  obtain ⟨d',newRight⟩ := Descent.filterMask (Tower.defined h) d
  refine ⟨a',d',certificate.restrict newLeft newRight,?_,?_⟩
  · intro c e hit
    obtain ⟨old,admitted⟩ := (left c e).mp hit
    exact (newLeft c e).mpr ⟨keep.1 c e old,admitted⟩
  · intro c e hit
    obtain ⟨old,admitted⟩ := (right c e).mp hit
    exact (newRight c e).mpr ⟨keep.2 c e old,admitted⟩

theorem Live.lower (source : Live (S h) p s) :
    ∃ u v, Descent.Filter (names h) p u ∧
      Descent.Filter (names h) s v ∧ Live h u v := by
  obtain ⟨u,left⟩ := Descent.filterMask (Tower.defined h) p
  obtain ⟨v,right⟩ := Descent.filterMask (Tower.defined h) s
  exact ⟨u,v,left,right,source.restrict left right⟩

#print axioms Mask.restrict
#print axioms Live.lower
end LTF.RULES.RankTail
