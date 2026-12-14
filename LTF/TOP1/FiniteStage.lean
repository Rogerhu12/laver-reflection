import LTF.TOP1.FiniteCut

/-! A finite stage is collected from the full new rank cut. Its
certified rank is exactly the index, rather than an arbitrary bound.
The same proof will calibrate the infinite stage tags. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

theorem ordinalRank (i k : M) : Value Typed Seed (ord i k) (ord i k) :=
  valueSeed recipe (typedSeed (.inl ⟨i,k,rfl,rfl⟩)) (.inl ⟨i,k,rfl,rfl⟩)

theorem ordinalRank' {i : M} (h : OrdCode i) : Value Typed Seed i i := by
  obtain ⟨a,b,rfl⟩ := h
  exact ordinalRank a b

theorem ordCut {i v : M} (h : OrdCode v) :
    Cut i v ↔ mem v i := by
  constructor
  · rintro ⟨w,hw,wm⟩
    exact rankUnique hw (ordinalRank' h) ▸ wm
  · intro wm
    exact ⟨v,ordinalRank' h,wm⟩

theorem notSelf {v : M} (h : OrdCode v) : ¬ mem v v := by
  obtain ⟨i,k,rfl⟩ := h
  exact Names.irrefl_ord i k

theorem rankCutIff {x v i : M} (h : Value Typed Seed x v) :
    Cut i x ↔ mem v i := by
  constructor
  · rintro ⟨w,hw,wm⟩
    exact rankUnique hw h ▸ wm
  · intro wm
    exact ⟨v,h,wm⟩

theorem bagCutRank {s i : M} (dy : Typed (bag s)) (oi : OrdCode i)
    (row : ∀ z, bit s z ↔ Cut i z) : Value Typed Seed (bag s) i := by
  obtain ⟨v,hv⟩ := rankTotal dy
  rcases compare (valueOrd hv) oi with e | small | big
  · exact e ▸ hv
  · have bv := (row v).mpr ((ordCut (valueOrd hv)).mpr small)
    obtain ⟨w,hw,wm⟩ := (valueBag recipe hv).1 v bv
    have eq := rankUnique hw (ordinalRank' (valueOrd hv))
    exact (notSelf (valueOrd hv) (eq ▸ wm)).elim
  · obtain ⟨z,w,hz,hw,iw⟩ := (valueBag recipe hv).2 i oi big
    have wi : mem w i := (rankCutIff hw).mp ((row z).mp hz)
    rcases iw with eq | edge
    · exact (notSelf oi (eq.symm ▸ wi)).elim
    · exact (notSelf oi (by obtain ⟨a,b,rfl⟩ := oi; exact Names.transOrd wi edge)).elim

def FiniteStage (n y : M) :=
  Typed y ∧
  ((∃ k, y = ord (num 0) k) ∨ ∃ s, y = bag s) ∧
  (∀ z, mem z y ↔ Cut (ord (num 0) n) z)

theorem finiteStageExists (n : M) : ∃ y, FiniteStage n y := by
  obtain ⟨b,hb⟩ := finiteCutBound n
  obtain ⟨y,hy | hy⟩ := boundedRow (cutDef (ord (num 0) n)) b hb (fun _ => cutTyped)
  · obtain ⟨dy,k,e,h⟩ := hy
    exact ⟨y,dy,.inl ⟨k,e⟩,h⟩
  · obtain ⟨dy,s,rfl,h⟩ := hy
    exact ⟨bag s,dy,.inr ⟨s,rfl⟩,fun z => Names.mem_bag.trans (h z)⟩

theorem finiteStageRank {n y : M} (h : FiniteStage n y) :
    Value Typed Seed y (ord (num 0) n) := by
  obtain ⟨dy,shape,row⟩ := h
  rcases shape with ⟨k,rfl⟩ | ⟨s,rfl⟩
  · have e : k = n := by
      rcases lt_trichotomy k n with kn | eq | nk
      · have c := (ordCut (show OrdCode (ord (num 0) k) from ⟨_,_,rfl⟩)).mpr
          (Names.comparable.mpr (.inr ⟨rfl,kn⟩))
        exact (Names.irrefl_ord _ _ ((row _).mpr c)).elim
      · exact eq
      · have c := (row (ord (num 0) n)).mp (Names.comparable.mpr (.inr ⟨rfl,nk⟩))
        exact (Names.irrefl_ord _ _ ((ordCut (show OrdCode (ord (num 0) n) from ⟨_,_,rfl⟩)).mp c)).elim
    exact e ▸ ordinalRank (num 0) k
  · exact bagCutRank dy ⟨_,_,rfl⟩ (fun z => Names.mem_bag.symm.trans (row z))

#print axioms finiteStageExists
#print axioms finiteStageRank
end LTF.TOP1.RankNames
