import LTF.TOP3.Sign
import LTF.H6.Segments

/-! T3-R. At height zero no object contains all numerals together
with the singleton of 1. Two fixed ordinary conclusions would each
give just such an object. These statements concern bottom semantics
alone, with no assumptions on the accepted proof. -/
namespace LTF.TOP3.High.BottomRow
open LTF.A.Model LTF.H6
open LTF.H6.Names (mem ord)
open LTF.B (Fm)
open LTF.B.ZFHelpers (andF exF)
variable {M : Type} [Ops M] [IsPA M]

private abbrev Base (M : Type) [Ops M] := Obj (num 0 : M)

private theorem special (M : Type) [Ops M] [IsPA M] :
    ∃ x : Base M,
      mem (ord (num 0) (num 1)) x.val ∧ ¬ mem (ord (num 0) (num 0)) x.val ∧
      ∀ y, rel y x → rel y (Omega.omegaObj (num 0)) := by
  let p : Base M := Omega.numeral (num 0) (num 1)
  obtain ⟨w,d,f⟩ := Names.doubleton p.property p.property
  refine ⟨⟨w,d⟩,(f _).mpr (.inl rfl),?_,?_⟩
  · intro zero
    have eq := (Names.ord_inj ((f _).mp zero |>.elim id id)).2
    exact B.HeadCheck.oneNe eq.symm
  · intro y h
    exact (Omega.omegaRow y).mpr ⟨num 1,((f _).mp h).elim id id⟩

private theorem missing {x : Base M} (one : mem (ord (num 0) (num 1)) x.val)
    (no : ¬ mem (ord (num 0) (num 0)) x.val) (Y : Base M)
    (hx : rel x Y) (all : ∀ j, rel (Omega.numeral (num 0) j) Y) : False := by
  rcases Names.inspect Y.property with ⟨i,k,e,_⟩|⟨j,_,h⟩|⟨s,e,_⟩|⟨j,_,h⟩
  · change mem x.val Y.val at hx
    rw [e] at hx
    obtain ⟨_,_,eq,_⟩ := Names.mem_ord.mp hx
    rw [eq] at one no
    exact no (Names.ordinalHasZero one)
  · exact not_lt_zero _ h
  · have g : mem (ord (num 0) s) Y.val := all s
    rw [e] at g
    exact lt_asymm (Names.bit_lt (Names.mem_bag.mp g)) (snd_lt_pair _ _)
  · exact not_lt_zero _ h

private theorem exAt {α : Type} {r : α → α → Prop} {θ : Nat → α} (i : Nat) (p : Fm) :
    Fm.Holds r θ (exF i p) ↔ ∃ x, Fm.Holds r (Fm.setAt θ i x) p := by
  simp only [exF,Fm.Holds,Classical.not_forall,Classical.not_not]

private theorem andAt {α : Type} {r : α → α → Prop} {θ : Nat → α} (a b : Fm) :
    Fm.Holds r θ (andF a b) ↔ Fm.Holds r θ a ∧ Fm.Holds r θ b := by
  simp only [andF,Fm.Holds]
  grind

private theorem read {a : Fm} (good : Pieces.Good (num a.code : M)) :
    ∃ θ : Nat → Base M, Fm.Holds rel θ a := by
  let h := (num 0 : M)
  let o : Obj h := ⟨num 1,Assignment.defaultDomain h⟩
  have hit : Readback.Matches (num 0) (fun _ => o) := fun i => Assignment.nilValue (num i)
  exact ⟨_,(Free.Sound.soundBoth a hit).1
    (good _ (Assignment.admissibleNil (Assignment.defaultDomain h)))⟩

theorem unionBad (M : Type) [Ops M] [IsPA M] :
    ¬ Pieces.Good (num B.ZAx.union.form.code : M) := by
  intro g
  obtain ⟨θ,u⟩ := read (a := B.ZAx.union.form) g
  simp only [B.ZAx.form,Fm.Holds,exAt,B.holds_iffF,andAt] at u
  change ∀ A : Base M, ∃ Y : Base M, ∀ x, rel x Y ↔ ∃ y, rel y A ∧ rel x y at u
  let w : Base M := Omega.omegaObj (num 0)
  obtain ⟨x,one,no,_⟩ := special M
  obtain ⟨t,dt,ft⟩ := Names.doubleton x.property x.property
  obtain ⟨a,da,fa⟩ := Names.doubleton w.property dt
  obtain ⟨Y,hy⟩ := u ⟨a,da⟩
  refine missing one no Y ((hy _).mpr
    ⟨⟨t,dt⟩,(fa _).mpr (.inr rfl),(ft _).mpr (.inl rfl)⟩) ?_
  intro j
  exact (hy _).mpr ⟨w,(fa _).mpr (.inl rfl),(Omega.omegaRow _).mpr ⟨j,rfl⟩⟩

theorem powerBad (M : Type) [Ops M] [IsPA M] :
    ¬ Pieces.Good (num B.ZAx.power.form.code : M) := by
  intro g
  obtain ⟨θ,u⟩ := read (a := B.ZAx.power.form) g
  simp only [B.ZAx.form,Fm.Holds,exAt,B.holds_iffF] at u
  change ∀ A : Base M, ∃ Y : Base M, ∀ x, rel x Y ↔ ∀ y, rel y x → rel y A at u
  let w : Base M := Omega.omegaObj (num 0)
  obtain ⟨x,one,no,sub⟩ := special M
  obtain ⟨Y,hy⟩ := u w
  refine missing one no Y ((hy x).mpr sub) ?_
  intro j
  apply (hy _).mpr
  intro y hy'
  have hw : rel (Omega.numeral (num 0) j) w := (Omega.omegaRow _).mpr ⟨j,rfl⟩
  exact Names.transOrd hw hy'

#print axioms unionBad
#print axioms powerBad
end LTF.TOP3.High.BottomRow
