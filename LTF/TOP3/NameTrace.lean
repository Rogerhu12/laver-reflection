import LTF.TOP3.NameFinite
import LTF.TOP3.NameEntryLift

/-! The canonical graph stays canonical at every image. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}

def SingleAt (k c : M) := ∀ i, le i k →
  ∃ y, G.Reads mem c (beta i) y ∧ ∀ z, G.Reads mem c (beta i) z → z = y

theorem TableOf.single (g : TableOf F k c) : SingleAt k c :=
  fun i l => ⟨_,g.1 i l,fun _ e => g.read e⟩

theorem TableOf.move (g : TableOf F k c) (l₀ : lt (num 0) h) (hs : lt h s)
    (ok : Ok s u c) (row : Row T h j) (m : lt (T.action j u) s) :
    TableOf F k (push s t j c) := by
  constructor
  · intro i l
    have e := g.1 i l
    have o := entryDepth e ok.2
    have f := (moveEntry l₀ ok ⟨ok.1,o.1⟩ ⟨ok.1,o.2⟩ row m).mp e
    rw [betaPush l₀ hs row,betaPush l₀ hs row] at f
    exact f
  intro w e
  have old := graphBounded ok.2 (g.1 _ (zero_le _))
  have f := faithful l₀ (lt_trans l₀ hs) row
  obtain ⟨z,r,t⟩ := old.inverse f (action l₀ ok row m).1 e
  obtain ⟨i,l,pair⟩ := g.2 z r
  have oz : Ok s u z := ⟨ok.1,old _ r⟩
  have o := orderedDepth pair oz.2
  have a := (moveOrdered l₀ oz ⟨ok.1,o.1⟩ ⟨ok.1,o.2⟩ row m).mp pair
  rw [betaPush l₀ hs row,betaPush l₀ hs row,push_eq t] at a
  exact ⟨i,l,a⟩

noncomputable def tableTest (L : Series T h H l) (p : lt (num 0) h)
    (d i : M) (F : M → M) (k : M) : Test (frame L p d) where
  holds w := ∃ c, Load w i c ∧ TableOf F k c
  stable := by
    rintro _ _ _ e ⟨c,x,g⟩
    exact ⟨_,x.stable e,g⟩
  cov := by
    rintro w y ⟨m,row,col,arg⟩ ⟨c,x,g⟩
    have small := y.front.bound (zero_le _)
    rw [col] at small
    exact ⟨_,x.move row small arg,g.move p (startLow w) x.ok row small⟩

#print axioms TableOf.move
#print axioms tableTest
end LTF.TOP3.Command.Names.Recursion
