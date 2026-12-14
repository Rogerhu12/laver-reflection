import LTF.TOP3.NameSingle

/-! Test predicates used on all images of the current world.
Only the bound of the numerical interval is fixed. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}
variable {c e o m : M} {F : M → M}
namespace Recursion

def uniqueTest (L : Series T h H l) (p : lt (num 0) h) (d i j a : M) :
    Test (frame L p d) where
  holds w := ∃ c x y, Load w i c ∧ Load w j x ∧ Load w a y ∧ UniqueValue c x y
  stable := by
    rintro _ _ _ e ⟨c,x,y,a,b,g,q⟩
    exact ⟨_,_,_,a.stable e,b.stable e,g.stable e,q⟩
  cov := by
    rintro w z ⟨m,row,col,arg⟩ ⟨c,x,y,a,b,g,q⟩
    have small := z.front.bound (zero_le _)
    rw [col] at small
    exact ⟨_,_,_,a.move row small arg,b.move row small arg,g.move row small arg,
      (moveUnique p a.ok b.ok g.ok row small).mp q⟩

def failedTest (L : Series T h H l) (p : lt (num 0) h) (d i j : M) :
    Test (frame L p d) where
  holds w := ∃ c x, Load w i c ∧ Load w j x ∧ ¬ HasOne c x
  stable := by
    rintro _ _ _ e ⟨c,x,a,b,q⟩
    exact ⟨_,_,a.stable e,b.stable e,q⟩
  cov := by
    rintro w z ⟨m,row,col,arg⟩ ⟨c,x,a,b,q⟩
    have small := z.front.bound (zero_le _)
    rw [col] at small
    exact ⟨_,_,a.move row small arg,b.move row small arg,
      fun new => q ((moveHasOne p a.ok b.ok row small).mpr new)⟩

def singleTest (L : Series T h H l) (p : lt (num 0) h) (d i j k : M) :
    Test (frame L p d) where
  holds w := ∃ c, Load w i c ∧ Load w j (beta k) ∧ SingleAt k c
  stable := by
    rintro _ _ _ e ⟨c,a,b,q⟩
    exact ⟨_,a.stable e,b.stable e,q⟩
  cov := by
    rintro w z ⟨m,row,col,arg⟩ ⟨c,a,b,q⟩
    have small := z.front.bound (zero_le _)
    rw [col] at small
    have g := b.move row small arg
    rw [betaPush p (startLow w) row] at g
    exact ⟨_,a.move row small arg,g,moveSingle p (startLow w) a.ok b.ok row small q⟩

#print axioms singleTest
end Recursion
end LTF.TOP3.Command.Names
