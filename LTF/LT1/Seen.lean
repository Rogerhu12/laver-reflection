import LTF.E.ActionLaws
import LTF.E.VisitCode
import LTF.G.UnitCode

/-! Taking the visit directly from E's two-prefix formula avoids
a second transport of the 144-step walk. Only the last two hits
need a table law. A hit by row zero has identical endpoints. -/
namespace LTF.LT1
open Laver.Arith (Form Term)
open LTF.A.Model
open LTF.E.Coded (hitsF pathF pathSteps stepF digitLessF withDigit visitRowF visitBody visitF)
open LTF.E.Coded.PAQuery
open LTF.G.UnitPA.Coded (tests visitTest walk edgeF movedPrefix samePrefix)
open LTF.D.Internal (hitF)
open LTF.D.Internal.Supply (radix)

set_option maxRecDepth 4096

variable {R : Type} [Ops R] {n : Nat}

private theorem testAnd (ρ : Fin n → R) (p : Form n) (ps : List (Form n)) :
    sat ρ (tests (p :: ps)) ↔ sat ρ p ∧ sat ρ (tests ps) := sat_and ρ p (tests ps)

private theorem testEnd (ρ : Fin n → R) : sat ρ (tests []) :=
  Eq.refl (num 0 : R)

private theorem stepEdge (ρ : Fin n → R) (s h t x y : Term n)
    (e : sat ρ (stepF h s t x y)) : sat ρ (edgeF s h t x y) := by
  rw [stepF,sat_and,sat_and] at e
  simp only [edgeF,testAnd]
  exact ⟨e.1,e.2.1,e.2.2,testEnd _⟩

private theorem walkAt (ρ : Fin n → R) (s h t c u y : Term n)
    (p : sat ρ (pathF s h t c u y)) : sat ρ (walk s h t y c u) := by
  rw [pathF,sat_and,sat_and] at p
  obtain ⟨first,chain,last⟩ := p
  simp only [walk,testAnd]
  refine ⟨?_,?_,?_,testEnd _⟩
  · rw [withDigit,sat_ex] at first
    obtain ⟨v,hv⟩ := first
    rw [sat_and] at hv
    rw [sat_ex]
    exact ⟨v,(sat_and ..).mpr ⟨hv.1,stepEdge _ _ _ _ _ _ hv.2⟩⟩
  · rw [pathSteps,sat_below] at chain
    rw [sat_below]
    intro i hi
    obtain ⟨a,b,ha,hb,ab⟩ := (sat_adjacent ..).mp (chain i hi)
    rw [sat_adjacent]
    exact ⟨a,b,ha,hb,stepEdge _ _ _ _ _ _ ab⟩
  · simp only [withDigit,digitLessF,sat_ex,sat_and] at last
    obtain ⟨v,hv,a,b,ha,hb,l⟩ := last
    simp only [sat_ex,testAnd]
    simp only [sat_read,val_lift,val,sat] at hv ha hb l ⊢
    exact ⟨v,a,b,hv,ha,hb,l,testEnd _⟩

variable [IsPA R]

private theorem fixedHits (ρ : Fin n → R) (s t x y : Term n)
    (L : ActionLaws (val ρ s) (val ρ t))
    (p : sat ρ (hitsF s t (.num 0) x y 1)) :
    sat ρ (samePrefix s x y) := by
  rw [hitsF,sat_below] at p
  rw [samePrefix,sat_below]
  intro i hi
  have u := p i hi
  simp only [hitF,sat_ex,sat_and,sat_read,sat_action,val_lift,val,ext_zero,ext_succ] at u
  obtain ⟨a,b,ha,hb,e⟩ := u
  have eq := ((L.act_def (two_pow_pos _) a b).mp e).2.2
  have ab : a = b := (L.act_zero (le_of_lt ha.1)).symm.trans eq
  subst b
  simp only [sat_ex,sat_and,sat_read,val_lift,val]
  exact ⟨a,ha,hb⟩

/-- The output variables are the original A,C,Y in the original
order. The row w and both source columns are unchanged. -/
theorem seenTest (ρ : Fin n → R) (s h t d o p k v w : Term n)
    (L : ActionLaws (val ρ s) (val ρ t))
    (e : sat ρ (visitF s h t d o p k v w)) :
    ∃ A C Y, sat (ext Y (ext C (ext A ρ))) (visitTest
      s.lift.lift.lift h.lift.lift.lift t.lift.lift.lift d.lift.lift.lift
      o.lift.lift.lift p.lift.lift.lift k.lift.lift.lift v.lift.lift.lift
      w.lift.lift.lift (.var 2) (.var 1) (.var 0)) := by
  rw [visitF,sat_and] at e
  obtain ⟨row,body⟩ := e
  simp only [visitRowF,withDigit,sat_and,sat_ex,sat_read,sat_fixes,sat,
    D.Internal.two,Laver.Arith.next,val_lift,val] at row
  simp only [sat_ex,visitBody,sat_and] at body
  obtain ⟨A,C,Y,base,old,path,left,right,head⟩ := body
  refine ⟨A,C,Y,?_⟩
  simp only [visitTest,testAnd]
  refine ⟨?_,?_,?_,stepEdge _ _ _ _ _ _ base,stepEdge _ _ _ _ _ _ old,
    walkAt _ _ _ _ _ _ _ path,left,right,fixedHits _ _ _ _ _ ?_ head,testEnd _⟩
  · simp only [sat,D.Internal.two,val_lift,val]
    exact row.1
  · simp only [sat_ex,sat_and,sat_read,sat_fixes,Laver.Arith.next,val_lift,val]
    exact row.2.2
  · simp only [sat_fixes,val_lift]
    exact row.2.1
  · simp only [val_lift]
    exact L

#print axioms seenTest
end LTF.LT1