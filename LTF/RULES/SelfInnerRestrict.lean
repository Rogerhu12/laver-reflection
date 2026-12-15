import LTF.RULES.SelfInner
import LTF.H6.FreeRestrict
import LTF.H6.Tower

/-! Descent for the corrected inner reading. Filtering out lost
assignments preserves the self-instantiation law at every body,
so the exact original successor-height restriction still works. -/
namespace LTF.RULES.SelfInner
open Laver.Arith LTF.A.Model LTF.H6
open LaverReflection (slot)
open Tower (names kept)
open Choice (chart)
variable {M : Type} [Ops M] [IsPA M] {p s u v e h c b : M}

theorem restore (l : Descent.Filter (names h) p u)
    (r : Descent.Filter (names h) s v)
    (d : Assignment.Admissible (names h) e) {k t : M}
    (a : Compatible u v k e t) : Compatible p s k e t :=
  ⟨Free.restore l r d a.1,a.2⟩

theorem keepBit (l : Descent.Filter (names h) p u)
    (r : Descent.Filter (names h) s v)
    (d : Assignment.Admissible (names h) e) {P : Prop}
    (a : Forces p s c e P) : Forces u v c e P :=
  fun t ok => a t (restore l r d ok)

theorem restrict {w : Form 4}
    (m : Mask (names (S h)) (chart (kept w)) b p s)
    (l : Descent.Filter (names h) p u) (r : Descent.Filter (names h) s v) :
    Mask (names h) (chart (kept w)) b u v := by
  intro c e hit
  have left := (l c e).mp
  have right := (r c e).mp
  have adm : Assignment.Admissible (names h) e :=
    hit.elim (fun z => (left z).2) (fun z => (right z).2)
  obtain ⟨kind,atms,bind⟩ :=
    m c e (hit.imp (fun z => (left z).1) (fun z => (right z).1))
  have atom {P : Prop} (a : Free.Asserts p s c e P) : Free.Asserts u v c e P :=
    ⟨fun z => a.1 (left z).1,fun z => a.2 (right z).1⟩
  refine ⟨kind,?_,?_⟩
  · intro i j x y fx fy
    obtain ⟨eq,rel⟩ := atms i j x y fx fy
    exact ⟨fun z => atom (eq z),fun z => atom (rel z)⟩
  · intro i y eq
    obtain ⟨pos,neg⟩ := bind i y eq
    constructor
    · intro z x test dx
      obtain ⟨f,d,a⟩ := pos (left z).1 x test (Names.inc dx)
      exact ⟨f,d,keepBit l r (Assignment.preserves adm dx d.1) a⟩
    · intro z
      obtain ⟨x,_,test,f,d,a⟩ := neg (right z).1
      have dx : names h x := ((Tower.keptAt w i y e x).mpr test).2 h adm
      exact ⟨x,dx,test,f,d,keepBit l r (Assignment.preserves adm dx d.1) a⟩

theorem lower {w : Form 4} {q : M}
    (a : Valid (names (S h)) (chart (kept w)) q) :
    Valid (names h) (chart (kept w)) q := by
  intro e he b
  have hu : Assignment.Admissible (names (S h)) e :=
    fun i x hx => Names.inc (he i x hx)
  obtain ⟨p,s,mask,k⟩ := a e hu b
  obtain ⟨u,lp⟩ := Descent.filterMask (Tower.defined h) p
  obtain ⟨v,rs⟩ := Descent.filterMask (Tower.defined h) s
  exact ⟨u,v,restrict mask lp rs,keepBit lp rs he k⟩

#print axioms lower
end LTF.RULES.SelfInner
