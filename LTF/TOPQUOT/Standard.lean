import LTF.TOPQUOT.Move

/-! Standard formulas can be tested with arbitrary external free
parameters by realizing the finitely many slots in their bound. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.B.Fm (Holds setAt holds_congr lt_bound)
open LTF.B.ZFHelpers (iffF)

theorem fill (w : World M X) (P : X → Prop) (base : P (w.read (num 1)))
    (θ : Nat → X) (good : ∀ i, P (θ i)) (n : Nat) :
    ∃ e, (∀ j, P (w.value e j)) ∧ ∀ i, i < n → w.env e i = θ i := by
  induction n with
  | zero =>
    refine ⟨num 0,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    intro j
    rw [w.ofLookup (Assignment.nilValue _)]
    exact base
  | succ n ih =>
    obtain ⟨e,ok,k⟩ := ih
    refine ⟨w.put e (num n) (θ n),?_,?_⟩
    · intro i
      by_cases same : i = num n
      · rw [same,w.here]
        exact good n
      rw [w.other _ _ same]
      exact ok i
    intro i h
    rw [w.changeAt]
    by_cases eq : i = n
    · simp [setAt,eq]
    simp only [setAt,eq,ite_false]
    exact k i (by omega)

theorem fixed {w : World M X} {v : World M Y} {h : X → Y} (element : Elementary w v h)
    (p : B.Fm) (θ : Nat → X) :
    Holds w.mem θ p ↔ Holds v.mem (h ∘ θ) p := by
  obtain ⟨e,_,ag⟩ := fill w (fun _ => True) trivial θ (fun _ => trivial) (p.bound id)
  obtain ⟨f,rel⟩ := element.assignments e
  have l : Holds w.mem (w.env e) p ↔ Holds w.mem θ p :=
    holds_congr p (fun i hi => ag i (lt_bound id hi))
  have r : Holds v.mem (v.env f) p ↔ Holds v.mem (h ∘ θ) p :=
    holds_congr p (fun i hi => (rel (num i)).trans (congrArg h (ag i (lt_bound id hi))))
  exact l.symm.trans ((w.standard p e).symm.trans
    ((element.transfer (wfNumeral p) rel).trans ((v.standard p f).trans r)))

def FullSub (r : X → X → Prop) (a : X) :=
  ∀ y, r y a → ∀ z, G.Sub r z y → r z a

def PowerRows (r : X → X → Prop) :=
  ∀ a, G.Row r (fun z => G.Sub r z a)

namespace Segment
variable {w : World M X} {a : X} (s : Segment w a)
include s

theorem reflects (p : B.Fm) (θ : Nat → X) (old : ∀ i, w.mem (θ i) a)
    (hit : ∃ z, Holds w.mem (setAt θ 0 z) p) :
    ∃ z, w.mem z a ∧ Holds w.mem (setAt θ 0 z) p := by
  obtain ⟨e,low,k⟩ := fill w (fun x => w.mem x a) s.base θ old (p.bound id)
  have atArg (z : X) : w.atSlot (num p.code) e (num 0) z ↔
      Holds w.mem (setAt θ 0 z) p := by
    rw [World.atSlot,w.standard,w.changeAt]
    apply holds_congr
    intro i hi
    by_cases he : i = 0
    · simp [setAt,he]
    simp only [setAt,he,ite_false]
    exact k i (lt_bound id hi)
  obtain ⟨y,h⟩ := hit
  obtain ⟨z,hz,t⟩ := s.tv _ _ _ (wfNumeral p) low ⟨y,(atArg y).mpr h⟩
  exact ⟨z,hz,(atArg z).mp t⟩

theorem full (power : PowerRows w.mem) : FullSub w.mem a := by
  intro y hy z sub
  let p := B.Fm.all 2 (iffF (.mem 2 0) (.all 3 (.imp (.mem 3 2) (.mem 3 1))))
  have spec (b : X) : Holds w.mem (setAt (fun _ => y) 0 b) p ↔
      ∀ x, w.mem x b ↔ G.Sub w.mem x y := by
    simp [p,B.holds_iffF,B.Fm.Holds,B.Fm.setAt,G.Sub]
  obtain ⟨c,hc⟩ := power y
  obtain ⟨b,hb,row⟩ := s.reflects p (fun _ => y) (fun _ => hy) ⟨c,(spec c).mpr hc⟩
  exact s.closed b hb z (((spec b).mp row z).mpr sub)

noncomputable def down (power : PowerRows w.mem) :
    Initial (w.part a s.base s.witnesses) w :=
  w.initial a s.base s.witnesses s.closed (s.full power)

theorem zf (ambient : Ambient w) (power : PowerRows w.mem) :
    (w.part a s.base s.witnesses).ZF :=
  (s.down power).zf ambient

end Segment
#print axioms fixed
#print axioms Segment.zf
end LTF.TOPQUOT
