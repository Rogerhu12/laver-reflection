import LTF.DESCENT.Standard

/-! Two readings on the *same* arithmetic model. Inclusion transfers
one internal formula at a time. In particular there is no external
purity assumption on a nonstandard replacement matrix. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.DESCENT.World (unionBody powerBody sliceBody premise imageBody)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M X Y : Type} [Ops M] [IsPA M] {L : World M X} {U : World M Y}

def Related (L : World M X) (U : World M Y) (i : X → Y) (e f : M) :=
  ∀ k, U.value f k = i (L.value e k)

theorem Related.put {i : X → Y} {e f : M} (h : Related L U i e f) (k : M) (x : X) :
    Related L U i (L.put e k x) (U.put f k (i x)) := by
  intro l
  by_cases hl : l = k
  · subst l
    rw [L.here,U.here]
  rw [U.other _ _ hl,L.other _ _ hl,h]

structure Elementary (L : World M X) (U : World M Y) (i : X → Y) : Prop where
  assignments : ∀ e, ∃ f, Related L U i e f
  transfer : ∀ {q e f}, WF q → Related L U i e f → (L.holds q e ↔ U.holds q f)

structure Adjacent (L : World M X) (U : World M Y) where
  inc : X → Y
  element : Elementary L U inc
  trace : ∀ a y, U.mem y (inc a) ↔ ∃ x, L.mem x a ∧ inc x = y
  boundary : G.Row U.mem (fun y => ∃ x, inc x = y)
  ext : ∀ a b, (∀ x, U.mem x a ↔ U.mem x b) → a = b

theorem wfNumeral (p : B.Fm) : WF (num p.code : M) := by
  have h := sound (B.Raw.wf.ground (B.Raw.wf_code p)) (M := M) Fin.elim0
  rw [satGraph] at h
  exact h

theorem wfSlice {p : M} (n : M) (h : WF p) : WF (sliceBody n p) :=
  wfSome _ (wfAllIntro _ (wfEquiv (wfMemIntro _ _) (wfConj (wfMemIntro _ _) h)))

theorem wfPremise {p : M} (n : M) (h : WF p) : WF (premise n p) :=
  wfAllIntro _ (wfImpIntro (wfMemIntro _ _) (wfUniq n h))

theorem wfImage {p : M} (n : M) (h : WF p) : WF (imageBody n p) :=
  wfSome _ (wfAllIntro _ (wfEquiv (wfMemIntro _ _) (wfSome _ (wfConj (wfMemIntro _ _) h))))

namespace Adjacent
variable (d : Adjacent L U) {p e f : M}

theorem inj {x y : X} (h : d.inc x = d.inc y) : x = y := by
  obtain ⟨f,a⟩ := d.element.assignments (num 0)
  have b := d.element.transfer (wfEqIntro (num 0) (num 1))
    ((a.put (num 0) x).put (num 1) y)
  rw [L.eqAt,U.eqAt,L.here,U.here,L.other _ _ zeroOne,U.other _ _ zeroOne,L.here,U.here] at b
  exact b.mpr h

theorem edge (x y : X) : U.mem (d.inc x) (d.inc y) ↔ L.mem x y := by
  rw [d.trace]
  constructor
  · rintro ⟨u,p,h⟩
    exact d.inj h ▸ p
  exact fun h => ⟨x,h,rfl⟩

theorem binary (hp : WF p) (a : Related L U d.inc e f) (x y : X) :
    L.binary p e x y ↔ U.binary p f (d.inc x) (d.inc y) :=
  d.element.transfer hp ((a.put (num 0) x).put (num 1) y)

end Adjacent
end LTF.DESCENT
