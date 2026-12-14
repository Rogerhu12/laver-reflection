import LTF.SUPPLY.TranslatePositive
import LTF.SUPPLY.TranslateFinite

/-! Negative localized graphs are read by testing the actual copied
name in the positive universal. No selected witness is required. -/
namespace LTF.SUPPLY.TranslateNegative
open LTF.A.Model LTF.H6
open LTF.H6.History (beta)
open LTF.H6.Binders (Pos)
open LTF.H6.Assignment (Admissible Change)
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Tower (names selector)
open LTF.H6.Choice (chart)
open LTF.I.Translate.Internal
open LTF.SUPPLY.TranslateFinite (Reflection)
open LTF.SUPPLY.TranslatePositive (high_ne_low)

variable {M : Type} [Ops M] [IsPA M]
variable {a d e u x y z p q r i j v w : M}

def Neg (p e : M) := Free.Negative (names (num 0)) (chart selector) p e

theorem existsInstance (no : Neg (someAt i p) e)
    (dx : names (num 0) x) (next : Choice.Next e i x u) : Neg p u :=
  Free.negativeOfNeg (Free.positiveInstance (Free.positiveOfNeg no) dx next)

theorem conjunctionRight (no : Neg (conj p q) e) (yes : Pos p e) : Neg q e :=
  Free.negativeOfNeg (Free.mpAt yes (Free.positiveOfNeg no))

theorem localize (i : Nat) (ne : z ≠ num i)
    (adm : Admissible (names (num 0)) e) (hx : Lookup e z x)
    (no : Neg (loc i z p) e) :
    ∃ u, Admissible (names (num 0)) u ∧ Change e (num i) x u ∧
      Lookup u (num i) x ∧ Neg p u := by
  obtain ⟨u,next⟩ := Choice.nextExists e (num i) x
  have dx := adm z x hx
  have body := existsInstance no dx next
  have old := next.1.2 z ne x hx
  have equal : Pos (bin 0 (num i) z) u := (Free.equality next.1.1 old).1.mpr rfl
  exact ⟨u,Assignment.preserves adm dx next.1,next.1,next.1.1,
    conjunctionRight body equal⟩

theorem zero (adm : Admissible (names (num 0)) e) (hx : Lookup e (num 0) x)
    (no : Neg (num (B.nm 0 0).code) e) : x ≠ beta (num 0) := by
  intro eq
  obtain ⟨θ,matchE⟩ := Binders.assignmentAt adm
  have absent := (Free.Sound.soundBoth (B.nm 0 0) matchE).2 no
  rw [B.holds_nm] at absent
  have value : (θ 0).val = beta (num 0) := (Diagonal.unique (matchE 0) hx).trans eq
  have object : θ 0 = Omega.numeral (num 0) (num 0) := Subtype.ext value
  apply absent
  rw [object]
  exact Omega.zero _

theorem successor (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (num 0) x) (hy : Lookup e (num 1) y)
    (eq : x = beta v) (no : Neg (num (B.succAt 0 1).code) e) :
    y ≠ beta (S v) := by
  intro last
  obtain ⟨θ,matchE⟩ := Binders.assignmentAt adm
  have absent := (Free.Sound.soundBoth (B.succAt 0 1) matchE).2 no
  rw [B.holds_succAt] at absent
  have first : θ 0 = Omega.numeral (num 0) v :=
    Subtype.ext ((Diagonal.unique (matchE 0) hx).trans eq)
  have final : θ 1 = Omega.numeral (num 0) (S v) :=
    Subtype.ext ((Diagonal.unique (matchE 1) hy).trans last)
  apply absent
  rw [first,final]
  exact Omega.step _ _

theorem localizeThree (g : B.ArithGraph.Ternary) (i j k : M)
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (high i) x) (hy : Lookup e (high j) y)
    (hz : Lookup e (high k) z)
    (no : Neg (loc 0 (high i) (loc 1 (high j)
      (loc 2 (high k) (num (g (j := 3) 0 1 2).body.code)))) e) :
    ∃ u, Admissible (names (num 0)) u ∧ Lookup u (num 0) x ∧
      Lookup u (num 1) y ∧ Lookup u (num 2) z ∧
      Neg (num (g (j := 3) 0 1 2).body.code) u := by
  obtain ⟨u,du,cu,xu,pu⟩ := localize 0 (high_ne_low i 0 (by decide)) adm hx no
  have yu := cu.2 _ (high_ne_low j 0 (by decide)) _ hy
  have zu := cu.2 _ (high_ne_low k 0 (by decide)) _ hz
  obtain ⟨v,dv,cv,yv,pv⟩ := localize 1 (high_ne_low j 1 (by decide)) du yu pu
  have xv := cv.2 (num 0) (fun eq => Nat.zero_ne_one (num_inj.mp eq)) x xu
  have zv := cv.2 _ (high_ne_low k 1 (by decide)) _ zu
  obtain ⟨w,dw,cw,zw,pw⟩ := localize 2 (high_ne_low k 2 (by decide)) dv zv pv
  have xw := cw.2 (num 0) (fun eq => (by omega : (0 : Nat) ≠ 2) (num_inj.mp eq)) x xv
  have yw := cw.2 (num 1) (fun eq => (by omega : (1 : Nat) ≠ 2) (num_inj.mp eq)) y yv
  exact ⟨w,dw,xw,yw,zw,pw⟩

theorem successorKernel (i j v : M)
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (high j) (beta v)) (hy : Lookup e (high i) y) :
    Reflection (loc 0 (high j) (loc 1 (high i) (num (B.succAt 0 1).code))) e
      (y = beta (S v)) := by
  constructor
  · intro yes
    obtain ⟨u,du,cu,xu,pu⟩ := TranslatePositive.localize 0 (high_ne_low j 0 (by decide)) adm hx yes
    have yu := cu.2 _ (high_ne_low i 0 (by decide)) _ hy
    obtain ⟨w,dw,cw,yw,pw⟩ := TranslatePositive.localize 1 (high_ne_low i 1 (by decide)) du yu pu
    have xw := cw.2 (num 0) (fun eq => Nat.zero_ne_one (num_inj.mp eq)) _ xu
    exact TranslatePositive.positiveSucc dw xw yw rfl pw
  · intro no
    obtain ⟨u,du,cu,xu,pu⟩ := localize 0 (high_ne_low j 0 (by decide)) adm hx no
    have yu := cu.2 _ (high_ne_low i 0 (by decide)) _ hy
    obtain ⟨w,dw,cw,yw,pw⟩ := localize 1 (high_ne_low i 1 (by decide)) du yu pu
    have xw := cw.2 (num 0) (fun eq => Nat.zero_ne_one (num_inj.mp eq)) _ xu
    exact successor dw xw yw rfl pw

def Kernel (g : B.ArithGraph.Ternary) (f : M → M → M) :=
  ∀ e x y z v w, Admissible (names (num 0)) e →
    Lookup e (num 0) x → Lookup e (num 1) y → Lookup e (num 2) z →
    x = beta v → y = beta w →
    Reflection (num (g (j := 3) 0 1 2).body.code) e (z = beta (f v w))

theorem Kernel.positive {g : B.ArithGraph.Ternary} {f : M → M → M}
    (h : Kernel g f) : TranslatePositive.Kernel g f :=
  fun e x y z v w adm hx hy hz ex ey => (h e x y z v w adm hx hy hz ex ey).1

theorem kernelThree {g : B.ArithGraph.Ternary} {f : M → M → M}
    (kernel : Kernel g f) (i j k v w : M)
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (high i) (beta v)) (hy : Lookup e (high j) (beta w))
    (hz : Lookup e (high k) z) :
    Reflection (loc 0 (high i) (loc 1 (high j)
      (loc 2 (high k) (num (g (j := 3) 0 1 2).body.code)))) e
      (z = beta (f v w)) := by
  constructor
  · intro yes
    obtain ⟨u,du,ux,uy,uz,pu⟩ := TranslatePositive.localizeThree g i j k adm hx hy hz yes
    exact (kernel u _ _ _ v w du ux uy uz rfl rfl).1 pu
  · intro no
    obtain ⟨u,du,ux,uy,uz,pu⟩ := localizeThree g i j k adm hx hy hz no
    exact (kernel u _ _ _ v w du ux uy uz rfl rfl).2 pu

#print axioms existsInstance
#print axioms localize
#print axioms kernelThree
end LTF.SUPPLY.TranslateNegative
