import LTF.TOPQUOT.RawWorld

/-! Binary tests at arbitrary internal indices. When the second argument
already occupies slot zero, use the reversed test. Otherwise write zero
first and one second. This also covers coincident source arguments. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.RULES.RawTree

structure Binary where
  direct : B.Fm
  reverse : B.Fm

def Binary.Reads (t : Binary) (w : World M X) (R : X → X → Prop) :=
  (∀ e, w.holds (num t.direct.code) e ↔ R (w.value e (num 0)) (w.value e (num 1))) ∧
  (∀ e, w.holds (num t.reverse.code) e ↔ R (w.value e (num 1)) (w.value e (num 0)))

open Classical in
noncomputable def place (a i q : M) :=
  if i = a then q else someF a (conj (equal a i) q)

open Classical in
noncomputable def Binary.applyAt (t : Binary) (i j : M) :=
  if j = num 0 then place (num 1) i (num t.reverse.code)
  else place (num 0) i (place (num 1) j (num t.direct.code))

theorem wfPlace (a i : M) {q : M} (h : WF q) : WF (place a i q) := by
  unfold place
  split
  · exact h
  exact wfSome _ (wfConj (wfEqIntro _ _) h)

theorem Binary.formed (t : Binary) (i j : M) : WF (t.applyAt i j) := by
  unfold applyAt
  split
  · exact wfPlace _ _ (wfNumeral _)
  exact wfPlace _ _ (wfPlace _ _ (wfNumeral _))

theorem placeAt (w : World M X) (a i q e : M) {p : Prop}
    (spec : ∀ f, w.value f a = w.value e i → Off w.toNaming a e f → (w.holds q f ↔ p)) :
    w.holds (place a i q) e ↔ p := by
  by_cases same : i = a
  · subst i
    rw [place,if_pos rfl]
    exact spec e rfl (fun _ _ => rfl)
  rw [place,if_neg same,w.someAt]
  constructor
  · rintro ⟨x,hx⟩
    rw [w.conjAt,w.eqAt,w.other _ _ same] at hx
    exact (spec _ hx.1 (Off.ofChange _ (w.writes e a x))).mp hx.2
  intro h
  refine ⟨w.value e i,?_⟩
  rw [w.conjAt,w.eqAt,w.here,w.other _ _ same]
  exact ⟨rfl,(spec _ (w.here ..) (Off.ofChange _ (w.writes e a _))).mpr h⟩

theorem Binary.readAt {t : Binary} {w : World M X} {R : X → X → Prop}
    (spec : t.Reads w R) (i j e : M) :
    w.holds (t.applyAt i j) e ↔ R (w.value e i) (w.value e j) := by
  have ne : (num 0 : M) ≠ num 1 := fun h => Nat.zero_ne_one (num_inj.mp h)
  by_cases z : j = num 0
  · subst j
    rw [applyAt,if_pos rfl]
    apply placeAt
    intro f left off
    rw [spec.2,left,off _ ne]
  rw [applyAt,if_neg z]
  apply placeAt
  intro f left save
  apply placeAt
  intro g right keep
  rw [spec.1,keep _ ne,left,right,save _ z]

#print axioms Binary.readAt
end LTF.TOPQUOT
