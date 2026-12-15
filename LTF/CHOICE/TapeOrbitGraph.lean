import LTF.CHOICE.TapeOrbitCritical
import LTF.CHOICE.TapeEndpointUpper
import LTF.CHOICE.CollapseOmega

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator Collapse
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d m : M} (O : Orbit w k (S d))
  {P Q L : Poset (O.rel (S d))} {H : P.Cond → Prop} {K : Q.Cond → Prop}
  {G : L.Cond → Prop} (C : P.Context H) (D : Q.Context K) (J : L.Context G)
  (B : Base (O.rel (S d)))

theorem upperGraph (h : lt (S (S m)) d)
    (small : O.rel (S d) P.base (B.stage (O.levelIn (lt_succ_self d) (le_refl _))))
    (order : O.rel (S d) P.graph (B.stage (O.levelIn (lt_succ_self d) (le_refl _))))
    (baseMoved : Reads w.mem O.f P.base.val Q.base.val)
    (orderMoved : Reads w.mem O.f P.graph.val Q.graph.val)
    (incl : ∀ p, H p → ∃ q, K q ∧ Reads w.mem O.f p.val.val q.val.val)
    (first : Through.Endpoint C B J
      (O.levelIn (lt_trans (lt_succ_self (S m)) (lt_trans h (lt_succ_self d))) (le_refl _)))
    (second : Through.Endpoint D B J (O.levelIn (lt_trans h (lt_succ_self d)) (le_refl _)))
    (numbers : ∀ y, J.mem y (J.check B (O.omega (le_refl _))) ↔ LTF.B.ArithGraph.InOmega J.mem y) :
    ∃ e, Internal.Elementary J.mem (TOP2.internalForms J.mem) (J.check B (O.omega (le_refl _))) e
      ((J.base B).stage (J.check B
        (O.levelIn (lt_trans (lt_succ_self (S m)) (lt_trans h (lt_succ_self d))) (le_refl _))))
      ((J.base B).stage (J.check B (O.levelIn (lt_trans h (lt_succ_self d)) (le_refl _)))) ∧
      ∀ x y : O.Layer (S d), w.mem x.val (O.point (S m)) → Reads w.mem O.f x.val y.val →
        Reads J.mem e (J.check B x) (J.check B y) := by
  have step := lt_succ_self d
  have top := le_refl (S d)
  have before := le_of_lt step
  have l := lt_trans (lt_succ_self (S m)) h
  let k' := O.embed before top
  let a := O.levelIn l before
  let b := O.levelIn (lt_trans h step) top
  let o := O.omega before
  obtain ⟨g,M,read⟩ := O.shift step
  have eq : g a = b := Subtype.ext (single O.E.maps (read a) (O.step _ (lt_trans l step)))
  have move (x : O.Layer d) (y : O.Layer (S d)) (r : Reads w.mem O.f x.val y.val) : g x = y :=
    Subtype.ext (single O.E.maps (read x) r)
  have fix (x) (mx : O.rel d x o) : g x = k' x := by
    apply Subtype.ext
    apply O.shiftFixed step g read x
    exact (O.stageBound (zero_le _)).closed _ (O.omega (zero_le _)).property _ mx
  have point : Through.Endpoint D B J (g a) := by rw [eq]; exact second
  have ord : Ordinal (O.rel (S d)) (g a) := by
    rw [eq]
    exact (O.levelLimit (lt_trans h step) top).1
  have less : O.rel (S d) (k' a) (g a) := by rw [eq]; exact O.grows (lt_trans l step)
  have ran := O.layerRange step top B
  obtain ⟨x,hx⟩ := (ran _).mp small
  obtain ⟨y,hy⟩ := (ran _).mp order
  have bm : g x = Q.base := move x _ (by
    change Reads w.mem O.f (k' x).val _
    rw [show k' x = _ from hx]
    exact baseMoved)
  have om : g y = Q.graph := move y _ (by
    change Reads w.mem O.f (k' y).val _
    rw [show k' y = _ from hy]
    exact orderMoved)
  have inc (u) (p : P.Cond) (ep : k' u = p.val) (hp : H p) : ∃ q, K q ∧ g u = q.val := by
    obtain ⟨q,kq,mv⟩ := incl p hp
    rw [← ep] at mv
    exact ⟨q,kq,move u _ mv⟩
  obtain ⟨e,E,act⟩ := Through.upper (a := a) (o := o) (O.layerBase before) B
    (O.layerInitial before top) M (O.layerRestriction step g M read)
    (O.levelLimit step top) ran (O.levelStrong step top B) (O.ascending l before)
    (O.levelLimit l before).1 ord (O.large (le_of_lt (lt_trans l step))) less
    (O.levelLimit (lt_trans (zero_lt_succ m) (lt_trans l step)) top)
    (O.ascending (zero_lt_succ m) (le_of_lt (lt_trans l step))) numbers fix first point
    ⟨x,hx,bm⟩ ⟨y,hy,om⟩ inc
  rw [eq] at E
  refine ⟨e,E,?_⟩
  intro x y mx q
  let u : O.Layer d := ⟨x.val,(O.stageBound before).closed _ a.property _ mx⟩
  have v := act u mx
  rwa [move u y q] at v

#print axioms upperGraph
end LTF.CHOICE.Orbit
