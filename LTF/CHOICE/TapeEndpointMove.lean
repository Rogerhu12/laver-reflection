import LTF.CHOICE.TapeEndpoint
import LTF.CHOICE.TapeTransferStage
import LTF.CHOICE.TapeLift

namespace LTF.CHOICE.Through
open G Collapse Collapse.Valuation
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {k m : X → Y} {P : Poset r} {R Q L : Poset s}
  {H : R.Cond → Prop} {K : Q.Cond → Prop} {G : L.Cond → Prop}
  {A : Base r} {B : Base s} {d : Y} {a o : X}
  {C : R.Context H} {D : Q.Context K} {J : L.Context G}

theorem move {H : P.Cond → Prop} (E : P.Context H) (A : Base r) (B : Base s)
    (N : Initial r s k) (M : Elementary r s m) (graph : Restricted r s k m)
    (ord : Ordinal r a) (ord' : Ordinal s (m a))
    (low : s (k o) (k a)) (high : s (k a) (m a))
    {c : Y} (lim : Limit s c) (small : s c (k a))
    (numbers : ∀ y, J.mem y (J.check B (k o)) ↔ LTF.B.ArithGraph.InOmega J.mem y)
    (fix : ∀ x, r x o → m x = k x)
    (lift : Endpoint D B J (m a))
    {i : E.Universe → J.Universe} (I : Initial E.mem J.mem i)
    (ci : ∀ x, i (E.check A x) = J.check B (k x))
    (si : i ((E.base A).stage (E.check A a)) = (J.base B).stage (J.check B (k a)))
    (reg : Regular J.mem (J.check B (k a))) {F : J.Universe}
    (vi : ∀ x, i (E.eval x) = val (J.base B) F (J.check B (k x)))
    {h : E.Universe → D.Universe} (elem : Elementary E.mem D.mem h)
    (names : ∀ x, h (E.eval x) = D.eval (m x))
    (check : ∀ x, h (E.check A x) = D.check B (m x)) :
    ∃ e, Internal.Elementary J.mem (TOP2.internalForms J.mem) (J.check B (k o)) e
      ((J.base B).stage (J.check B (k a))) ((J.base B).stage (J.check B (m a))) ∧
      ∀ x, r x a → Reads J.mem e (J.check B (k x)) (J.check B (m x)) := by
  obtain ⟨reg',j,T,cj,sj,G,vj⟩ := lift
  let V := (E.base A).stage (E.check A a)
  have oa := E.checkOrdinal A a ord
  have ob := D.checkOrdinal B (m a) ord'
  have sh : j (h V) = (J.base B).stage (J.check B (m a)) := by
    have stage : RankStage D.mem (h (E.check A a)) (h V) :=
      ((elem.asTV V).levelAt _ _).mp ((E.base A).stageAt oa)
    rw [check] at stage
    rw [(D.base B).stageEq ob stage,sj]
  have old (n) (mn : J.mem (i n) (J.check B (k o))) : j (h n) = i n := by
    rw [← ci] at mn
    obtain ⟨x,mx,rfl⟩ := (initialTrace (E.initial A) _ _).mp ((I.edge _ _).mpr mn)
    rw [check,cj,ci,fix x mx]
  obtain ⟨e,f,act⟩ := graph.evalAt (J.base B) N (J.initial B) E D I T elem names vi vj V
  have view : View E.mem D.mem J.mem i j h (J.check B (k o)) (J.check B (k a))
      (J.check B (m a)) e V :=
    ⟨E.base A,D.base B,J.base B,I,T,elem,reg,reg',si,sh,((J.initial B).edge _ _).mp low,
      ((J.initial B).edge _ _).mp high,numbers,old,f,act⟩
  refine ⟨e,?_,?_⟩
  · have v := view.internal (J.checkLimit B c lim) (((J.initial B).edge _ _).mp small)
    change i V = _ at si
    rwa [si,sh] at v
  intro x mx
  have q := act _ (ordinalLow (E.base A) oa (((E.initial A).edge _ _).mp mx))
  rwa [ci,check,cj] at q

#print axioms move
end LTF.CHOICE.Through
