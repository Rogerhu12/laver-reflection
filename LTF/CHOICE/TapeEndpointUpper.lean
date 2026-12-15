import LTF.CHOICE.TapeEndpointMove

namespace LTF.CHOICE.Through
open G Collapse Collapse.Valuation
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {k m : X → Y} {P : Poset r} {R Q L : Poset s}
  {H : R.Cond → Prop} {K : Q.Cond → Prop} {G : L.Cond → Prop}
  {A : Base r} {B : Base s} {d : Y} {a o : X}
  {C : R.Context H} {D : Q.Context K} {J : L.Context G}

theorem upper (A : Base r) (B : Base s)
    (N : Initial r s k) (M : Elementary r s m) (graph : Restricted r s k m)
    (lim : Limit s d) (ran : ∀ y, s y (B.stage d) ↔ ∃ x, k x = y)
    (reg : ∀ y, s y (B.stage d) → RegularOn s y d) (ad : s (k a) d)
    (ord : Ordinal r a) (ord' : Ordinal s (m a))
    (low : s (k o) (k a)) (high : s (k a) (m a))
    {c : Y} (lim' : Limit s c) (small : s c (k a))
    (numbers : ∀ y, J.mem y (J.check B (k o)) ↔ LTF.B.ArithGraph.InOmega J.mem y)
    (fix : ∀ x, r x o → m x = k x)
    (first : Endpoint C B J (k a)) (second : Endpoint D B J (m a))
    (base : ∃ x, k x = R.base ∧ m x = Q.base)
    (order : ∃ x, k x = R.graph ∧ m x = Q.graph)
    (incl : ∀ x, ∀ p : R.Cond, k x = p.val → H p → ∃ q : Q.Cond, K q ∧ m x = q.val) :
    ∃ e, Internal.Elementary J.mem (TOP2.internalForms J.mem) (J.check B (k o)) e
      ((J.base B).stage (J.check B (k a))) ((J.base B).stage (J.check B (m a))) ∧
      ∀ x, r x a → Reads J.mem e (J.check B (k x)) (J.check B (m x)) := by
  obtain ⟨x,l,p⟩ := base
  obtain ⟨y,t,q⟩ := order
  obtain ⟨P,u⟩ := carriesOfLow N R ⟨x,l⟩ ⟨y,t⟩
  have b : m P.base = Q.base := (congrArg m (N.inject _ _ (u.base.trans l.symm))).trans p
  have g : m P.graph = Q.graph := (congrArg m (N.inject _ _ (u.graph.trans t.symm))).trans q
  have E := u.context A.toSets C
  obtain ⟨i,I,ci,si,F,vi⟩ := first.restrict A u E lim ran reg ord ad
  obtain ⟨h,v,z,w⟩ := M.liftExtension A B E D b g
    (fun p hp => incl p.val (u.send p) rfl hp)
  exact move E A B N M graph ord ord' low high lim' small numbers fix second I ci si
    first.1 vi z v w

#print axioms upper
end LTF.CHOICE.Through
