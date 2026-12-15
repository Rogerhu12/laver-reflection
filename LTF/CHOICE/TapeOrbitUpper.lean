import LTF.CHOICE.TapeOrbitGraph

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator Collapse
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d m : M} (O : Orbit w k (S d))
  {P Q L : Poset (O.rel (S d))} {H : P.Cond → Prop} {K : Q.Cond → Prop}
  {G : L.Cond → Prop} (C : P.Context H) (D : Q.Context K) (J : L.Context G)
  (B : Base (O.rel (S d)))

theorem upper (h : lt (S (S m)) d)
    (small : O.rel (S d) P.base (B.stage (O.levelIn (lt_succ_self d) (le_refl _))))
    (order : O.rel (S d) P.graph (B.stage (O.levelIn (lt_succ_self d) (le_refl _))))
    (baseMoved : Reads w.mem O.f P.base.val Q.base.val)
    (orderMoved : Reads w.mem O.f P.graph.val Q.graph.val)
    (incl : ∀ p, H p → ∃ q, K q ∧ Reads w.mem O.f p.val.val q.val.val)
    (first : Through.Endpoint C B J
      (O.levelIn (lt_trans (lt_succ_self (S m)) (lt_trans h (lt_succ_self d))) (le_refl _)))
    (second : Through.Endpoint D B J (O.levelIn (lt_trans h (lt_succ_self d)) (le_refl _)))
    (u : (O.model (le_refl (S d))).NumberOps) :
    Scheme.Below J.mem (J.check B (O.levelIn (lt_succ_self d) (le_refl _)))
      (J.check B (u.number m)) := by
  have top := le_refl (S d)
  have step := lt_succ_self d
  have b := lt_trans h step
  have a := lt_trans (lt_succ_self (S m)) b
  obtain ⟨_,ind⟩ := O.layerInf top
  have num := (checkedReady J B ind (O.levelOmega top)).1
  have nat (y) := (num y).trans (naturalIff (J.base B)
    ⟨_,Arithmetic.sendInductive (J.initial B) ind⟩ y)
  obtain ⟨e,E,act⟩ := O.upperGraph C D J B h small order baseMoved orderMoved incl first second nat
  have lu := J.checkLimit B _ (O.levelLimit a top)
  have lv := J.checkLimit B _ (O.levelLimit b top)
  have hi := lt_trans (lt_succ.mpr (succ_le_of_lt (zero_lt_succ m))) b
  have crit := O.checkedCritical (J.initial B) u a hi E.1 act
  have old : O.rel (S d) (u.number m) (O.omega top) := by
    change w.mem (u.number m).val O.D.omega
    rw [← O.copied top u]
    exact O.traceNatural m
  exact ⟨(num _).mp (((J.initial B).edge _ _).mp old),_,_,_,num,lu,lv,
    ((J.initial B).edge _ _).mp (O.large (le_of_lt a)),
    ((J.initial B).edge _ _).mp (O.grows a),
    ((J.initial B).edge _ _).mp (O.ascending h (le_of_lt step)),
    _,_,e,(J.base B).stageAt lu.1,(J.base B).stageAt lv.1,E,crit⟩

#print axioms upper
end LTF.CHOICE.Orbit
