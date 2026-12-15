import LTF.HUGE.Logic

/-! Conjunction and existential reasoning in the literal row checker.
Generalization is applied only to discharged, closed deductions. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.B.FromTape.Source
open LTF.Transfer.Tapes (close)
variable {M : Type} [Ops M] [IsPA M] {I : SchemeData M} {a b c : M}

theorem generalizeAt (x : M) (w : Typed I a) (p : TheoremAt I a) :
    TheoremAt I (allS x a) :=
  close (finite I) (.inr (.inl ⟨_,rfl,typedAt (w.all x),
    .inr (.inr (.inr (.inr ⟨x,a,p,rfl⟩)))⟩))

theorem distribute (x : M) (p : Typed I a) (q : Typed I b) (fresh : Clear I a x) :
    TheoremAt I (impS (allS x (impS a b)) (impS a (allS x b))) :=
  logical (((p.imp q).all x).imp (p.imp (q.all x)))
    (.inr (.inr (.inr (.inl ⟨x,a,b,fresh,rfl⟩))))

theorem specializeSelf (x : M) (w : Typed I a) : TheoremAt I (impS (allS x a) a) :=
  logical ((w.all x).imp w)
    (.inr (.inr (.inr (.inr (.inr ⟨a,x,x,a,w.2 x,.inl rfl⟩)))))

namespace Local
variable {Γ : List M}

theorem clash (wa : Typed I a) (pos : Local I (a :: Γ) b) (neg : Local I (a :: Γ) (negS b)) :
    Local I Γ (negS a) := by
  have taut := wa.imp wa
  have contraT : Local I (a :: Γ) (negS (impS a a)) :=
    explode pos.form taut.neg neg pos
  have again : Local I (negS (negS a) :: Γ) a :=
    (dne wa).app (.hyp wa.neg.neg) wa
  have bad := (Local.weak _ (discharge wa contraT)).app again taut.neg
  exact ((contra taut wa.neg).app (discharge wa.neg.neg bad)
    (taut.imp wa.neg)).app (ident wa) wa.neg

theorem raa (wa : Typed I a) (pos : Local I (negS a :: Γ) b)
    (neg : Local I (negS a :: Γ) (negS b)) : Local I Γ a :=
  (dne wa).app (clash wa.neg pos neg) wa

theorem pair (p : Local I Γ a) (q : Local I Γ b) : Local I Γ (andS a b) := by
  have hyp : Local I (impS a (negS b) :: Γ) (impS a (negS b)) :=
    .hyp (p.form.imp q.form.neg)
  exact clash hyp.form (.weak _ q) (hyp.app (.weak _ p) q.form.neg)

theorem left (h : Local I Γ (andS a b)) (wa : Typed I a) (wb : Typed I b) : Local I Γ a := by
  have cut : Local I (a :: negS a :: Γ) (negS b) :=
    explode wa wb.neg (.weak _ (.hyp wa.neg)) (.hyp wa)
  exact raa wa (discharge wa cut) (.weak _ h)

theorem right (h : Local I Γ (andS a b)) (wa : Typed I a) (wb : Typed I b) : Local I Γ b := by
  have stay : Local I (a :: negS b :: Γ) (negS b) := .weak _ (.hyp wb.neg)
  exact raa wb (discharge wa stay) (.weak _ h)

theorem some (p : Local I Γ a) (x : M) : Local I Γ (exS x a) := by
  have w := p.form
  have g : Local I Γ (impS (allS x (negS a)) (negS a)) :=
    .leaf ((w.neg.all x).imp w.neg) (specializeSelf x w.neg)
  exact (turn (w.neg.all x) w.neg g).app ((dni w).app p w.neg.neg) (w.ex x)

theorem useSome (x : M) (f : Local I [a] b) (wa : Typed I a)
    (fresh : Clear I b x) : Local I Γ (impS (exS x a) b) := by
  have wb := f.form
  have u := turn wa wb (discharge wa f)
  have all := generalizeAt x u.form u.closed
  have gen := Rows.mp (typedAt (wb.neg.imp (wa.neg.all x))) all
    (distribute x wb.neg wa.neg fresh.neg)
  have k : Local I (exS x a :: Γ) (impS (negS b) (allS x (negS a))) :=
    .leaf (wb.neg.imp (wa.neg.all x)) gen
  have nn := (turn wb.neg (wa.neg.all x) k).app (.hyp (wa.ex x)) wb.neg.neg
  exact discharge (wa.ex x) ((dne wb).app nn wb)

theorem chain (p : Local I [a] b) (q : Local I [b] c) : Local I [a] c :=
  (Local.weak _ (discharge p.form q)).app p q.form

theorem mapRight (x : M) (wa : Typed I a) (wb : Typed I b) (wc : Typed I c)
    (f : Local I [a] (impS b c)) : Local I [exS x (andS a b)] (exS x (andS a c)) := by
  have h : Local I [andS a b] (andS a b) := .hyp (wa.and wb)
  have l := h.left wa wb
  have m := l.chain f
  have g := (l.pair (m.app (h.right wa wb) wc)).some x
  have elim : Local I [exS x (andS a b)] (impS (exS x (andS a b)) (exS x (andS a c))) :=
    useSome x g (wa.and wb) (bound I x _).neg
  exact elim.app (.hyp ((wa.and wb).ex x)) g.form

#print axioms useSome
#print axioms mapRight
end Local
end LTF.HUGE.Rows
