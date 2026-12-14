import LTF.B.FromTape.GuardTickets
import LTF.B.FromTape.Graph

/-! Comparing two copies of the natural-number test with arbitrary
internal local names. The test's parameter is the common temporary t. -/
namespace LTF.B.FromTape.Change
open LTF.A.Model
open Source (equal member negS impS allS andS exS orS iffS)
open Pad (Both)
variable {M : Type} [Ops M] {a b c d t x y i j u v f g h : M}

def avoid (z x y : M) := z ≠ x ∧ z ≠ y
theorem avoid.swap (s : avoid i x y) : avoid i y x := ⟨s.2,s.1⟩
theorem avoid.keep (s : avoid i x y) : Name x y i i := Name.keep s.1

def emptyBody (b c : M) := negS (member c b)
def succBody (b c d : M) := iffS (member d c) (orS (member d b) (equal d b))
def startBody (a b c : M) := andS (member b a) (allS c (emptyBody b c))
def endBody (a b c d : M) := andS (member c a) (allS d (succBody b c d))
def stepBody (a b c d : M) := impS (member b a) (exS c (endBody a b c d))
def guardBody (t a b c d : M) :=
  impS (andS (exS b (startBody a b c)) (allS b (stepBody a b c d))) (member t a)
def test (t a b c d : M) := allS a (guardBody t a b c d)

variable [IsPA M]

private theorem suc (p : Name x y a b) (q : Name x y c d) (r : Name x y i j) :
    Shift x y (succBody a c i) (succBody b d j) :=
  (Shift.mem r q).equiv ((Shift.mem r p).disj (Shift.eqF r p))

private theorem first (p : Name x y a b) (q : Name x y i j) (r : avoid c x y) :
    Shift x y (startBody a i c) (startBody b j c) :=
  (Shift.mem q p).conj (Shift.all r.1 r.2 (Shift.mem r.keep q).neg)

private theorem lastPart (p : Name x y a b) (q : Name x y i j)
    (r : Name x y u v) (s : avoid d x y) :
    Shift x y (endBody a i u d) (endBody b j v d) :=
  (Shift.mem r p).conj (Shift.all s.1 s.2 (suc q r s.keep))

private theorem stepPart (p : Name x y a b) (q : Name x y i j)
    (r : avoid c x y) (s : avoid d x y) :
    Shift x y (stepBody a i c d) (stepBody b j c d) :=
  (Shift.mem q p).imp (Shift.ex r.1 r.2 (lastPart p q r.keep s))

private theorem changeBody (t₀ : Name x y u v) (p : Name x y i j)
    (q : avoid b x y) (r : avoid c x y) (s : avoid d x y) :
    Shift x y (guardBody u i b c d) (guardBody v j b c d) :=
  ((Shift.ex q.1 q.2 (first p q.keep r)).conj
    (Shift.all q.1 q.2 (stepPart p q.keep r s))).imp (Shift.mem t₀ p)

theorem changeTest (t₀ : Name x y u v) (p : avoid a x y)
    (q : avoid b x y) (r : avoid c x y) (s : avoid d x y) :
    Shift x y (test u a b c d) (test v a b c d) :=
  Shift.all p.1 p.2 (changeBody t₀ p.keep q r s)

private theorem atA (e : x ≠ y) (z : avoid t x y)
    (q : avoid b x y) (r : avoid c x y) (s : avoid d x y) :
    Both (test t x b c d) (test t y b c d) :=
  alpha (changeBody z.keep (Name.here e) q r s)
    (changeBody z.swap.keep (Name.here (Ne.symm e)) q.swap r.swap s.swap)

private theorem atB (e : x ≠ y) (p : avoid a x y)
    (r : avoid c x y) (s : avoid d x y) (t : M) :
    Both (test t a x c d) (test t a y c d) :=
  Both.all a (Both.imp
    ((alphaEx (first p.keep (Name.here e) r)
      (first p.swap.keep (Name.here (Ne.symm e)) r.swap)).conj
      (alpha (stepPart p.keep (Name.here e) r s)
        (stepPart p.swap.keep (Name.here (Ne.symm e)) r.swap s.swap)))
    (Pad.same (Syntax.memF t a)))

private theorem atC (e : x ≠ y) (p : avoid a x y)
    (q : avoid b x y) (s : avoid d x y) (t : M) :
    Both (test t a b x d) (test t a b y d) := by
  have base := alpha (Shift.mem (Name.here e) q.keep).neg
    (Shift.mem (Name.here (Ne.symm e)) q.swap.keep).neg
  have nxt := alphaEx (lastPart p.keep q.keep (Name.here e) s)
    (lastPart p.swap.keep q.swap.keep (Name.here (Ne.symm e)) s.swap)
  have m := Pad.same (Syntax.memF b a)
  exact Both.all a (Both.imp
    ((Both.ex b (m.conj base)).conj (Both.all b (m.imp nxt)))
    (Pad.same (Syntax.memF t a)))

private theorem atD (e : x ≠ y) (q : avoid b x y)
    (r : avoid c x y) (t a : M) :
    Both (test t a b c x) (test t a b c y) := by
  have step := alpha (suc q.keep r.keep (Name.here e))
    (suc q.swap.keep r.swap.keep (Name.here (Ne.symm e)))
  have base := Pad.same (Syntax.ex b (Syntax.conj (Syntax.memF b a)
    (Syntax.all c (Syntax.neg (Syntax.memF c b)))))
  have low := (Pad.same (Syntax.memF c a)).conj step
  exact Both.all a (Both.imp
    (base.conj (Both.all b ((Pad.same (Syntax.memF b a)).imp (Both.ex c low))))
    (Pad.same (Syntax.memF t a)))

theorem chain (p : Both f g) (q : Both g h) : Both f h :=
  ⟨p.1.trans q.1,q.2.trans p.2⟩

theorem diff (h : lt x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl _ h

private theorem mid (p : lt x i) (q : lt i y) : avoid i x y :=
  ⟨Ne.symm (diff p),diff q⟩

/-- Move the four local names above the common parameter, from the
outside in. All inequalities are internal to the PA model. -/
theorem normalize (ab : lt a b) (bc : lt b c) (cd : lt c d) (dt : lt d t) :
    Both (test t a b c d) (Translate.Graph.natZ t (S t)) := by
  let u := S t
  let v := S u
  let w := S v
  let z := S w
  have tu : lt t u := lt_succ_self _
  have uv : lt u v := lt_succ_self _
  have vw : lt v w := lt_succ_self _
  have wz : lt w z := lt_succ_self _
  have ac := lt_trans ab bc
  have ad := lt_trans ac cd
  have bd := lt_trans bc cd
  have du := lt_trans dt tu
  have cu := lt_trans cd du
  have bu := lt_trans bc cu
  have au := lt_trans ab bu
  have a' := atA (diff au) (mid (lt_trans ad dt) tu)
    (mid ab bu) (mid ac cu) (mid ad du)
  have b' := atB (diff (lt_trans bu uv)) (mid bu uv)
    (mid bc (lt_trans cu uv)) (mid bd (lt_trans du uv)) t
  have c' := atC (diff (lt_trans cu (lt_trans uv vw))) (mid cu (lt_trans uv vw))
    (mid (lt_trans cu uv) vw) (mid cd (lt_trans du (lt_trans uv vw))) t
  have d' := atD (diff (lt_trans du (lt_trans uv (lt_trans vw wz))))
    (mid (lt_trans du uv) (lt_trans vw wz)) (mid (lt_trans du (lt_trans uv vw)) wz) t u
  exact chain a' (chain b' (chain c' d'))

theorem uniform (h : lt (S (S (S a))) t) :
    Both (Translate.Graph.natZ t a) (Translate.Graph.natZ t (S t)) :=
  normalize (lt_succ_self _) (lt_succ_self _) (lt_succ_self _) h

end LTF.B.FromTape.Change
