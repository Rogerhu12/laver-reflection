import LTF.TOP3.ExpiryCompare

/-! A failed reverse image implication gives two matrix solutions
for the same source element. They are tested against the same set
at the same comparison level, with opposite signs. The remaining
trace is one step shorter. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through Seen Scale spanSize)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
variable {H L N d a E X f e U R : M} {F G : M → M}
  {A : Prefix (Env.slots (finite g p) d) r}
  {rows : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {c : Chain T h H L X} {J : Scale c.series rows K N}

variable {Q : Slots T h M} {w v' : Point c.series Q}

theorem twoAnswersOn (front : Front s h H F)
    (rep : Represents g p (F H) (outputs (finite g p) raw A F H a e) y)
    (coded : J.Readable) (lo : le n N)
    (hs : lt (S R) H) (hr : le r R) (hm : le (S (spanSize n)) R)
    (o : (slots g p).ok (F (num 0)) a)
    (old : (Env.slots (finite g p) d).ok (F (num 0)) e)
    (row : Row T h j) (edge : Edge T h H (image T j F) w.col)
    (size : le (T.action j (S (F H))) (w.col (num 0)))
    (step : Point.Step (S l) w v')
    (hit : Evaluated (finite g p) raw A w.col (P.push j a)
      ((Env.slots (finite g p) d).push j e) x z)
    (no : (J.mem n).deny.holds (z,P.push j y) w.col) :
    ∃ w₁ w₂ : Point c.series Q, ∃ q, Point.Move w w₁ ∧ Point.Step l w₁ w₂ ∧
      Row T h q ∧
      (Q.ok (T.action j (F (num 0))) w.arg → w₁.arg = w.arg) ∧
      (slots g p).ok (w₁.col (num 0)) (P.push q (P.push j y)) ∧
      Evaluated (finite g p) raw A w₁.col (P.push j a)
        ((Env.slots (finite g p) d).push j e) x z ∧
      Evaluated (finite g p) raw A w₁.col (P.push j a)
        ((Env.slots (finite g p) d).push j e) x (P.push q z) ∧
      (J.mem n).holds (z,P.push q (P.push j y)) w₁.col ∧
      (J.mem n).deny.holds (P.push q z,P.push q (P.push j y)) w₁.col := by
  have later := Point.forward step (zero_lt_succ _)
  have low := le_of_lt (later.before (zero_le _) (zero_le _))
  have stop := later.dst.bound (zero_le _)
  have leR := le_of_lt (lt_trans (lt_succ_self _) hs)
  have high := le_of_lt hs
  have hr' := le_trans hr (le_of_lt (lt_succ_self _))
  have ref := (slots g p).valid o row (edge.src.bound (zero_le _))
  have valid := (slots g p).extend ref (le_of_lt (edge.before (zero_le _) (zero_le _)))
    (edge.dst.bound (zero_le _))
  have t := Evaluated.later rows later (le_trans hr leR) valid hit
  obtain ⟨q,k,rtn⟩ := Relative.returning row (edge.trans later) hs
  obtain ⟨u,f,m⟩ := Point.splitEnd step
  obtain ⟨b,d,mov,remain,eq,arg⟩ := Point.compress step f m (lt_of_lt_of_le
    (lt_succ_self R) high) rtn.row rtn.low
  have two := twoOutputs rows (restrictedPrior g p) rtn hr' high o old t
    (b.front.cut (le_trans hr leR)) (fun i l => eq i (le_trans l hr))
  have read := recoverOutput rtn hr' high o old t
  have seen := (Relative.Trace.ofStep remain).starts (J.low lo)
  have yes := receivedAt front rep coded lo rtn (le_trans size low) seen
    (eq _ (zero_le _)) read
  have yOk := (slots g p).extend
    ((slots g p).valid rep.1 row (lt_of_le_of_lt size (later.src.bound (zero_le _))))
    size (later.src.bound (zero_le _))
  refine ⟨b,d,q,mov,remain,rtn.row,?_,?_,two.1,two.2,yes,?_⟩
  · intro ok
    rw [arg,step.2.1]
    exact Q.fixed ok rtn.witness.row
  · rw [eq _ (zero_le _)]
    exact (slots g p).valid ((slots g p).extend yOk low stop) rtn.row
      (((v'.front.cut high).map rtn.low).bound (zero_le _))
  obtain ⟨_,_,_,_,_,g₀,_,atZ,_⟩ := hit
  have zOk := g₀.ok atZ
  have denied := (J.mem n).deny.along (J.forbid lo) later (x := (z,P.push j y))
    ⟨zOk,yOk⟩ no
  exact shiftedRelation (B := (J.mem n).deny) (v'.front.cut high) (b.front.cut high)
    (le_trans hm (le_of_lt (lt_succ_self _)))
    ((slots g p).extend zOk low stop) ((slots g p).extend yOk low stop) rtn.row rtn.low
    (fun i l => eq i (le_trans l hm)) denied

theorem twoAnswers (front : Front s h H F)
    (rep : Represents g p (F H) (outputs (finite g p) raw A F H a e) y)
    (coded : J.Readable) (lo : le n N)
    (hs : lt (S R) H) (hr : le r R) (hm : le (S (spanSize n)) R)
    (o : (slots g p).ok (F (num 0)) a)
    (old : (Env.slots (finite g p) d).ok (F (num 0)) e)
    (row : Row T h j) (edge : Edge T h H (image T j F) w.col)
    (size : le (T.action j (S (F H))) (w.col (num 0)))
    (step : Point.Step (S l) w v')
    (hit : Evaluated (finite g p) raw A w.col (P.push j a)
      ((Env.slots (finite g p) d).push j e) x z)
    (no : (J.mem n).deny.holds (z,P.push j y) w.col) :
    ∃ w₁ w₂ : Point c.series Q, ∃ q, Point.Move w w₁ ∧ Point.Step l w₁ w₂ ∧
      Row T h q ∧
      Evaluated (finite g p) raw A w₁.col (P.push j a)
        ((Env.slots (finite g p) d).push j e) x z ∧
      Evaluated (finite g p) raw A w₁.col (P.push j a)
        ((Env.slots (finite g p) d).push j e) x (P.push q z) ∧
      (J.mem n).holds (z,P.push q (P.push j y)) w₁.col ∧
      (J.mem n).deny.holds (P.push q z,P.push q (P.push j y)) w₁.col := by
  obtain ⟨u,v,q,mov,remain,r,_,_,a,b,yes,bad⟩ :=
    twoAnswersOn front rep coded lo hs hr hm o old row edge size step hit no
  exact ⟨u,v,q,mov,remain,r,a,b,yes,bad⟩

#print axioms twoAnswers
end LTF.TOP3.Command.Heredity.Expiry
