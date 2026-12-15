import LTF.RULES.TrialDigitRequest

/-! Writing a numeric name at an auxiliary slot costs no moves and
keeps the particular source row. The next numeral and the result of
the current request fit one step after the original assignment. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (Ok beta omega)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
open LTF.TOPJOIN (Site fieldFrame)
variable {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {tall : lt (S (num 0)) H}
open LTF.TOPJOIN (AuxSlot Keeps AnySlot AuxStart)

theorem put (path : Pinned.Step n w o) (low : lt i d)
    (ok : Ok s (w.point.col (num 0)) y) :
    ∃ a z, Pinned.Step n a z ∧ Pinned.alter (Env.edit (finite g p) d) i w a ∧
      Alias p raw d (a.point.col (num 0)) a.point.arg i y := by
  obtain ⟨u,good,off,atI⟩ := Env.install (finite g p) w.point.valid low (oldPresent g p ok)
  let a : Site L (finite g p) d :=
    ⟨⟨w.point.col,w.point.time,u,w.point.bound,w.point.src,w.point.front,good⟩,w.src,w.row,w.col⟩
  have change : Pinned.alter (Env.edit (finite g p) d) i w a :=
    ⟨rfl,rfl,rfl,off⟩
  obtain ⟨z,step,_⟩ := (Pinned.changes (Env.edit (finite g p) d) i).lift path trivial change
  exact ⟨a,z,step,change,Alias.atSlot g ok atI⟩

theorem At.fit (a : At w i m) : Names.Fits (w.point.col (num 0)) m :=
  a.1.2.ordBound.2

theorem At.available (w : Site L (finite g p) d) (i : M) :
    ∃ n, Names.Fits (S (w.point.col (num 0))) n ∧ ∀ m, At w i m → n = S m := by
  by_cases h : ∃ n, At w i n
  · obtain ⟨n,hit⟩ := h
    exact ⟨_,hit.fit.next,fun _ t => congrArg S (hit.unique t)⟩
  exact ⟨num 0,(Names.betaDepth (k := num 0) (zero_lt_succ _)).ordBound.2,
    fun m t => (h ⟨m,t⟩).elim⟩

theorem Request.available (D : Request M) (w : Site L (finite g p) d) (i : M) :
    ∃ n, Names.Fits (S (w.point.col (num 0))) n ∧ ∀ m, D.ask (At w) i m → n = m := by
  by_cases h : ∃ n, D.ask (At w) i n
  · obtain ⟨n,hit⟩ := h
    exact ⟨_,D.small hit (fun _ _ _ e => At.fit e),fun _ t => D.one hit t⟩
  exact ⟨num 0,(Names.betaDepth (k := num 0) (zero_lt_succ _)).ordBound.2,
    fun m t => (h ⟨m,t⟩).elim⟩

theorem fitAfter (a : Names.Fits (S (w.point.col (num 0))) n)
    (step : Pinned.Step (num 2) w o) : Ok s (o.point.col (num 0)) (beta n) := by
  have l := succ_le_of_lt ((Point.forward step.forget zero_lt_two).before (zero_le _) (zero_le _))
  exact ⟨o.point.front.bound (zero_le _),
    Names.ordFits _ (lt_of_lt_of_le (zero_lt_succ _) l) (a.mono l)⟩

theorem MapAt.trans (a : MapAt pos i w o) (b : MapAt pos i o last) : MapAt pos i w last :=
  ⟨fun j l n t => b.value j l n (a.value j l n t),
    fun j l t => b.refuse j l (a.refuse j l t)⟩

theorem ready (R : Request M) (hr : lt (S (num 0)) H)
    (ok : ∀ j, le j i → Known pos w j)
    (m : MapAt pos i w o)
    (left : ∀ n, At w i n → At o (nextSlot i) (S n))
    (right : ∀ n, R.ask (At w) i n → At o (witness i) n) :
    Paid R pos i o := by
  refine ⟨fun j l => m.known l (ok j l),?_,?_⟩
  · intro n t
    exact left _ (m.reverse hr (le_refl _) (ok _ (le_refl _)) t)
  intro n h
  exact right _ (R.localAt (fun j l a =>
    ⟨m.reverse hr (le_of_lt l) (ok j (le_of_lt l)),m.value _ (le_of_lt l) _⟩) h)

#print axioms put
#print axioms Request.available
#print axioms ready
end LTF.RULES.LongTrial.Number
