import LTF.TOPNEAR.Inspect

/-! Install the unchanged old counterexample after lifting the cut.
Its label is protected as the price itself. The original predicate
B is retained through the row move and through the one edit. -/
namespace LTF.TOPJOIN.Near
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup existsLookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {e' : M}
variable {B : Test (fieldFrame c.series (finite g p) d)}

theorem install (tbl : Certified c g p v d) (room : le (fresh k) d)
    (ch : lt (price z i q e) k) (ok : B w) (free : Keeps B (price z i q e))
    (old : Earlier w m z) (slot : SlotAt w z y) (inside : Inside w e y)
    (src : SlotAt w u x) (change : Change e i u f) (bad : lose v hi w q f)
    (cr : Pinned.Cross w o m (S (depth q)) j) (path : Pinned.Step n o last) :
    ∃ w' z', Pinned.Step n w' z' ∧ B w' ∧ post c g p v hi (price z i q e) w' := by
  have low := subLow (lowCode (lt_trans (queryLow z i q e) ch) room)
  have ht := succ_le_of_lt (affordable hi low)
  have small := cheap ch room
  have ox := (slots g p).extend src.ok (le_of_lt (rise cr)) (o.point.front.bound (zero_le _))
  obtain ⟨w',edit,dst⟩ := putSlot o small ox
  obtain ⟨z',path'⟩ := putLater edit path
  have h := (inMotion cr).carry slot
  have h' := h.other edit (by
    intro e₁
    have smaller := rightLow z i q e
    rw [← e₁] at smaller
    exact lt_irrefl _ smaller)
  refine ⟨w',z',path',free edit (B.cov cr.move ok),record (.inr (.inr ⟨?_,?_⟩))⟩
  · apply (mem tbl hi (tokenLow ch room) (lt_trans (aboveOne z i q e) small) dst h').mpr
    rw [← edit.2.2.1]
    exact crosses cr old h src.ok
  intro e' c'
  exact carryChange tbl cr ht (le_refl _) low edit
    (synchronize cr old slot inside (oldFits z i q e) edit src dst change c') bad

theorem paid (tbl : Certified c g p v d) (extra : lt (S d) H)
    (room : le (fresh k) d) (ch : lt (price z i q e) k) (key : Key z)
    (free : Keeps B (price z i q e)) (path : Pinned.Step (S n) w last)
    (ok : B w) (cuts : HasCuts w (price z i q e))
    (prior : kept (verdict c g p v hi) (price z i q e) w.point) :
    ∃ w' z', Pinned.Step n w' z' ∧ B w' ∧ post c g p v hi (price z i q e) w' := by
  obtain ⟨z',short,_⟩ := Pinned.Step.split (n := n) (m := num 1) path
  rcases offered prior with hit | ⟨f,change,bad⟩
  · exact ⟨w,z',short,ok,record (.inl hit)⟩
  obtain ⟨m,old⟩ := cuts z key (rightLow z i q e)
  obtain ⟨y,slot,_⟩ := old.stored
  rcases inspect tbl room ch slot prior with out | inside
  · exact ⟨w,z',short,ok,record (.inr (.inl out))⟩
  have low := lt_trans (queryLow z i q e) ch
  have b := lt_of_lt_of_le (freshIncreases low) room
  obtain ⟨x,src⟩ := readSlot w b
  have bound := lt_of_le_of_lt
    (LTF.TOP3.Wire.succMono (le_trans (depthLow q) (succ_le_of_lt (subLow (lowCode low room)))))
    extra
  obtain ⟨j,o,z'',cr,t⟩ := path.cross (before old) bound
  exact install tbl room ch ok free old slot inside src change bad cr t

#print axioms install
#print axioms paid
end LTF.TOPJOIN.Near
