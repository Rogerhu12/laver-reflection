import LTF.TOPNEAR.Cross

/-! Read membership at ordinary trial names without a factorization
assumption on their codes. All three segments use the same default. -/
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

theorem mem (tbl : Certified c g p v d) (hi : lt d H)
    (ch : lt (token (M := M)) d) (one : lt (num 1) d)
    (left : SlotAt w i x) (right : SlotAt w j y) :
    win v hi w token (entry i j) ↔ presentIn p raw (w.point.col (num 0)) x y := by
  have fit := entryFits one left.1 right.1
  exact (fullMem (i := num 0) (j := num 1) (w := atEnv (entry i j) w.point)
    tbl hi ch ((readsAt _ (lt_trans zero_lt_one one) fit (slotZero _ _)).mpr left)
    ((readsAt _ one fit (slotOne _ _)).mpr right)).1

theorem reject (tbl : Certified c g p v d) (hi : lt d H)
    (ch : lt (token (M := M)) d) (one : lt (num 1) d)
    (left : SlotAt w i x) (right : SlotAt w j y)
    (bad : lose v hi w token (entry i j)) :
    ¬ presentIn p raw (w.point.col (num 0)) x y := by
  intro a
  exact (verdict c g p v hi token).reject.clash
    ((mem tbl hi ch one left right).mpr a) bad

theorem defaultAt (sc : Scored c g p v hi k n u w.point o.point last.point)
    (slot : SlotAt o (num 1) bottom) (ok : (slots g p).ok h bottom)
    (cuts : HasCuts o k) (key : Key z) :
    MemberAt k (bit u) (num 1) z := by
  intro r
  obtain ⟨m,t⟩ := cuts z key (lt_trans addressRight r)
  obtain ⟨y,atY,_⟩ := t.stored
  apply (memRead sc r slot atY).mpr
  have f := (o.earlier (before t)).src
  exact (read t atY).mpr ⟨bottom,(slots g p).extend ok f.start (f.bound (zero_le _)),
    fullSelf g p (oldOk g slot.ok)⟩

theorem tv (sc : Scored c g p v hi k n u w.point o.point last.point)
    (done : ∀ a, lt a k → post c g p v hi a o) (key : Key z) :
    TVAt k (bit u) z := by
  rintro i q e _ _ f rfl rfl r inside bad ch
  have low := lt_trans (queryLow z i q e) r
  rcases done _ r z i q e key rfl with yes | ⟨j,x,l,out⟩ | ⟨hit,miss⟩
  · exact (bad ((sc.pos low).mpr yes)).elim
  · have b := lt_trans (witnessParam z (pair (quant i q) e) l) r
    exact ((sc.neg b).mpr out (inside j x l)).elim
  exact ⟨fun h => (sc.pos h).mpr hit,fun h => (sc.neg h).mpr (miss _ ch)⟩

#print axioms defaultAt
#print axioms tv
end LTF.TOPJOIN.Near
