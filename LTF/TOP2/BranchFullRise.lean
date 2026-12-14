import LTF.TOP2.BranchFullOrdinal

/-!
# The three no-maximum clauses and the common chain

A member of a block boundary may be represented by a higher-grade
name. Read the ordinal it matches, advance a single step to admit
the successor of the second coordinate, and install that successor
while retaining both slots. No finiteness of the member index is
required.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Blocks
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord before comparable mem_ord)
open Names (holds)
open LTF.TOP3.Command.Heredity.Unique (Alt)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X n l r x y z a e f m q : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def nextC (i j k : M) := existsC k (conj (holds k i) (holds j k))

def riseC (i j k : M) := quant j (arrow (holds j i) (nextC i j k))

def orderC (i j k r : M) :=
  existsC r (conj (holds r i) (conj (holds i j) (holds j k)))

def climbsC (i j k a e : M) :=
  conj (riseC i a e) (conj (riseC j a e) (riseC k a e))

theorem install (w : Assign c g p d) (lo : lt i d) (small : lt x h) :
    ∃ z, Alt i w z ∧ Reads z i x (num 0) := by
  have ok := lt_of_lt_of_le small w.front.start
  obtain ⟨z,hit,a⟩ := installOld (x := ord x (num 0)) w lo
    ⟨w.front.bound (zero_le _),Names.ordDepth _ ok (lt_of_le_of_lt (zero_le _) ok)⟩
  exact ⟨z,hit,readsOld a⟩

section
variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem nextAt (lo : lt (nextC i j k) d) (ik : i ≠ k) (jk : j ≠ k)
    (own : Reads w i x (num 0)) (a : Reads w j z e)
    (lower : before z e x (num 0)) (path : Point.Step (num 5) w o) :
    (verdict c g p v hi (nextC i j k)).pos o := by
  have less : lt z x := Or.resolve_right lower (fun h => not_lt_zero _ h.2)
  obtain ⟨m,first,last⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 1) (j := 4) path
  have low := succ_le_of_lt ((Point.forward first zero_lt_one).before (zero_le _) (zero_le _))
  have depth : Names.Depth (S (w.col (num 0))) (S (w.col (num 0))) (ord z (S e)) :=
    Names.ordFits _ (lt_trans a.1.2.ordBound.1 (lt_succ_self _)) a.1.2.ordBound.2.next
  obtain ⟨u,hit,b⟩ := installOld (x := ord z (S e)) m (exLow lo).1
    ⟨m.front.bound (zero_le _),depth.mono low low⟩
  apply logic.exLater (k := 2) lo last hit
  intro y step
  have l := conjLow (exLow lo).2
  apply logic.andYes (exLow lo).2 step
  · exact edge tbl hi l.1 (readsOld b) ((own.later first).edit hit ik) (.inl less)
  exact edge tbl hi l.2 ((a.later first).edit hit jk) (readsOld b) (.inr ⟨rfl,lt_succ_self _⟩)

theorem riseAt (lo : lt (riseC i j k) d) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (small : lt x h) (own : Reads w i x (num 0)) (path : Point.Step (num 7) w o) :
    (verdict c g p v hi (riseC i j k)).pos o := by
  let D := watch c g p d i (num 0) small
  apply logic.allYes (k := 6) (D := D) lo path own
  intro w₁ u₁ o₁ time t change
  have l := subLow lo
  rw [numeral 5] at time
  apply (logic.imp l).abstracted (P := D) _ time
    ((show Reads w₁ i x (num 0) from t).edit change ij)
  rintro u z step ⟨q,yes,no⟩
  have known : Reads u i x (num 0) := q
  obtain ⟨_,_,a,first⟩ := child tbl hi (argL l) known yes
  exact (verdict c g p v hi (nextC i j k)).reject.clash
    (nextAt tbl logic (argR l) ik jk known a first step)
    ((verdict c g p v hi _).neg.stable step no)

theorem orderAt (lo : lt (orderC i j k r) d) (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r)
    (left : Reads w i x (num 0)) (mid : Reads w j y (num 0)) (right : Reads w k z (num 0))
    (pos : lt (num 0) x) (xy : lt x y) (yz : lt y z) (small : lt z h)
    (path : Point.Step (num 6) w o) :
    (verdict c g p v hi (orderC i j k r)).pos o := by
  obtain ⟨u,hit,zero⟩ := install w (exLow lo).1 (lt_trans pos (lt_trans xy (lt_trans yz small)))
  apply logic.exLater (k := 4) lo path hit
  intro p₁ step
  have l := conjLow (exLow lo).2
  obtain ⟨m,first,last⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 2) (j := 2) step
  apply logic.andYes (exLow lo).2 last
  · exact (verdict c g p v hi _).pos.stable first
      (edge tbl hi l.1 zero (left.edit hit ir) (.inl pos))
  apply logic.andYes l.2 first
  · exact edge tbl hi (conjLow l.2).1 (left.edit hit ir) (mid.edit hit jr) (.inl xy)
  exact edge tbl hi (conjLow l.2).2 (mid.edit hit jr) (right.edit hit kr) (.inl yz)

theorem climbsAt (lo : lt (climbsC i j k a e) d)
    (ia : i ≠ a) (ie : i ≠ e) (ja : j ≠ a) (je : j ≠ e)
    (ka : k ≠ a) (ke : k ≠ e) (ae : a ≠ e)
    (left : Reads w i x (num 0)) (mid : Reads w j y (num 0)) (right : Reads w k z (num 0))
    (sx : lt x h) (sy : lt y h) (sz : lt z h) (path : Point.Step (num 11) w o) :
    (verdict c g p v hi (climbsC i j k a e)).pos o := by
  obtain ⟨u,time,last⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 9) (j := 2) path
  obtain ⟨m,first,tail⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 7) (j := 2) time
  apply logic.andYes lo last
  · exact (verdict c g p v hi _).pos.stable tail
      (riseAt tbl logic (conjLow lo).1 ia ie ae sx left first)
  apply logic.andYes (conjLow lo).2 tail
  · exact riseAt tbl logic (conjLow (conjLow lo).2).1 ja je ae sy mid first
  exact riseAt tbl logic (conjLow (conjLow lo).2).2 ka ke ae sz right first

end
#print axioms riseAt
#print axioms orderAt
#print axioms climbsAt
end LTF.TOP3.Command.Heredity.Expiry.Blocks
