import LTF.RULES.TrialDigitRequest

/-! Numerical observations below the cutoff use the representatives
of the two slots in the scored assignment.  Only the left slot of
a membership question may initially lack a numerical value. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model LTF.TOP3.Command LTF.DESCENT
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.TOPJOIN (Site)
variable {M : Type} [Ops M] [IsPA M] {s t h H b k u v x y z n m r l d X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}
  {start last : Assign c g p d} {w : Site c.series (finite g p) d}

private theorem slotAlias (o : Assign c g p d)
    (a : Alias p raw d (o.col (num 0)) o.arg x z) :
    Full p raw (o.col (num 0)) (Trial.label o x) z := by
  obtain ⟨_,q,atQ,eq⟩ := a
  rw [Env.Good.unique o.valid (Trial.labelAt o atQ.1) atQ]
  exact eq

private theorem readRight {o : Assign c g p d}
    (sc : Trial.Scored c g p v hi k r u start o last)
    (lo : lt (Trial.address 1 x y) k)
    (a : Alias p raw d (o.col (num 0)) o.arg y z) :
    Trial.R (bit u) x y ↔ presentIn p raw (o.col (num 0)) (Trial.label o x) z := by
  have left := fullSelf g p (Trial.validLabels sc lo).1
  have right := slotAlias o a
  exact (Trial.memAddress sc lo).trans
    ⟨presentCongr g o.front.base left right,
     presentCongr g o.front.base left (Full.rev g right)⟩

private theorem leftSlot {o : Assign c g p d}
    (sc : Trial.Scored c g p v hi k r u start o last)
    (lo : lt (Trial.address 1 x y) k) :
    Env.At d b o.arg x (Trial.label o x) := by
  have low : lt (pair (LTF.H6.Diagonal.atom 1 (num 0) (num 1))
    (pair x (pair y (num 0)))) k := lo
  exact Trial.labelAt o (Trial.fitHere low sc.room _ _ (Trial.slotZero x y))

variable (sc : Trial.Scored c g p v hi k r u start w.point last)
include sc

theorem readBlock (init : Initial w) (lo : lt (Trial.address 1 x block) k) :
    Trial.R (bit u) x block ↔ ∃ n, At w x n := by
  rw [readRight sc lo init.1]
  constructor
  · rintro ⟨z,edge,eq⟩
    obtain ⟨ok,mem⟩ := (g.base.entry init.1.1 _).mp edge
    obtain ⟨i,rfl⟩ := Names.memOmega.mp mem
    exact ⟨i,ok,_,leftSlot sc lo,eq⟩
  rintro ⟨i,a⟩
  exact ⟨_,(g.base.entry init.1.1 _).mpr ⟨a.1,Names.memOmega.mpr ⟨i,rfl⟩⟩,
    slotAlias w.point a⟩

theorem readEq (lo : lt (Trial.address 0 x y) k) (hx : At w x n) (hy : At w y m) :
    Trial.E (bit u) x y ↔ n = m := by
  rw [Trial.eqAddress sc lo]
  have f := slotAlias w.point hx
  have q := slotAlias w.point hy
  constructor
  · exact fun eq => numeralUnique g w.point.front.base hx.1 hy.1 f (Full.chain g eq q)
  rintro rfl
  exact Full.chain g f (Full.rev g q)

theorem readLt (lo : lt (Trial.address 1 x y) k) (hx : At w x n) (hy : At w y m) :
    Trial.R (bit u) x y ↔ lt n m :=
  (Trial.memAddress sc lo).trans (presentedBelow g w.point.front.base hx.1 hy.1
    (slotAlias w.point hx) (slotAlias w.point hy))

theorem readBoth (lo₀ : lt (Trial.address 0 x y) k) (lo₁ : lt (Trial.address 1 x y) k)
    (hx : At w x n) (hy : At w y m) :
    (Trial.E (bit u) x y ↔ n = m) ∧ (Trial.R (bit u) x y ↔ lt n m) :=
  ⟨readEq sc lo₀ hx hy, readLt sc lo₁ hx hy⟩

theorem readBelow (lo : lt (Trial.address 1 x y) k) (hy : At w y m) :
    Trial.R (bit u) x y ↔ ∃ n, At w x n ∧ lt n m := by
  constructor
  · intro h
    have hit := (readRight sc lo hy).mp h
    obtain ⟨i,sm,eq⟩ := (presentBeta g hy.1).mp hit
    exact ⟨i,⟨Relative.Look.betaBelow hy.1 sm,_,leftSlot sc lo,eq⟩,sm⟩
  rintro ⟨i,hx,sm⟩
  exact (readLt sc lo hx hy).mpr sm

#print axioms readBlock
#print axioms readBoth
#print axioms readBelow
end LTF.RULES.LongTrial.Number
