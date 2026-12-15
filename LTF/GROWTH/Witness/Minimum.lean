import LTF.GROWTH.Witness.Data
import LTF.GROWTH.Witness.Hear
import LTF.GROWTH.Witness.Score

/-! Each nonempty section of the input interval has a named least
element. Its name is fixed by the index of the section, even when the
numerical realizations of that name are allowed to vary with the trial. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.TOPJOIN
open LTF.TOP3.Command.Names (Ok beta)
open LTF.RULES.LongTrial.Number (betaAnchor)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
  {w o last : Site L (finite g p) d} {B : Test (fieldFrame L (finite g p) d)}
  {pos : lt (num 0) h} {A : Apparatus L g p D f}
open LTF.DESCENT.Trial (Scored address)
open LTF.RULES.LongTrial.Number (Paid At Alias MapAt requests)
open LTF.DESCENT.Readout (J budget budgetLow memLow)
variable {hi : lt d H} {Z : Root A x}
  {w₀ w₁ w₂ o' : Site c.series (finite g p) d}
  {row : Apparatus c.series g p D f} {root : Root row x} {U K : M}

private theorem requestNow (sc : Scored c g p v hi k r u w₀.point w₁.point w₂.point)
    (hi : lt (num 2) H) (tag : SlotAt w₁ j a)
    (low : lt (address 1 i j) k) (val : At w₁ i n) (m : DESCENT.Trial.R (bit u) i j) :
    allowed P (probe p raw) a w₁.point.col n := by
  obtain ⟨_,y,t,f⟩ := val
  have ok := oldOk g tag.ok
  have z := (memRead sc low t tag).mp m
  have now := presentCongr g w₁.point.front.base f (fullSelf g p ok) z
  have top := w₁.point.front.bound (le_of_lt hi)
  have bot := w₁.point.front.bound (zero_le _)
  refine ⟨num 0,Row.zero T w₁.point.front.base,?_,?_⟩
  · rw [T.atZero (le_of_lt top)]
    exact top
  rw [T.atZero (le_of_lt bot),P.unit ok]
  exact now

theorem recordMinima (sc : Scored c g p v hi k r u w₀.point w₁.point w₂.point)
    (fromTrial : Findings D x k w₁) (low : lt (budget K) k)
    (values : ∀ i, lt i K → ∀ n, J U i n ↔ At w₁ i n) :
    minima K (DESCENT.Trial.R (bit u)) U x := by
  obtain ⟨_,_,J₀,_,_⟩ := fromTrial.marks
  intro j i n hj hi ha hb val small member
  have paid := lt_trans (snd_lt_pair (num 7) (pick j)) (lt_trans ha (lt_trans (budgetLow K) low))
  obtain ⟨a,t,q⟩ := fromTrial.reports j paid
  have hit := requestNow sc J₀.short.tall t (lt_trans (memLow hi hj) low)
    ((values i hi n).mp val) member
  rcases q with no|⟨m,y,l,pred,r₁,r₂,yes,no⟩
  · exact (no n small hit).elim
  have ok := J₀.short.fit w₁ l
  have prev := J₀.short.fit w₁ (le_trans pred.low l)
  exact ⟨(memRead sc (lt_trans (memLow ha hj) low) r₁ t).mpr yes,m,y,
    (values _ ha _).mpr (Alias.atSlot g ok r₁),
    (values _ hb _).mpr (Alias.atSlot g prev r₂),pred,
    le_of_not_lt (fun h => no _ h hit)⟩

theorem recordExtent (sc : Scored c g p v hi k r u w₀.point w₁.point w₂.point)
    (init : Initial root w₁) (paid : ∀ i, lt i k → Paid (requests M) pos i w₁)
    (mates : Matched f k w₁) (step : Pinned.Step (num 3) w₁ o')
    (low : lt (budget K) k) (values : ∀ i, lt i K → ∀ n, J U i n ↔ At w₁ i n) :
    extent K (DESCENT.Trial.R (bit u)) U (capAt w₁) := by
  have hr := root.short.tall
  have h : lt (S (num 0)) H := by
    rw [← numeral 0]
    exact lt_trans (num_lt.mpr (by decide : 1 < 2)) hr
  have lk := lt_trans (budgetLow K) low
  constructor
  · intro i z y
    have old := le_trans (le_of_lt row.above) init.1.1
    exact (bandRead sc (lt_trans (memLow z y) low) init.2.2 (capHere init)
      (scopeLe w₁ old)).trans (exists_congr fun n => and_congr (values i z n).symm Iff.rfl)
  intro i n z zi zl val small
  have early : le (num 6) w₁.point.time := le_trans (le_add_left ..)
    (le_trans (stageLe _ (by decide : 6 ≤ 20)) init.1.1)
  have active := mates _ (lt_trans zl lk)
  have seen := bandRead sc (lt_trans (memLow zi zl) low)
    (active.read init.2.2) (capNext init) (scopeLe w₁ early)
  have iw := lt_trans zi lk
  exact seen.mpr ⟨n,valueImage row.drive step h (mates i iw)
    (paid _ iw) ((values i z n).mp val),lt_of_le_of_lt small (capBounds init).2.2⟩

theorem validHere {e : Obstruction M} (sc : Scored c g p v hi k r u w₀.point w₁.point w₂.point)
    (fromTrial : Findings D x k w₁) (paid : ∀ i, lt i k → Paid (requests M) pos i w₁)
    (low : lt (budget K) k) (values : ∀ i, lt i K → ∀ n, J U i n ↔ At w₁ i n)
    (none : e.fails x s) :
    valid e K (DESCENT.Trial.R (bit u)) U := by
  obtain ⟨f,row,root,z,mates,_,step⟩ := fromTrial.marks
  obtain ⟨l,t,_⟩ := capBounds z
  exact ⟨x,capAt w₁,l,e.lower t none,
    fun h => (values _ h _).mpr (Alias.atSlot g (root.short.fit w₁ (le_refl _)) z.2.1),
    recordExtent sc z paid mates step low values,recordMinima sc fromTrial low values⟩

#print axioms validHere
end LTF.GROWTH.Witness
