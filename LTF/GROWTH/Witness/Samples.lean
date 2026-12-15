import LTF.GROWTH.Witness.Minimum

/-! Keep the very same numerical graph used to produce all the
arithmetic truth values when recording the fixed-input certificate. -/
namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.TOP3.Command LTF.RULES.LongTrial LTF.RULES.LongTrial.Number
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.TOPJOIN (Site)
variable {M : Type} [Ops M] [IsPA M] {s t h H b k u v r l d X f a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {pos : lt (num 0) h}
  {start last : Assign c g p d} {w : Site c.series (finite g p) d}

private theorem paidSampleWithGraph (sc : Trial.Scored c g p v hi k r u start w.point last)
    (init : Number.Initial w) (paid : ∀ i, lt i k → Paid (requests M) pos i w)
    (low : lt (budget a) k)
    (valAt : ∀ i, lt i a → ∀ n, J f i n ↔ At w i n)
    {F : M → M → Prop}
    (ans : ∀ c e, lt c a → lt e a → ∀ z, Tuple (J f) e z → (F c e ↔ Holds c z)) :
    Sample a (Trial.E (bit u)) (Trial.R (bit u)) F f := by
  have high := lt_trans (budgetLow a) low
  have charged (i : M) (small : lt (witness i) a) : Paid (requests M) pos i w :=
    paid i (lt_trans (snd_lt_pair (num 11) i) (lt_trans small high))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,ans,?_⟩
  · intro i li
    exact (readBlock sc init (lt_trans (blockLow li) low)).trans
      (exists_congr fun n => (valAt i li n).symm)
  · intro i li n m hn hm
    exact At.unique ((valAt i li n).mp hn) ((valAt i li m).mp hm)
  · intro hz
    exact (valAt origin hz _).mpr init.2
  · intro i li nxt n hn
    exact (valAt _ nxt _).mpr ((paid i (lt_trans li high)).2.1 n ((valAt i li n).mp hn))
  · intro t i j li lj lw n m z hn hm act
    exact (valAt _ lw z).mpr
      (paidOp (charged _ lw) ((valAt i li n).mp hn) ((valAt j lj m).mp hm) act)
  · intro i j li lj n m hn hm
    exact readEq sc (lt_trans (eqLow li lj) low)
      ((valAt i li n).mp hn) ((valAt j lj m).mp hm)
  · intro i j li lj m hm
    exact (readBelow sc (lt_trans (memLow li lj) low) ((valAt j lj m).mp hm)).trans
      (exists_congr fun n => and_congr (valAt i li n).symm Iff.rfl)
  intro t x code e _ hx _ he hw z n tu j hit
  have real : Tuple (At w) e z :=
    tu.move (fun i l m => (valAt i (lt_trans l he) m).mp)
  have actual := (valAt x hx n).mp j
  obtain ⟨m,sm,hv,ok⟩ := paidSeek (charged _ hw) real actual hit
  exact ⟨(readLt sc (lt_trans (memLow hw hx) low) hv actual).mpr sm,
    m,sm,(valAt _ hw m).mpr hv,ok⟩

theorem inputSamples {e : GROWTH.Witness.Obstruction M} {x D : M} {w₀ w₂ : Site c.series (finite g p) d}
    (sc : Trial.Scored c g p v hi k r u w₀.point w.point w₂.point)
    (findings : GROWTH.Witness.Findings D x k w)
    (none : e.fails x s)
    (init : Number.Initial w) (paid : ∀ i, lt i k → Paid (requests M) pos i w) :
    ∃ f, GROWTH.Witness.Check e k (bit u) (bit f) := by
  have graph : Definable₂ (At w) := app₄ (valueDef g p pos d)
    (dt_const (w.point.col (num 0))) (dt_const w.point.arg) (dt_var 0) (dt_var 1)
  obtain ⟨j,f,values,answers⟩ :=
    sampleMasks graph k (Names.width (w.point.col (num 0)))
      (fun _ _ q => Names.fits_iff.mp (At.fit q)) (fun a b => At.unique a b)
  refine ⟨f,j,?_⟩
  intro a low
  have high := lt_trans (budgetLow a) low
  refine ⟨?_,GROWTH.Witness.validHere sc findings paid low
    (fun i hi => values i (lt_trans hi high)) none⟩
  exact paidSampleWithGraph sc init paid low (fun i hi => values i (lt_trans hi high))
    (F := fun code e => bit f (pair code e))
    (fun code e hc he => answers code e (lt_trans hc high) (lt_trans he high))

#print axioms inputSamples
end LTF.DESCENT.Readout
