import LTF.DESCENT.TrialExtras
import LTF.TOP2.BranchChecked

/-! Root requirements are arithmetical even for nonstandard formula
and origin codes. The time guard and the truth address are both
eventually below the cutoff. Nothing is assumed of the relation
between the selected prefixes at two different cutoffs. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.TOP2.Branch (Late Read Traced)
open LTF.TOP3.Command LTF.TOP3.Command.Heredity.Expiry
open LTF.TOP3.Command.Heredity (Graded)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a x y z n m r l u : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}
  {w o last : Assign c g p d}

open LTF.B.HeadCheck LTF.TOP3
open LTF.TOP2.Branch (base)

def Roots (A : M → M → Prop) (k : M) (V : M → Prop) :=
  ∀ q z e, A q z → lt (Wire.price q (one 7 z)) k →
    lt (pair q e) k → V (pair q e)

theorem rootsDef {A : M → M → Prop} (da : Definable₂ A) :
    Definable₂ (fun k u : M => Roots A k (bit u)) := by
  unfold Definable₂ Roots Wire.price Wire.amount one
  repeat' first
    | apply app₂ da
    | apply dp_bit
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_pair
    | apply dt_mul
    | apply dt_pow
    | apply dt_var
    | apply dt_const

theorem rootsAt {A : M → M → Prop} {V : M → Prop} (tr : Traced V (Roots A))
    (hit : A q z) (e : M) : V (pair q e) := by
  obtain ⟨_,_,h,l,m,_,r⟩ := tr.two (Wire.price q (one 7 z)) (pair q e)
  exact r.mpr (h q z e hit l m)

def Pays (A : M → M → Prop) :=
  ∀ {s t h H l X b d v : M} {T : Table s t} {P : Slots T h M}
    {raw : Tri M} {rank : M → M} {g : Graded P raw rank s} {p : Env.Finite P b}
    {c : Chain T h H l X} {hi : lt d H}, Certified c g p v d → Legal c g p v hi →
    lt (num 1) h → le (num 2) d → ∀ q z, lt q d → A q z →
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (Wire.price q (one 7 z)) q

def Request (A : M → M → Prop) (fs : List B.Fm) (k : M) (V : M → Prop) :=
  Roots A k V ∧ Apart k V ∧ Extra fs k V

variable {fs : List B.Fm} {cost : Nat}

theorem paidDiagram {A : M → M → Prop} (source : Pays A)
    (payMore : Added.Paid fs cost) (height : lt k h) (budget : le (num cost) k)
    (c : Chain T h H l X) (pos : lt (num 1) h)
    (hd : lt (S (fresh k)) H) (len : le (LTF.TOP2.Price.cost k k) l) :
    ∃ u, Diagram k (bit u) ∧ Request A fs k (bit u) := by
  have start := lt_trans zero_lt_one pos
  have hi := lt_trans (lt_succ_self _) hd
  obtain ⟨b,P,raw,rank,p,g⟩ := LTF.TOP3.Command.Heredity.LayerCode.build T start s
  have f := c.series.front (num 0) (zero_le _)
  have init : Names.Ok s (c.series.col (num 0) (num 0)) (Names.beta (num 0)) :=
    ⟨f.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le start f.start)⟩
  obtain ⟨v,tbl,logic⟩ := written c g p hi
  obtain ⟨u,w,o,last,sc⟩ := pay (C := c) (p := finite g p) tbl hi hd
    (le_refl _) len (oldPresent g p init)
  have mark : le (num 2) (fresh k) := by
    rw [numeral 1]
    exact succ_le_of_lt (defaultBelow _)
  refine ⟨u,diagram sc,?_,localApart sc,localExtra payMore sc logic height budget⟩
  intro q z e h small l
  exact sc.valid l (le_of_lt small)
    (source tbl logic pos mark q z (lowCode l sc.room) h)

theorem cofinal {A : M → M → Prop} (source : Pays A)
    (payMore : Added.Paid fs cost) (ρ : Fin 8 → M)
    (bad : SatCtx (base ρ) I.Schedule.bad) :
    Late (fun k u : M => Diagram k (bit u) ∧ Request A fs k (bit u)) := by
  intro n
  let k := pair n (num cost)
  let count := pair (S (fresh k)) (LTF.TOP2.Price.cost k k)
  obtain ⟨r,cov⟩ := TOP2.Branch.Trial.allCovers ρ bad count
  obtain ⟨η,ok,_,eq,high,floor⟩ := TOP2.Branch.Demand.unpack ρ cov
  have left : lt (S (fresh k)) (η 32) := by rw [← eq]; exact fst_lt_pair ..
  have right : lt (LTF.TOP2.Price.cost k k) (η 32) := by rw [← eq]; exact snd_lt_pair ..
  have height : lt k (S (η 21)) :=
    lt_trans (lt_of_lt_of_le
      (lt_trans (freshAbove k) (lt_trans (lt_succ_self _) (lt_trans left high))) floor)
      (lt_succ_self _)
  obtain ⟨u,t⟩ := paidDiagram source payMore height (le_of_lt (snd_lt_pair ..))
    (Command.checked η ok).2.toChain (Command.baseHigh η ok)
    (lt_trans left high) (le_of_lt (lt_trans right (lt_succ_self _)))
  exact ⟨k,u,fst_lt_pair ..,t⟩

theorem fromTrials {A : M → M → Prop} (da : Definable₂ A) (source : Pays A)
    (payMore : Added.Paid fs cost) (ρ : Fin 8 → M) (bad : SatCtx (base ρ) I.Schedule.bad) :
    ∃ V : M → Prop, Definable V ∧ Truth V ∧ Atomic V ∧
      (∀ q z, A q z → ∀ e, V (pair q e)) ∧ (∀ x y, R V x y → ¬ R V y x) ∧
      ∀ f ∈ fs, ∀ e, V (pair (num f.code) e) := by
  have defQ : Definable₂ (fun k u : M => Request A fs k (bit u)) :=
    dp_and (rootsDef da) (dp_and apartDef (extraDef fs))
  obtain ⟨V,d,l,a,tr⟩ := selectDiagram (Q := Request A fs) defQ (cofinal source payMore ρ bad)
  have rt : Traced V (Roots A) := tr.map (fun _ _ h => h.1)
  have sep : Traced V Apart := tr.map (fun _ _ h => h.2.1)
  have more : Traced V (Extra fs) := tr.map (fun _ _ h => h.2.2)
  exact ⟨V,d,l,a,fun _ _ h => rootsAt rt h,apartAt sep,extraAt more⟩

#print axioms fromTrials
end LTF.DESCENT.Trial
