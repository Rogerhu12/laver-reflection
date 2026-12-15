import LTF.TOPQUOT.JointGround
import LTF.RULES.LongTrialFailure

/-! Scale the original failed trial to meet the combined request.
Both observation lists use the same numeral table and the same late
point. An arbitrary extra lower bound may depend on the particular
arithmetic input and is kept through the selection. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command LTF.DESCENT
open LTF.TOP3.Command.Heredity.Expiry
open LTF.TOP3.Command.Heredity (Graded)
open LTF.RULES.LongTrial (Counter)
variable {M : Type} [Ops M] [IsPA M] {D b a q bound : M}
  {Q : M → (M → Prop) → (M → Prop) → Prop}

def Realizes (D bound : M) (Q : M → (M → Prop) → (M → Prop) → Prop) :=
  ∀ {s t h H l X J z d k v : M} {T : E.Coded.PAQuery.Table s t}
    (sync : Synced T h H l X J) {P : Slots T h M} {raw : Tri M} {rank : M → M}
    {g : Graded P raw rank s} {p : Env.Finite P z} {hi : lt d H},
    Certified sync.toChain g p v d → Legal sync.toChain g p v hi →
    lt (num 1) h → lt k h → lt bound k → le (num Trial.supportCost) k →
    le (num 20) d → lt (S d) H → le (Trial.fresh k) d → le (pair (num 20) k) d →
    le (TOPJOIN.cost D k k) l → ∃ u y, Joint D Q k (bit u) (bit y)

theorem jointLate (atTable : Realizes D bound Q) (ρ : Fin 8 → M)
    (bad : SatCtx (TOP2.Branch.base ρ) I.Schedule.bad) (n : M) :
    ∃ k u y, lt n k ∧ Joint D Q k (bit u) (bit y) := by
  let k := pair (pair n bound) (num Trial.supportCost)
  let d := pair (Trial.fresh k) (pair (num 20) k)
  let count := pair (S d) (TOPJOIN.cost D k k)
  obtain ⟨r,cov⟩ := TOP2.Branch.Trial.allCovers ρ bad count
  obtain ⟨η,ok,_,eq,high,floor⟩ := TOP2.Branch.Demand.unpack ρ cov
  have left : lt (S d) (η 32) := by rw [← eq]; exact fst_lt_pair ..
  have right : lt (TOPJOIN.cost D k k) (η 32) := by rw [← eq]; exact snd_lt_pair ..
  have extra := lt_trans left high
  have hi := lt_trans (lt_succ_self _) extra
  have width : lt (pair (num 20) k) d := snd_lt_pair ..
  have height : lt k (S (η 21)) :=
    lt_trans (lt_of_lt_of_le (lt_trans (snd_lt_pair ..) (lt_trans width hi)) floor)
      (lt_succ_self _)
  have pos := Command.baseHigh η ok
  have sync := (Command.checked η ok).2
  obtain ⟨z,P,raw,rank,p,g⟩ := Heredity.LayerCode.build (actual η ok)
    (lt_trans zero_lt_one pos) (η 26)
  obtain ⟨v,tbl,logic⟩ := written sync.toChain g p hi
  have large : lt (pair n bound) k := fst_lt_pair ..
  obtain ⟨u,y,take⟩ := atTable sync tbl logic pos height (lt_trans (snd_lt_pair ..) large)
    (le_of_lt (snd_lt_pair ..)) (le_of_lt (lt_trans (fst_lt_pair ..) width)) extra
    (le_of_lt (fst_lt_pair ..)) (le_of_lt width) (le_of_lt (lt_trans right (lt_succ_self _)))
  exact ⟨k,u,y,lt_trans (fst_lt_pair ..) large,take⟩

theorem fromCounter (atTable : Realizes D bound Q)
    (fail : sat (High.args b a D) I.datum.fails) (c : Counter b a D q) :
    ∀ n, ∃ k u y, lt n k ∧ Joint D Q k (bit u) (bit y) := by
  have accepted := (High.accepted_iff b a D).mpr ⟨q,c.1,c.2.1⟩
  have nil : SatCtx (High.args b a D) [] := fun _ j => (List.not_mem_nil j).elim
  let ρ := ext q (ext D (ext b (ext a (ext D (High.args b a D)))))
  exact jointLate atTable ρ ((nil.cons accepted).cons fail)

#print axioms jointLate
#print axioms fromCounter
end LTF.TOPQUOT
