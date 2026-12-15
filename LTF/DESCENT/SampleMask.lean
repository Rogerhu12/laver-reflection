import LTF.DESCENT.SampleUniform
import LTF.DESCENT.ValueTuple
import LTF.A.SubSupport

/-! Encode the graph of a bounded family of values.  The second
mask records truth on the tuples read from that very graph. -/
namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.RULES.LongTrial.Number
variable {M : Type} [Ops M] [IsPA M] {A : M → M → Prop}

private theorem pairMask (da : Definable₂ A) (k l : M) :
    ∃ u, ∀ i n, J u i n ↔ lt i k ∧ lt n l ∧ A i n := by
  let B := fun q => ∃ i n, q = pair i n ∧ lt i k ∧ lt n l ∧ A i n
  have db : Definable B := by
    unfold Definable B
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_and (dp_lt (dt_var 1) (dt_const k))
        (dp_and (dp_lt (dt_var 0) (dt_const l)) (app₂ da (dt_var 1) (dt_var 0))))
  have small : ∀ q, B q → lt q (pair k l) := by
    rintro _ ⟨i,n,rfl,hi,hn,_⟩
    exact pair_lt_pair hi hn
  obtain ⟨u,h⟩ := Inst.bounded_bits db _ small
  refine ⟨u,?_⟩
  intro i n
  apply (h (pair i n)).trans
  constructor
  · rintro ⟨j,m,eq,b⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact b
  exact fun b => ⟨i,n,rfl,b⟩

private theorem answersDef (u : M) :
    Definable₂ (fun c e => ∃ a, Tuple (J u) e a ∧ Holds c a) := by
  unfold Definable₂
  apply dp_ex
  exact dp_and
    (app₄ digitTupleDef (dt_const u) (dt_const u) (dt_var 2) (dt_var 0))
    (app₂ LTF.SUPPLY.Output.holdsDef (dt_var 1) (dt_var 0))

theorem sampleMasks (da : Definable₂ A) (k l : M)
    (bound : ∀ i n, A i n → lt n l)
    (one : ∀ {i n m}, A i n → A i m → n = m) :
    ∃ u f, (∀ i, lt i k → ∀ n, J u i n ↔ A i n) ∧
      ∀ c e, lt c k → lt e k → ∀ a, Tuple (J u) e a → (bit f (pair c e) ↔ Holds c a) := by
  obtain ⟨u,r⟩ := pairMask da k l
  have single : ∀ {i n m}, J u i n → J u i m → n = m := by
    intro i n m hn hm
    exact one ((r i n).mp hn).2.2 ((r i m).mp hm).2.2
  obtain ⟨f,g⟩ := pairMask (answersDef u) k k
  refine ⟨u,f,?_,?_⟩
  · intro i hi n
    exact (r i n).trans ⟨fun q => q.2.2,fun q => ⟨hi,bound i n q,q⟩⟩
  intro c e hc he a t
  apply (g c e).trans
  constructor
  · rintro ⟨_,_,b,q,hit⟩
    rw [Tuple.unique t q single]
    exact hit
  exact fun hit => ⟨hc,he,a,t,hit⟩

#print axioms sampleMasks
end LTF.DESCENT.Readout
