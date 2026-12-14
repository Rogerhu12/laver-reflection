import LTF.TOP3.Register

/-! Read either tag of the last genuine clause. A proof head carries
the source of its leaf, whereas a ticket head carries its previous
index and both previous formula codes. -/
namespace LTF.TOP3.Register
open Laver.Arith (Term)
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal LTF.B.Internal.Replay
open LTF.I.References
open LTF.LA2
variable {M : Type} [Ops M] [IsPA M] {n : Nat} {i a b x d l w q : M}

private theorem toNumbers (h : Shape x) (eq : x = H.pack 1 [i,a,b]) : RegistersAt i a b := by
  cases h with
  | proof => exact (oneNe (pair_inj eq).1.symm).elim
  | ticket j u v ok =>
    have e := pair_inj (pair_inj eq).2
    have f := pair_inj e.2
    rw [← e.1,← f.1,← (pair_inj f.2).1]
    exact ok

private theorem toProof (h : Shape x) (eq : x = recCode d w l q) : Source d q := by
  cases h with
  | ticket => exact (oneNe (pair_inj eq).1).elim
  | proof _ _ _ _ ok =>
    have e := pair_inj (pair_inj eq).2
    have f := pair_inj (pair_inj (pair_inj e.2).2).2
    rw [← e.1,← f.1]
    exact ok

theorem previous (h : Has i a b) : RegistersAt i a b := by
  let z := H.pack 1 [i,a,b]
  have hn : z ≠ num 0 := nonzero _ _
  obtain ⟨c,hc,γ,e,p,_⟩ :=
    splitHorn (ext z Fin.elim0) fixedRules (.var 0) hn h
  exact toNumbers (fixedGives c hc γ p) e

theorem fixedSource (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ (accepts fixedRules d q)) : Source (val ρ d) (val ρ q) := by
  obtain ⟨w,l,c,hc,γ,e,p,_⟩ := fixedInversion ρ d q h
  exact toProof (fixedGives c hc γ p) e

theorem source (ρ : Fin 8 → M) (h : sat ρ (prfAt (.var 1) (.var 0))) :
    Source (ρ 1) (ρ 0) := by
  rw [prfAt,satUnion,satUnion] at h
  rcases h with hs|hf|hp
  · intro q p i z hi e
    rw [satGraph,valPair] at hs
    change Runs (B.Raw.verify B.embedding) (pair (ρ 1) (ρ 0)) (num 1) at hs
    rw [e] at hs
    have got := Scan.verify hi hs
    exact ⟨got.1,.inl got.2⟩
  · exact fixedSource ρ (.var 1) (.var 0) hf
  · intro q p i z _ e
    exact (L1.ZFStep.noSplice ρ q (pair i z) p e hp).elim

#print axioms previous
#print axioms source
end LTF.TOP3.Register
