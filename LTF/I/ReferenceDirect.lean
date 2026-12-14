import LTF.I.ReferenceScan
import LTF.I.ReferenceWidth

/-! Exact direct references and unconditional generalization across all
three formats of the fixed proof predicate. -/
namespace LTF.I.References
open Laver.Arith (Proof)
open LTF.A.Model LTF.B LTF.B.HeadCheck
variable {M : Type} [Ops M] [IsPA M] {d q z p i j x a : M}

theorem directMP (h : Direct d q) (e : d = row z (three 1 i j a) p) :
    q = z ∧ ∃ u v, Drops p i u ∧ Checked u (impCode a q) ∧ Drops p j v ∧ Checked v a := by
  subst d
  obtain ⟨clean,read⟩ := scanOut h
  have eq := outputField read
  subst q
  obtain ⟨u,v,du,nu,ru,dv,nv,rv⟩ := goodMP (clean _ _ (drops_start _) (nonzero _ _))
  exact ⟨rfl,u,v,du,recheck clean (drops_next _ du) nu ru,
    dv,recheck clean (drops_next _ dv) nv rv⟩

theorem directGen (h : Direct d q) (e : d = row z (three 2 i x a) p) :
    q = z ∧ q = allCode x a ∧ ∃ u, Drops p i u ∧ Checked u a := by
  subst d
  obtain ⟨clean,read⟩ := scanOut h
  have eq := outputField read
  subst q
  obtain ⟨bindEq,u,du,nu,ru⟩ := goodGen (clean _ _ (drops_start _) (nonzero _ _))
  exact ⟨rfl,bindEq,u,du,recheck clean (drops_next _ du) nu ru⟩

omit [IsPA M] in
theorem formats (h : Checked d q) : Direct d q ∨ Fixed d q ∨ Spliced d q := by
  unfold Checked B.prfTE at h
  rw [prfAt,satUnion,satUnion,satGraph,valPair] at h
  exact h

theorem generalization : Gen := by
  intro M _ _ d q z p i x a h e
  rcases formats h with hs | hf | hm
  · exact directGen hs e
  · exact (fixedGen hf e).elim (fun r => directGen r e) id
  · exact (spliceNotGen hm e).elim

theorem genReferences :
    Proof [] (.imp (.and Lines.active (Instruction.gen (.var 0))) (genResult none)) :=
  genPA generalization

theorem genPrior (r : Lines.Reading) :
    Proof r.context (.imp (Lines.table r.truth).gen (genResult (some r.truth))) :=
  genContext generalization r


/-- Even if t also has fixed or spliced witnesses for another checked
conclusion, one successful raw scan is enough for both whole suffixes. -/
def scanned : Laver.Arith.Form 7 :=
  .ex ((Raw.verify embedding).graph (Internal.pairT (.var 1) (.var 0)) (.num 1))

private theorem uniqueOut (h : Checked d q) (e : d = row z (three 1 i j a) p) : q = z := by
  rcases formats h with hs|hf|hm
  · exact (directMP hs e).1
  · exact (fixedMP hf e).elim (fun s => (directMP s e).1) And.left
  · exact (spliceMP hm e).1

private theorem scannedAt (T : Option (Laver.Arith.Form 7)) (ρ : Fin 6 → M) (t : M)
    (pr : Prior T ρ t) (hs : sat (ext t ρ) scanned) :
    sat (ext t ρ) (.imp (.and Lines.active (Instruction.mp (.var 0))) (mpResult T)) := by
  rw [scanned,sat_ex] at hs
  obtain ⟨b,hb⟩ := hs
  rw [satGraph,valPair] at hb
  change Direct t b at hb
  refine LTF.I.References.applyMP T ρ t ?_ pr
  intro q z p i j a h e
  have good := directMP hb e
  have eq := (uniqueOut h e).trans good.1.symm
  rw [eq]
  exact good

theorem scannedPA :
    Proof [] (.imp scanned (.imp (.and Lines.active (Instruction.mp (.var 0))) (mpResult none))) := by
  apply consequence
  intro M _ _ σ _
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  exact fun h => scannedAt none ρ t (fun _ _ _ _ _ => True.intro) h

theorem scannedPrior (r : Lines.Reading) :
    Proof r.context (.imp scanned (.imp (Lines.table r.truth).mp (mpResult (some r.truth)))) := by
  apply consequence
  intro M _ _ σ ctx
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  exact fun h => scannedAt (some r.truth) ρ t (prior r ρ t ctx) h

end LTF.I.References
