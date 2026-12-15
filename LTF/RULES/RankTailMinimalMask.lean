import LTF.RULES.RankTailAtomicResponses
import LTF.RULES.RankTailLocality
import LTF.RULES.RankTailCodedCandidate
import LTF.RULES.BitOrder

/-! Internally minimal actual supporting masks. The minimum ranges over
subsets of an existing mask, preserves its original seed, and leaves the
actual finite table unchanged. Every extra signed assertion is essential
to one of the actual mask clauses. -/
namespace LTF.RULES.RankTail.MinimalMask
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h b seedP seedS oldP oldS p s u v c e point out : M}

/-- Inclusion of all arithmetic bits, including bits which do not
encode formula-assignment pairs. -/
def Subset (p old : M) := ∀ index, bit p index → bit old index

def Candidate (h b seedP seedS oldP oldS p s : M) :=
  Mask h b p s ∧ Free.Includes seedP seedS p s ∧
    Subset p oldP ∧ Subset s oldS

def Minimal (h b seedP seedS oldP oldS p s : M) :=
  Candidate h b seedP seedS oldP oldS p s ∧
    ∀ u v, Candidate h b seedP seedS oldP oldS u v →
      ¬ lt (add u v) (add p s)

theorem candidateDefined (h b seedP seedS oldP oldS : M) :
    Definable₂ (Candidate h b seedP seedS oldP oldS) := by
  unfold Definable₂ Candidate Subset Free.Includes
  repeat' first
    | apply maskDef h
    | apply dp_mark
    | apply dp_bit
    | apply dt_const
    | apply dt_var
    | apply dp_and
    | apply dp_imp
    | apply dp_all

private def SumCandidate (h b seedP seedS oldP oldS total : M) :=
  ∃ p s, total = add p s ∧ Candidate h b seedP seedS oldP oldS p s

private theorem sumDefined (h b seedP seedS oldP oldS : M) :
    Definable (SumCandidate h b seedP seedS oldP oldS) := by
  unfold Definable SumCandidate
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_eq (dt_var 2) (dt_add (dt_var 1) (dt_var 0)))
    (app₂ (candidateDefined h b seedP seedS oldP oldS) (dt_var 1) (dt_var 0))

/-- Leastness is PA-internal and applies equally to nonstandard codes. -/
theorem choose (source : Mask h b oldP oldS)
    (included : Free.Includes seedP seedS oldP oldS) :
    ∃ p s, Minimal h b seedP seedS oldP oldS p s := by
  have original : Candidate h b seedP seedS oldP oldS oldP oldS :=
    ⟨source,included,fun _ hit => hit,fun _ hit => hit⟩
  obtain ⟨total,⟨p,s,equal,member⟩,least⟩ :=
    Names.least (sumDefined h b seedP seedS oldP oldS)
      (add oldP oldS) ⟨oldP,oldS,rfl,original⟩
  subst total
  refine ⟨p,s,member,?_⟩
  intro u v next smaller
  exact least (add u v) smaller ⟨u,v,rfl,next⟩

theorem Minimal.mask (minimal : Minimal h b seedP seedS oldP oldS p s) :
    Mask h b p s := minimal.1.1

theorem Minimal.seed (minimal : Minimal h b seedP seedS oldP oldS p s) :
    Free.Includes seedP seedS p s := minimal.1.2.1

def Erase (p point out : M) :=
  ∀ index, bit out index ↔ bit p index ∧ index ≠ point

theorem erase (p point : M) : ∃ out, Erase p point out := by
  have predicate : Definable (fun index : M => bit p index ∧ index ≠ point) := by
    unfold Definable
    exact dp_and (dp_bit (dt_const p) (dt_var 0))
      (dp_not (dp_eq (dt_var 0) (dt_const point)))
  obtain ⟨out,_,matching⟩ := Coded.boundedCode predicate p
    (fun _ hit => Names.bit_lt hit.1)
  exact ⟨out,matching⟩

theorem Erase.forget (erased : Erase p point out) : Subset out p :=
  fun index hit => ((erased index).mp hit).1

theorem Erase.missing (erased : Erase p point out) : ¬ bit out point :=
  fun hit => ((erased point).mp hit).2 rfl

theorem Erase.keeps (erased : Erase p point out) {index : M}
    (different : index ≠ point) (hit : bit p index) : bit out index :=
  (erased index).mpr ⟨hit,different⟩

theorem Erase.strict (erased : Erase p point out) (present : bit p point) :
    lt out p :=
  BitOrder.strictSubset erased.forget present erased.missing

theorem Erase.seed {seed : M} (erased : Erase p (pair c e) out)
    (included : ∀ d f, mark seed d f → mark p d f)
    (missing : ¬ mark seed c e) :
    ∀ d f, mark seed d f → mark out d f := by
  intro d f hit
  apply erased.keeps ?_ (included d f hit)
  intro equal
  obtain ⟨rfl,rfl⟩ := pair_inj equal
  exact missing hit

/-- Removing a non-seed positive assertion really destroys the mask.
It does not merely cease to satisfy an auxiliary bookkeeping choice. -/
theorem Minimal.positiveEssential
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (present : mark p c e) (notSeed : ¬ mark seedP c e)
    (erased : Erase p (pair c e) out) :
    ¬ Mask h b out s := by
  intro changed
  have member : Candidate h b seedP seedS oldP oldS out s :=
    ⟨changed,⟨erased.seed minimal.seed.1 notSeed,minimal.seed.2⟩,
      fun index hit => minimal.1.2.2.1 index (erased.forget index hit),
      minimal.1.2.2.2⟩
  exact minimal.2 out s member (add_lt_add_right (erased.strict present) s)

theorem Minimal.negativeEssential
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (present : mark s c e) (notSeed : ¬ mark seedS c e)
    (erased : Erase s (pair c e) out) :
    ¬ Mask h b p out := by
  intro changed
  have member : Candidate h b seedP seedS oldP oldS p out :=
    ⟨changed,⟨minimal.seed.1,erased.seed minimal.seed.2 notSeed⟩,
      minimal.1.2.2.1,
      fun index hit => minimal.1.2.2.2 index (erased.forget index hit)⟩
  exact minimal.2 p out member (add_lt_add_left (erased.strict present) p)

/-- The support can be minimized without changing a single bit of the
actual table or choosing a new response. Both slices remain exact. -/
theorem response {r cut table : M}
    (actual : ResponsePrefixes.Family h r seedP seedS cut table) :
    ∃ oldP oldS p s u v,
      Minimal h cut seedP seedS oldP oldS p s ∧
      RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      GlobalFiniteTable h u v cut table := by
  obtain ⟨oldP,oldS,a,d,source,included,left,right,joint⟩ := actual
  obtain ⟨p,s,minimal⟩ := choose source included
  obtain ⟨u,newLeft⟩ := RankSlice.clip p r
  obtain ⟨v,newRight⟩ := RankSlice.clip s r
  have lower : Free.Includes u v a d := by
    constructor
    · intro c e hit
      exact left.keeps (newLeft.member hit)
        (minimal.1.2.2.1 _ (newLeft.forget hit))
    · intro c e hit
      exact right.keeps (newRight.member hit)
        (minimal.1.2.2.2 _ (newRight.forget hit))
  exact ⟨oldP,oldS,p,s,u,v,minimal,newLeft,newRight,joint.pull lower⟩

#print axioms choose
#print axioms erase
#print axioms Minimal.positiveEssential
#print axioms Minimal.negativeEssential
#print axioms response
end LTF.RULES.RankTail.MinimalMask
