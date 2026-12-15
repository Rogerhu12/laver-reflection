import LTF.DESCENT.TrialLogicDef

/-! Pass the logical clauses to a single definition on all codes.
In the backwards direction for a universal, a single fixed counterexample
address works at all sufficiently large cutoffs. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model
open LTF.LA2.Checker (opposite arrow equal quant)
open LTF.H6.Diagonal (Lookup existsLookup unique)
open LTF.H6.Assignment (Change dpLookup)
open LTF.TOP2.Branch (Traced Late Read Chosen Must Live Agree)
variable {M : Type} [Ops M] [IsPA M] {V : M → Prop} {k i j a q e f x y : M}

structure Truth (V : M → Prop) : Prop where
  neg : ∀ q e, V (pair (opposite q) e) ↔ ¬ V (pair q e)
  imp : ∀ q c e, V (pair (arrow q c) e) ↔ (V (pair q e) → V (pair c e))
  all : ∀ i q e,
    V (pair (quant i q) e) ↔ ∀ x f, Change e i x f → V (pair q f)

theorem trace (t : Traced V Logical) : Truth V where
  neg q e := by
    obtain ⟨_,_,a,h,l,r,s⟩ := t.two (pair (opposite q) e) (pair q e)
    rw [r,s]
    exact a.1 _ _ h l
  imp q c e := by
    obtain ⟨_,_,a,h,l,m,r,s,y⟩ := t.three (pair (arrow q c) e) (pair q e) (pair c e)
    rw [r,s,y]
    exact a.2.1 _ _ _ h l m
  all i q e := by
    constructor
    · intro hit x f edit
      obtain ⟨_,_,a,h,l,r,s⟩ := t.two (pair (quant i q) e) (pair q f)
      exact s.mpr (a.2.2.1 i q e f x h l edit (r.mp hit))
    intro yes
    apply Classical.byContradiction
    intro miss
    obtain ⟨f,g⟩ := LTF.H6.Assignment.replaceName i (fresh (pair (quant i q) e)) e
    obtain ⟨_,_,a,h,l,r,s⟩ := t.two (pair (quant i q) e) (pair q f)
    exact a.2.2.2 i q e f h l g (fun p => miss (r.mpr p)) (s.mp (yes _ _ g))

theorem coherent {P : M → M → Prop} (d : Definable₂ P) (late : Late P)
    (laws : ∀ k u, P k u → Logical k (bit u)) :
    Definable₂ (fun q e => Read P (pair q e)) ∧ Truth (Read P) :=
  ⟨holdDef (readDef d),trace (.ofLate late d laws)⟩

#print axioms coherent
end LTF.DESCENT.Trial
