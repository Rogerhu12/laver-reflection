import LTF.RULES.NormShape
import LTF.RULES.LiveMap

/-! Opposite original signs cannot occur at two well-formed codes with
the same normal form. The induction bound is a common maximum of the
two source codes, including collisions within one source support. -/
namespace LTF.RULES.NormImages
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (chart)
open LTF.H6.Free
open LTF.LA2.Checker (WF)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]

def Separated (h a b : M) :=
  ∀ u e d, WF a → WF b → Norm.Graph u e a d → Norm.Graph u e b d →
    ¬ (Positive (names h) (chart selector) a e ∧ Negative (names h) (chart selector) b e)

private theorem separatedDef (h : M) : Definable₂ (Separated h) := by
  unfold Definable₂ Separated
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply app₁ wfDefined <;> apply dt_var
  apply dp_imp
  · apply app₁ wfDefined <;> apply dt_var
  apply dp_imp
  · apply app₄ Norm.defGraph <;> apply dt_var
  apply dp_imp
  · apply app₄ Norm.defGraph <;> apply dt_var
  apply dp_not
  apply dp_and
  · apply DistCode.positiveDef selector
    · apply dt_const
    · apply dt_var
    · apply dt_var
  · apply DistCode.negativeDef selector
    · apply dt_const
    · apply dt_var
    · apply dt_var

variable {h q u e a b d : M}

private theorem tagClash {i j : Nat} {s t : M} (ne : i ≠ j)
    (eq : pair (num i) s = pair (num j) t) : False :=
  ne (num_inj.mp (pair_inj eq).1)

private theorem allConflict {i : M}
    (smaller : ∀ a b, lt a q → lt b q → Separated h a b)
    (aq : le (atom 4 i a) q) (bq : le (atom 4 i b) q)
    (wa : WF a) (wb : WF b)
    (ga : Norm.Graph u e (atom 4 i a) d) (gb : Norm.Graph u e (atom 4 i b) d)
    (yes : Positive (names h) (chart selector) (atom 4 i a) e)
    (no : Negative (names h) (chart selector) (atom 4 i b) e) : False := by
  obtain ⟨u',c,rfl,au,ha⟩ := ga.all
  obtain ⟨v',z,eq,av,hb⟩ := gb.all
  have bodyEq : c = z := (pair_inj (pair_inj (pair_inj eq).2).2).1
  rw [← bodyEq] at hb
  obtain ⟨x,dx,_,f,step,bad⟩ := selectorCounter no
  have good := positiveInstance yes dx step
  obtain ⟨r,gr⟩ := Norm.total f a u
  obtain ⟨s,gs⟩ := Norm.total f b u
  obtain ⟨t,gt⟩ := Norm.total f c u
  have rt := NormTransport.underBinder wa au step.1 ha gr gt
  have st := NormTransport.underBinder wb av step.1 hb gs gt
  rw [rt] at gr
  rw [st] at gs
  exact smaller a b (lt_of_lt_of_le (Choice.rightSmall 4 i a) aq)
    (lt_of_lt_of_le (Choice.rightSmall 4 i b) bq) u f t wa wb gr gs ⟨good,bad⟩

theorem leafConflict
    (smaller : ∀ a b, lt a q → lt b q → Separated h a b)
    (aq : le a q) (bq : le b q) (wa : WF a) (wb : WF b)
    (ga : Norm.Graph u e a d) (gb : Norm.Graph u e b d)
    (la : Leaf a) (lb : Leaf b)
    (yes : Positive (names h) (chart selector) a e)
    (no : Negative (names h) (chart selector) b e) : False := by
  obtain ⟨i,j,ka⟩ := la
  rcases ka with rfl | rfl | rfl
  · obtain ⟨r,s,rfl,hi,hj⟩ := ga.eq
    have moved := (SubstitutionEnv.equalityOfReads (D := names h) (W := chart selector)
      (aliasReads hi) (aliasReads hj)).1.mp yes
    obtain ⟨k,l,kb⟩ := lb
    rcases kb with rfl | rfl | rfl
    · obtain ⟨v,w,eq,hk,hl⟩ := gb.eq
      have bad := (SubstitutionEnv.equalityOfReads (D := names h) (W := chart selector)
        (aliasReads hk) (aliasReads hl)).2.mp no
      rw [← eq] at bad
      exact Free.exclude moved bad
    · obtain ⟨_,_,eq,_,_⟩ := gb.mem
      exact tagClash (by decide : 0 ≠ 1) eq
    · obtain ⟨_,_,eq,_,_⟩ := gb.all
      exact tagClash (by decide : 0 ≠ 4) eq
  · obtain ⟨r,s,rfl,hi,hj⟩ := ga.mem
    have moved := (SubstitutionEnv.membershipOfReads (D := names h) (W := chart selector)
      (aliasReads hi) (aliasReads hj)).1.mp yes
    obtain ⟨k,l,kb⟩ := lb
    rcases kb with rfl | rfl | rfl
    · obtain ⟨_,_,eq,_,_⟩ := gb.eq
      exact tagClash (by decide : 1 ≠ 0) eq
    · obtain ⟨v,w,eq,hk,hl⟩ := gb.mem
      have bad := (SubstitutionEnv.membershipOfReads (D := names h) (W := chart selector)
        (aliasReads hk) (aliasReads hl)).2.mp no
      rw [← eq] at bad
      exact Free.exclude moved bad
    · obtain ⟨_,_,eq,_,_⟩ := gb.all
      exact tagClash (by decide : 1 ≠ 4) eq
  · obtain ⟨_,r,root,_,_⟩ := ga.all
    obtain ⟨k,l,kb⟩ := lb
    rcases kb with rfl | rfl | rfl
    · obtain ⟨_,_,eq,_,_⟩ := gb.eq
      exact tagClash (by decide : 4 ≠ 0) (root.symm.trans eq)
    · obtain ⟨_,_,eq,_,_⟩ := gb.mem
      exact tagClash (by decide : 4 ≠ 1) (root.symm.trans eq)
    · obtain ⟨_,_,eq,_,_⟩ := gb.all
      have names : i = k := (pair_inj (pair_inj (root.symm.trans eq)).2).1
      subst k
      exact allConflict smaller aq bq (wfAll wa) (wfAll wb) ga gb yes no

private theorem booleanConflict
    (smaller : ∀ a b, lt a q → lt b q → Separated h a b)
    (nonleaf : ¬ Leaf q)
    (aq : le a q) (bq : le b q) (wa : WF a) (wb : WF b)
    (ga : Norm.Graph u e a d) (gb : Norm.Graph u e b d)
    (yes : Positive (names h) (chart selector) a e)
    (no : Negative (names h) (chart selector) b e) : False := by
  obtain ⟨p₀,s₀,live₀,yes₀⟩ := Stable.positiveIff.mp yes
  obtain ⟨p₁,s₁,live₁,no₁⟩ := Stable.negativeIff.mp no
  obtain ⟨p,s,live,left,right⟩ := live₀.merge live₁
  have collision (c z r : M) (hc : lt c (S q)) (hz : lt z (S q))
      (wc : WF c) (wz : WF z) (lc : Leaf c) (lz : Leaf z)
      (gc : Norm.Graph u e c r) (gz : Norm.Graph u e z r)
      (pos : Positive (names h) (chart selector) c e)
      (neg : Negative (names h) (chart selector) z e) : False := by
    have cq : lt c q := by
      rcases lt_succ.mp hc with low | eq
      · exact low
      · exact (nonleaf (eq ▸ lc)).elim
    have zq : lt z q := by
      rcases lt_succ.mp hz with low | eq
      · exact low
      · exact (nonleaf (eq ▸ lz)).elim
    exact smaller c z cq zq u e r wc wz gc gz ⟨pos,neg⟩
  obtain ⟨k,t,w,laws,compatible,bound,reads⟩ :=
    LiveMap.sourceOnly (n := S q) (e := e) (CodeMap.normDefined u e) wfDefined
      (CodeMap.normMorphism u e) (fun _ wf => wfNeg wf) (fun _ _ wf => wfImp wf)
      live (fun _ _ _ leaf graph => CodeMap.normLeaf graph leaf) collision
  have lowA := lt_succ.mpr aq
  have lowB := lt_succ.mpr bq
  have bitA := ((yes₀.mono left) w (compatible.atCode lowA)).mpr trivial
  have bitD := (reads a d lowA wa ga).mp bitA
  have bitB := (reads b d lowB wb gb).mpr bitD
  exact ((no₁.mono right) w (compatible.atCode lowB)).mp bitB

/-- The two source codes are bounded by their maximum, so every pair
of leaf subcodes needed by the Boolean step is strictly smaller. -/
theorem coherent (h a b : M) : Separated h a b := by
  let P := fun q => ∀ a b, le a q → le b q → Separated h a b
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_imp
    · unfold le
      apply dp_or
      · apply dp_lt <;> apply dt_var
      · apply dp_eq <;> apply dt_var
    apply dp_imp
    · unfold le
      apply dp_or
      · apply dp_lt <;> apply dt_var
      · apply dp_eq <;> apply dt_var
    apply app₂ (separatedDef h) <;> apply dt_var
  have every (q : M) : P q := by
    apply strong_induction_on q dp
    intro q ih a b aq bq u e d wa wb ga gb signed
    have smaller (c z : M) (cq : lt c q) (zq : lt z q) : Separated h c z := by
      rcases lt_trichotomy c z with lower | eq | lower
      · exact ih z zq c z (.inl lower) (le_refl _)
      · subst z
        exact ih c cq c c (le_refl _) (le_refl _)
      · exact ih c cq c z (le_refl _) (.inl lower)
    by_cases low : lt a q ∧ lt b q
    · exact smaller a b low.1 low.2 u e d wa wb ga gb signed
    have top : a = q ∨ b = q := by
      rcases aq with smallerA | eq
      · exact .inr (bq.resolve_left (fun smallerB => low ⟨smallerA,smallerB⟩))
      · exact .inl eq
    by_cases leafA : Leaf a
    · have leafB := leafReflect wb gb (CodeMap.normLeaf ga leafA)
      exact leafConflict smaller aq bq wa wb ga gb leafA leafB signed.1 signed.2
    have leafB : ¬ Leaf b := fun lb => leafA (leafReflect wa ga (CodeMap.normLeaf gb lb))
    have nonleaf : ¬ Leaf q := by
      rcases top with eq | eq
      · rw [← eq]
        exact leafA
      · rw [← eq]
        exact leafB
    exact booleanConflict smaller nonleaf aq bq wa wb ga gb signed.1 signed.2
  rcases lt_trichotomy a b with lower | eq | lower
  · exact every b a b (.inl lower) (le_refl _)
  · subst b
    exact every a a a (le_refl _) (le_refl _)
  · exact every a a b (le_refl _) (.inl lower)

theorem noOpposite (wa : WF a) (wb : WF b)
    (ga : Norm.Graph u e a d) (gb : Norm.Graph u e b d)
    (yes : Positive (names h) (chart selector) a e)
    (no : Negative (names h) (chart selector) b e) : False :=
  coherent h a b u e d wa wb ga gb ⟨yes,no⟩

theorem forward (wa : WF a) (graph : Norm.Graph u e a d)
    (yes : Positive (names h) (chart selector) a e)
    (no : Negative (names h) (chart selector) d e) : False :=
  noOpposite wa (formed wa graph) graph (NormTransport.idempotent wa graph) yes no

theorem backward (wa : WF a) (graph : Norm.Graph u e a d)
    (yes : Positive (names h) (chart selector) d e)
    (no : Negative (names h) (chart selector) a e) : False :=
  noOpposite (formed wa graph) wa (NormTransport.idempotent wa graph) graph yes no

#print axioms forward
#print axioms backward
#print axioms leafConflict
#print axioms coherent
#print axioms noOpposite
end LTF.RULES.NormImages
