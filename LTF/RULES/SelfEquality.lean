import LTF.RULES.NormCanonical
import LTF.RULES.EqualityCompletion
import LTF.RULES.LiveSaturate
import LTF.RULES.SelfExtension

/-! A single table satisfies self-instantiation and every actual
internally checked equality-substitution instance in its prefix. -/
namespace LTF.RULES.SelfEquality
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open Free
variable {M : Type} [Ops M] [IsPA M]
variable {h p s e cut w negative : M}

theorem selfLaw
    (compatible : Compatible p s cut e w)
    (closed : Stable.SelfClosed p s e cut)
    (aligned : NormCanonical.Aligned cut e w)
    (origins : NormCanonical.Origins p cut e w)
    (plain : NormCanonical.Plain p cut e w) : SelfExtension.Law cut w := by
  intro i a small trueAll
  have bodySmall : lt a cut := lt_trans (Choice.rightSmall 4 i a) small
  by_cases wf : LTF.LA2.Checker.WF (atom 4 i a)
  · obtain ⟨c,d,sourceSmall,sourceWF,sourceHit,outer,source⟩ :=
      origins (atom 4 i a) small wf ⟨i,a,.inr (.inr rfl)⟩ trueAll
    have sourceLeaf := NormImages.leafReflect sourceWF source
      (CodeMap.normLeaf outer ⟨i,a,.inr (.inr rfl)⟩)
    obtain ⟨u,b,rfl,au,ga⟩ := outer.all
    obtain ⟨j,c,kind⟩ := sourceLeaf
    rcases kind with rfl | rfl | rfl
    · obtain ⟨_,_,eq,_,_⟩ := source.eq
      have bad : (4 : Nat) = 0 := num_inj.mp (pair_inj eq).1
      omega
    · obtain ⟨_,_,eq,_,_⟩ := source.mem
      have bad : (4 : Nat) = 1 := num_inj.mp (pair_inj eq).1
      omega
    · obtain ⟨v,d,eq,av,gc⟩ := source.all
      have binder : i = j := (pair_inj (pair_inj eq).2).1
      subst j
      have bodies : b = d := (pair_inj (pair_inj (pair_inj eq).2).2).1
      rw [← bodies] at gc
      have otherSmall : lt c cut := lt_trans (Choice.rightSmall 4 i c) sourceSmall
      have trueBody := (closed i c sourceSmall sourceHit w
        (compatible.atCode otherSmall)).mpr trivial
      have wa := NormImages.wfAll wf
      have wc := NormImages.wfAll sourceWF
      obtain ⟨z,hz⟩ := Diagonal.existsLookup e i
      have unchanged : Assignment.Change e i z e := ⟨hz,fun _ _ _ h => h⟩
      obtain ⟨a',ha⟩ := Norm.total e a (num 0)
      obtain ⟨c',hc⟩ := Norm.total e c (num 0)
      obtain ⟨b',hb⟩ := Norm.total e b (num 0)
      have ea := NormTransport.underBinder wa au unchanged ga ha hb
      have ec := NormTransport.underBinder wc av unchanged gc hc hb
      rw [ea] at ha
      rw [ec] at hc
      exact (aligned a c b' bodySmall otherSmall wa wc ha hc).mpr trueBody
  · have marked := (plain (atom 4 i a) small wf ⟨i,a,.inr (.inr rfl)⟩).mp trueAll
    exact (closed i a small marked w (compatible.atCode bodySmall)).mpr trivial

theorem equalityLaw
    (compatible : Compatible p s cut e w)
    (aligned : NormCanonical.Aligned cut e w)
    (spec : EqualitySupport.At cut e negative)
    (keepAtoms : Includes (num 0) negative p s) : EqualityCompletion.Law cut w := by
  intro x y a d small wf safe run
  have inner : lt (atom 3 a d) cut :=
    lt_trans (Choice.rightSmall 3 (atom 0 x y) (atom 3 a d)) small
  have left : lt a cut := lt_trans (Choice.leftSmall 3 a d) inner
  have right : lt d cut := lt_trans (Choice.rightSmall 3 a d) inner
  have eqSmall : lt (atom 0 x y) cut :=
    lt_trans (Choice.leftSmall 3 (atom 0 x y) (atom 3 a d)) small
  apply (compatible.imp small).mpr
  intro trueEq
  apply (compatible.imp inner).mpr
  intro trueBody
  have same := EqualitySupport.read spec (compatible.pull keepAtoms) eqSmall trueEq
  obtain ⟨a',ga⟩ := Norm.total e a (num 0)
  obtain ⟨d',gd⟩ := Norm.total e d (num 0)
  have equal := Norm.coincide (RawTree.paired wf safe run) same ga gd
  rw [equal] at ga
  exact (aligned a d d' left right wf (RawTree.substWF wf run) ga gd).mp trueBody

theorem nonempty (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ r t, Stable.Live (names h) (chart selector) r t ∧ Includes p s r t ∧
      ∃ w, Compatible r t cut e w ∧ SelfExtension.Law cut w ∧ EqualityCompletion.Law cut w := by
  obtain ⟨negative,spec⟩ := EqualitySupport.existsSupport cut e
  have atoms : Stable.Live (names h) (chart selector) (num 0) negative :=
    EqualitySupport.live spec
  obtain ⟨a,b,merged,oldKeep,atomsKeep⟩ := old.merge atoms
  obtain ⟨r,t,live,extended,closed⟩ := Stable.selfSaturated merged admitted cut
  have keep : Includes p s r t :=
    ⟨fun c v hit => extended.1 c v (oldKeep.1 c v hit),
      fun c v hit => extended.2 c v (oldKeep.2 c v hit)⟩
  have keepAtoms : Includes (num 0) negative r t :=
    ⟨fun c v hit => extended.1 c v (atomsKeep.1 c v hit),
      fun c v hit => extended.2 c v (atomsKeep.2 c v hit)⟩
  obtain ⟨w,compatible,aligned,origins,plain⟩ := NormCanonical.nonempty live cut e
  exact ⟨r,t,live,keep,w,compatible,selfLaw compatible closed aligned origins plain,
    equalityLaw compatible aligned spec keepAtoms⟩

theorem table (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ w, Compatible p s cut e w ∧ SelfExtension.Law cut w ∧ EqualityCompletion.Law cut w := by
  obtain ⟨r,t,_,keep,w,compatible,self,equality⟩ := nonempty old admitted cut
  exact ⟨w,compatible.pull keep,self,equality⟩

theorem positiveWitness {c : M}
    (positive : Positive (names h) (chart selector) c e)
    (admitted : Assignment.Admissible (names h) e) (small : lt c cut) :
    ∃ r t, Stable.Live (names h) (chart selector) r t ∧
      (∀ w, Compatible r t cut e w → bit w c) ∧
      ∃ w, Compatible r t cut e w ∧ SelfExtension.Law cut w ∧ EqualityCompletion.Law cut w := by
  obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp positive
  obtain ⟨r,t,new,keep,w,compatible,self,equality⟩ := nonempty live admitted cut
  exact ⟨r,t,new,fun v hv => ((forced.mono keep) v (hv.atCode small)).mpr trivial,
    w,compatible,self,equality⟩

#print axioms selfLaw
#print axioms equalityLaw
#print axioms nonempty
#print axioms positiveWitness
end LTF.RULES.SelfEquality
