import LTF.H6.FiniteGraph
import LTF.H6.Scope
import LTF.H6.Separator
import LTF.H6.Chains

/-! Actual small names for bounded atomic diagrams. The certificate
collection is internal PA induction, so the bound and predicate
need not describe an externally finite set. -/
namespace LTF.RULES.RankTail.BoundedNames
open LTF.A.Model LTF.H6
open Names (domain mem ord)
open Tower (cap lim)
open FiniteGraph (FiniteName)
open Chains (NonOrd)
variable {M : Type} [Ops M] [IsPA M]
variable {h bound x y : M} {P : M → Prop}

/-- Every bounded definable family of admitted names has an actual
finite name below one cap, with exactly the prescribed members. -/
theorem finiteSet (predicate : Definable P)
    (small : ∀ w, P w → lt w bound)
    (typed : ∀ w, P w → domain w h) :
    ∃ name, domain name h ∧ FiniteName name ∧ lt name (cap bound) ∧
      ∀ w, mem w name ↔ P w := by
  obtain ⟨bits,spec,least⟩ := Names.code_of predicate bound small
  have size := Scope.leastBound predicate small spec least
  by_cases ordinal : ∃ i k, ∀ w, bit bits w ↔ Names.predOf w i k
  · obtain ⟨i,k,equal⟩ := ordinal
    obtain rfl := Names.bounded_pred (s := bound) (i := i) (k := k)
      (fun w member => small w ((spec w).mp ((equal w).mpr member)))
    have limit : le k bound := by
      apply le_of_not_lt
      intro above
      have member : Names.predOf (ord (num 0) bound) (num 0) k :=
        ⟨num 0,bound,rfl,.inr ⟨rfl,above⟩⟩
      exact lt_asymm
        (small _ ((spec _).mp ((equal _).mpr member)))
        (snd_lt_pair _ _)
    refine ⟨ord (num 0) k,Names.finite_dom k h,.inl ⟨k,rfl⟩,?_,
      fun w => Names.mem_ord.trans ((equal w).symm.trans (spec w))⟩
    rw [Names.numeral_label]
    exact pair_lt_pair (zero_lt_succ _)
      (lt_trans (lt_succ.mpr limit) (lt_succ_self _))
  · let R := fun i value : M => P i → value = i
    have relation : Definable₂ R := by
      unfold Definable₂ R
      exact dp_imp (app₁ predicate (dt_var 0))
        (dp_eq (dt_var 1) (dt_var 0))
    have total : ∀ i, lt i bound → ∃ value, domain value h ∧ R i value := by
      intro i _
      by_cases member : P i
      · exact ⟨i,typed i member,fun _ => rfl⟩
      · exact ⟨ord (num 0) (num 0),Names.finite_dom _ _,
          fun impossible => (member impossible).elim⟩
    obtain ⟨cert,closed,includes⟩ := FiniteGraph.collect h bound relation total
    have inside : ∀ w, bit bits w → bit cert w := by
      intro w seen
      have member := (spec w).mp seen
      obtain ⟨value,hit,same⟩ := includes w (small w member)
      exact (same member) ▸ hit
    refine ⟨Names.bag bits,Names.addBag closed ⟨ordinal,least⟩ inside,
      .inr ⟨bits,rfl⟩,?_,fun w => Names.mem_bag.trans (spec w)⟩
    apply pair_lt_pair
    · exact succ_lt_succ (mul_lt_mul_of_pos_left size zero_lt_two)
    · rw [numeral 0]
      exact succ_lt_succ (zero_lt_succ _)

/-- A finite replica of the old membership pattern below bound.
A fresh ordinal member and its deliberately missing predecessor
force the replica to be a nonordinal above every old small name. -/
theorem replica (typed : domain x (num 0)) :
    ∃ name, domain name (num 0) ∧ NonOrd name ∧
      lt bound name ∧ lt name (lim bound) ∧
      ∀ w, lt w bound → (mem w name ↔ mem w x) := by
  let dummy := ord (num 0 : M) (S bound)
  let hole := ord (num 0 : M) bound
  have dummyLarge : lt bound dummy :=
    lt_trans (lt_succ_self _) (snd_lt_pair _ _)
  have holeLarge : lt bound hole := snd_lt_pair _ _
  have dummySmall : lt dummy (cap bound) := by
    rw [show dummy = pair (num 0) (S bound) from Names.numeral_label _]
    exact pair_lt_pair (zero_lt_succ _) (lt_succ_self _)
  let Q := fun w : M => (lt w bound ∧ mem w x) ∨ w = dummy
  have predicate : Definable Q := by
    unfold Q
    have relation := FiniteGraph.memDef (M := M)
    definable
  have bounded : ∀ w, Q w → lt w (cap bound) := by
    rintro w (⟨small,_⟩ | rfl)
    · exact lt_trans small (Tower.lt_cap _)
    · exact dummySmall
  have admitted : ∀ w, Q w → domain w (num 0) := by
    rintro w (⟨_,member⟩ | rfl)
    · exact Names.initial typed member
    · exact Names.finite_dom _ _
  obtain ⟨name,domainName,finite,smallName,read⟩ :=
    finiteSet predicate bounded admitted
  have missing : ¬ Q hole := by
    rintro (⟨small,_⟩ | same)
    · exact lt_asymm holeLarge small
    · have impossible : bound = S bound := (Names.ord_inj same).2
      have strict := lt_succ_self bound
      rw [← impossible] at strict
      exact lt_irrefl bound strict
  have dummyMember : mem dummy name := (read dummy).mpr (.inr rfl)
  have nonordinal : NonOrd name := by
    intro i k same
    have order := Names.comparable.mp (same ▸ dummyMember)
    have before : Names.before (num 0) bound i k := by
      rcases order with first | ⟨equal,last⟩
      · exact .inl first
      · exact .inr ⟨equal,lt_trans (lt_succ_self bound) last⟩
    have member : mem hole (ord i k) := Names.comparable.mpr before
    exact missing ((read hole).mp (same.symm ▸ member))
  refine ⟨name,domainName,nonordinal,
    lt_trans dummyLarge (Separator.member_lt domainName finite dummyMember),
    smallName,?_⟩
  intro w small
  constructor
  · intro member
    rcases (read w).mp member with ⟨_,old⟩ | same
    · exact old
    · have clash : lt dummy bound := same ▸ small
      exact (lt_asymm dummyLarge clash).elim
  · exact fun member => (read w).mpr (.inl ⟨small,member⟩)

/-- For a large nonordinal, the replica preserves both membership
directions against every old small admitted name. The original and
new names also have no self-membership. -/
theorem nonordinalDiagram (typed : domain x (num 0))
    (nonordinal : NonOrd x) (large : lt bound x) :
    ∃ name, domain name (num 0) ∧ NonOrd name ∧
      lt bound name ∧ lt name (lim bound) ∧
      ¬ mem x x ∧ ¬ mem name name ∧
      ∀ old, lt old bound → domain old (num 0) →
        (mem old name ↔ mem old x) ∧
        (mem name old ↔ mem x old) ∧
        name ≠ old ∧ x ≠ old := by
  obtain ⟨name,admitted,newKind,newLarge,small,read⟩ := replica (bound := bound) typed
  refine ⟨name,admitted,newKind,newLarge,small,
    (fun member => lt_irrefl x (Chains.climb nonordinal typed member)),
    (fun member => lt_irrefl name (Chains.climb newKind admitted member)),?_⟩
  intro old oldSmall oldTyped
  have first : ¬ mem name old := fun member =>
    lt_asymm (lt_trans oldSmall newLarge) (Chains.climb newKind oldTyped member)
  have second : ¬ mem x old := fun member =>
    lt_asymm (lt_trans oldSmall large) (Chains.climb nonordinal oldTyped member)
  refine ⟨read old oldSmall,iff_of_false first second,?_,?_⟩
  · intro equal
    have strict := lt_trans oldSmall newLarge
    rw [equal] at strict
    exact lt_irrefl old strict
  · intro equal
    have strict := lt_trans oldSmall large
    rw [equal] at strict
    exact lt_irrefl old strict

#print axioms finiteSet
#print axioms replica
#print axioms nonordinalDiagram
end LTF.RULES.RankTail.BoundedNames
