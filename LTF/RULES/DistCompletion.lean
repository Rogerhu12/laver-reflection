import LTF.RULES.Undecided
import LTF.H6.FreeBoundary

/-!
# Original masks need more than extra logical completion constraints

At challenge zero one original mask can force a fresh distribution
axiom false.  The outer universal uses an existing assignment value,
so its witness is permitted by the actual selector.  A sufficiently
large internal variable index makes the least updated assignment large
enough to expose a genuine inner counterexample.

Thus merely restricting Compatible to completions that satisfy
distribution can leave an original legal Mask with no completion.
The construction says nothing about satisfiability of Pieces.ctx.
-/
namespace LTF.RULES.Paths
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart)
open Tower (names selector)
open Chains (Route)
variable {M : Type} [Ops M] [IsPA M] {e i x z : M}

/-- A missing membership route has a negative certificate.  Unlike the
positive direction, this does not require a selected existential witness. -/
theorem deny (n : Nat) (hx : Lookup e (num 0) x) (hz : Lookup e i z)
    (missing : ¬ Route n x z) :
    Free.Negative (names (num 0)) (chart selector) (KFailure.path n i) e := by
  induction n generalizing e i z with
  | zero => exact (Free.membership hx hz).2.mpr missing
  | succ n ih =>
    apply Free.Intro.deny
    apply Free.genAt
    intro u du v hv
    have different : i ≠ S i := by
      intro eq
      have low := lt_succ_self i
      rw [← eq] at low
      exact lt_irrefl _ low
    have old := hv.1.2 (num 0) (Ne.symm (succ_ne_zero i)) x hx
    have parent := hv.1.2 i different z hz
    by_cases edge : Names.mem u z
    · apply Free.Intro.right
      apply Free.Intro.negate
      exact ih old hv.1.1 (fun route => missing ⟨u,du,route,edge⟩)
    · apply Free.Intro.left
      exact (Free.membership hv.1.1 parent).2.mpr edge

#print axioms deny
end LTF.RULES.Paths

namespace LTF.RULES.DistCompletion
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart Next)
open Tower (names selector)
open Chains (NonOrd Route)

variable {M : Type} [Ops M] [IsPA M]
variable {h b i y e x : M}

/-- The fixed-bound collection only asks for the instances used by the
actual binder row.  It does not assume global validity of the body. -/
theorem collectNeeded (k : M)
    (good : ∀ x, (lt x b ∨ chart selector i y e x) → Names.domain x h →
      ∀ v, Next e i x v → Free.Positive (names h) (chart selector) y v) :
    Free.Batch selector h b i y e k := by
  apply induction_on k (Free.batchDef selector h b i y e)
  · exact ⟨num 0,num 0,Free.zeroMask _ _ _,fun z hz => (not_lt_zero z hz).elim⟩
  · intro z previous
    obtain ⟨p,s,mask,answers⟩ := previous
    by_cases needed : (lt z b ∨ chart selector i y e z) ∧ Names.domain z h
    · obtain ⟨v,hv⟩ := Choice.nextExists e i z
      obtain ⟨u,w,other,forced⟩ := good z needed.1 needed.2 v hv b
      obtain ⟨a,d,joined,left,right⟩ := Free.merge mask other
      refine ⟨a,d,joined,?_⟩
      intro j hj allowed dom
      rcases lt_succ.mp hj with low | eq
      · obtain ⟨v',hv',forced'⟩ := answers j low allowed dom
        exact ⟨v',hv',forced'.mono left⟩
      · subst j
        exact ⟨v,hv,forced.mono right⟩
    · refine ⟨p,s,mask,?_⟩
      intro j hj allowed dom
      rcases lt_succ.mp hj with low | eq
      · exact answers j low allowed dom
      · subst j
        exact (needed ⟨allowed,dom⟩).elim

/-- A single original positive binder row at one prescribed challenge. -/
theorem markAllAt
    (good : ∀ x, (lt x b ∨ chart selector i y e x) → Names.domain x h →
      ∀ v, Next e i x v → Free.Positive (names h) (chart selector) y v) :
    ∃ p s, Free.Mask (names h) (chart selector) b p s ∧ mark p (atom 4 i y) e := by
  let limit := Tower.lim (S (S (add e y)))
  obtain ⟨p,s,mask,answers⟩ := collectNeeded (add b limit) good
  have all : ∀ x, Free.Responses selector h b i y e p s x := by
    intro z allowed dom
    have low : lt z (add b limit) := allowed.elim
      (fun small => lt_of_lt_of_le small (le_add_right _ _))
      (fun chosen => lt_of_lt_of_le ((Tower.eligible i y e z).mp chosen).1
        (le_add_left _ _))
    exact answers z low allowed dom
  have safe : ¬ mark s (atom 4 i y) e := by
    intro no
    obtain ⟨z,dz,selected,v,hv,bad⟩ := ((mask _ _ (.inr no)).2.2 i y rfl).2 no
    obtain ⟨v',hv',yes⟩ := all z (.inr selected) dz
    obtain rfl := Choice.nextUnique hv hv'
    obtain ⟨t,compatible⟩ := Free.complete mask (S y) v
    exact (bad t compatible).mp ((yes t compatible).mpr trivial)
  have row : ∀ t, Free.Includes p s t s →
      Free.Row (names h) (chart selector) b t s (atom 4 i y) e := by
    intro t included
    apply Free.allRow
    · intro _ z allowed dom
      obtain ⟨v,hv,forced⟩ := all z allowed dom
      exact ⟨v,hv,forced.mono included⟩
    · exact fun no => (safe no).elim
  obtain ⟨t,newMask,hit⟩ := Free.appendPos mask row
  exact ⟨t,s,newMask,hit⟩

/-- At challenge zero every selected endpoint is too small to carry a
four-link route.  All the requested bodies therefore have certificates. -/
theorem denialAtZero (nonord : NonOrd x) (large : lt (KFailure.body 4) x) :
    ∃ p s, Free.Mask (names (num 0)) (chart selector) (num 0) p s ∧
      mark p (Paths.denial 4) (pair x (num 0)) := by
  apply markAllAt
  intro z allowed dz v hv
  have chosen : chart selector (num 1) (KFailure.body 4) (pair x (num 0)) z :=
    allowed.resolve_left (fun bad => not_lt_zero _ bad)
  have low := ((Tower.eligible (num 1) (KFailure.body 4) (pair x (num 0)) z).mp chosen).1
  have missing : ¬ Route 4 x z := fun route =>
    lt_asymm low (Chains.outgrows 2 (KFailure.body 4) nonord dz route large)
  have old := hv.1.2 (num 0) (Ne.symm B.HeadCheck.oneNe) x (Assignment.first x _)
  exact Free.Intro.negate (Paths.deny 4 old hv.1.1 missing)

/-- A nondefault value really occupies its indexed position. -/
theorem lookupIndex {u j z : M} (value : Lookup u j z) (different : z ≠ num 1) :
    lt j u := by
  have actual : Gets u j z := by
    apply Classical.byContradiction
    intro missing
    exact different (value missing).2
  obtain ⟨tail,_,drops⟩ := actual
  exact lt_of_lt_of_le (lt_add_of_pos_right j (pair_pos z tail)) (drops_budget drops)

/-- The witness for the outer binder is already in e.  Only the variable
index is large; the resulting assignment exposes the inner path witness. -/
theorem negativeDummy (dx : Names.domain x (num 0)) (nonord : NonOrd x) :
    ∃ j, j ≠ num 0 ∧
      Free.Negative (names (num 0)) (chart selector)
        (atom 4 j (Paths.denial 4)) (pair x (num 0)) := by
  obtain ⟨z,dz,route⟩ := Chains.witness 4 dx
  let j := S z
  let a : M := Paths.denial 4
  let e := pair x (num 0)
  have different : x ≠ num 1 := by
    have one : Names.ord (num 0 : M) (num 0) = num 1 := by
      rw [Names.ord,mul_zero,pair,pow_zero,one_mul,S,mul_zero,zero_add]
    exact fun eq => nonord _ _ (eq.trans one.symm)
  obtain ⟨u,hu⟩ := Choice.nextExists e j x
  have old := hu.1.2 (num 0) (Ne.symm (succ_ne_zero z)) x (Assignment.first x _)
  have low : lt z u := lt_trans (lt_succ_self z) (lookupIndex hu.1.1 different)
  have allowed : chart selector (num 1) (KFailure.body 4) u z := by
    apply (Tower.eligible _ _ _ _).mpr
    refine ⟨?_,fun k _ => Names.mono dz (zero_le k)⟩
    have grow : lt u (S (S (add u (KFailure.body 4)))) :=
      lt_of_le_of_lt (le_add_right _ _) (lt_trans (lt_succ_self _) (lt_succ_self _))
    exact lt_trans low (lt_trans grow (Tower.lt_lim _))
  obtain ⟨v,hv⟩ := Choice.nextExists u (num 1) z
  have root := hv.1.2 (num 0) (Ne.symm B.HeadCheck.oneNe) x old
  have path := Paths.supply 4 root hv.1.1 nonord dz route
  have no : Free.Negative (names (num 0)) (chart selector) a u :=
    Free.negativeAll dz allowed hv (Free.Intro.deny path)
  have outer := Tower.available j a e (num 0) x (Assignment.first x _)
  exact ⟨j,succ_ne_zero z,Free.negativeAll dx outer hu no⟩

def distribution (j a : M) :=
  atom 3 (atom 4 j (atom 3 a a)) (atom 3 a (atom 4 j a))

/-- A genuine original mask forces a logically valid fresh distribution
instance false.  This is one challenge, not a negative Valid assertion. -/
theorem conflict :
    ∃ j e p s : M, j ≠ num 0 ∧ Assignment.Admissible (names (num 0)) e ∧
      Free.Mask (names (num 0)) (chart selector) (num 0) p s ∧
      Free.Forces p s (distribution j (Paths.denial 4)) e False := by
  obtain ⟨x,dx,nonord,large⟩ := Chains.large (KFailure.body 4 : M)
  obtain ⟨j,jne,negative⟩ := negativeDummy dx nonord
  let e := pair x (num 0)
  let a : M := Paths.denial 4
  let b := atom 4 j a
  let left := atom 4 j (atom 3 a a)
  let right := atom 3 a b
  let out := atom 3 left right
  have env : Assignment.Admissible (names (num 0)) e := Paths.base dx
  obtain ⟨p,s,ma,ha⟩ := denialAtZero nonord large
  obtain ⟨u,v,mb,hb⟩ := negative (num 0)
  have hitB : mark v b e := Free.forceNeg mb ⟨j,a,.inr (.inr rfl)⟩ hb
  obtain ⟨p₀,s₀,m₀,fromA,fromB⟩ := Free.merge ma mb
  obtain ⟨p₁,s₁,m₁,identity⟩ := (Free.generalIdentity j a) e env (num 0)
  obtain ⟨p₂,s₂,m₂,fromPair,fromIdentity⟩ := Free.merge m₀ m₁
  refine ⟨j,e,p₂,s₂,jne,env,m₂,?_⟩
  change Free.Forces p₂ s₂ out e False
  intro t compatible
  have ll : lt left (S out) := lt_trans (Choice.leftSmall 3 left right) (lt_succ_self _)
  have lr : lt right (S out) := lt_trans (Choice.rightSmall 3 left right) (lt_succ_self _)
  have la : lt a (S out) := lt_trans (Choice.leftSmall 3 a b) lr
  have lb : lt b (S out) := lt_trans (Choice.rightSmall 3 a b) lr
  have yesA : bit t a :=
    (compatible.2 a la).1 (fromPair.1 a e (fromA.1 a e ha))
  have noB : ¬ bit t b :=
    (compatible.2 b lb).2 (fromPair.2 b e (fromB.2 b e hitB))
  have yesLeft : bit t left :=
    ((identity.mono fromIdentity) t (compatible.atCode ll)).mpr trivial
  apply iff_of_false
  · intro yes
    exact noB ((compatible.imp lr).mp
      ((compatible.imp (lt_succ_self out)).mp yes yesLeft) yesA)
  · exact id

/-- Adding a requirement that this distribution bit be true removes all
completions, although the original mask has an ordinary completion. -/
theorem noLogicalCompletion :
    ∃ j e p s : M, j ≠ num 0 ∧ Assignment.Admissible (names (num 0)) e ∧
      Free.Mask (names (num 0)) (chart selector) (num 0) p s ∧
      (∃ t, Free.Compatible p s (S (distribution j (Paths.denial 4))) e t) ∧
      ¬ ∃ t, Free.Compatible p s (S (distribution j (Paths.denial 4))) e t ∧
        bit t (distribution j (Paths.denial 4)) := by
  obtain ⟨j,e,p,s,jne,env,mask,forced⟩ := conflict (M := M)
  refine ⟨j,e,p,s,jne,env,mask,Free.complete mask _ _,?_⟩
  rintro ⟨t,compatible,yes⟩
  exact (forced t compatible).mp yes

#print axioms collectNeeded
#print axioms markAllAt
#print axioms denialAtZero
#print axioms lookupIndex
#print axioms negativeDummy
#print axioms conflict
#print axioms noLogicalCompletion
end LTF.RULES.DistCompletion
