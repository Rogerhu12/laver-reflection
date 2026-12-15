import LTF.RULES.MultiArchiveForward

/-! Repairs remain in the same definable family of finite source-pair
archives. Every retained body has strictly lower source degree, even
when its recorded assignment differs from the newly inserted source. -/
namespace LTF.RULES.MultiArchive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h e cut archive out j a b c f g key r z : M}

def Candidate (h cut archive : M) :=
  Heads cut archive ∧ NoNegative h archive ∧ Forward h archive

theorem candidateDefined (h cut : M) : Definable (Candidate h cut) := by
  unfold Definable Candidate
  exact dp_and (app₁ (headsDefined cut) (dt_var 0))
    (dp_and (app₁ (noNegativeDefined h) (dt_var 0))
      (app₁ (forwardDefined h) (dt_var 0)))

theorem empty (h cut : M) : Candidate h cut (num 0 : M) :=
  ⟨emptyHeads cut,emptySafe h,emptyForward h⟩

theorem archived (candidate : Candidate h cut archive) (hit : mark archive c e) :
    Read h archive c e := by
  obtain ⟨_,j,a,wf,rfl⟩ := candidate.1 c e hit
  obtain ⟨key,graph⟩ := Key.total e (atom 4 j a) (num 0)
  have leaf : Free.Leaf (atom 4 j a) := ⟨j,a,.inr (.inr rfl)⟩
  exact ⟨key,graph,(truthLeaf (Key.leaf graph leaf)).mpr
    (.inr ⟨atom 4 j a,e,hit,RawTree.wfAllIntro j wf,graph⟩)⟩

theorem noNegativeHead (candidate : Candidate h cut archive)
    (formed : WF b) (origin : Key.Graph (num 0) e (atom 4 j b) key)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      Read h archive b f) :
    ∀ c g, WF c → Assignment.Admissible (names h) g →
      Key.Graph (num 0) g c key → ¬ Free.Negative (names h) (chart selector) c g := by
  intro c g wf admitted graph
  exact KeyArchive.excludeUniversal
    (fun d f key wf valid graph no => (signs candidate.2.1 wf valid graph).2 no)
    formed origin body wf admitted graph

theorem insert (candidate : Candidate h cut archive)
    (formed : WF b) (small : lt (pair (atom 4 j b) e) cut)
    (degree : Degree (atom 4 j b) r)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      Read h archive b f) :
    ∃ out, Update archive r (atom 4 j b) e out ∧ Candidate h cut out := by
  obtain ⟨chosen,origin⟩ := Key.total e (atom 4 j b) (num 0)
  obtain ⟨out,update⟩ := trimAdd archive r (atom 4 j b) e
  have fullWF := RawTree.wfAllIntro j formed
  have safe := update.safe origin candidate.2.1
    (noNegativeHead candidate formed origin body)
  have heads := update.heads candidate.1 small ⟨j,b,formed,rfl⟩
  refine ⟨out,update,heads,safe,?_⟩
  intro x a v hit wf z domain f step
  rcases (update (atom 4 x a) v).mp hit with ⟨old,s,rank,bound⟩ | ⟨equal,sameEnv⟩
  · obtain ⟨q,child⟩ := KeyDegree.total a
    have lower := lt_of_lt_of_le (KeyDegree.forallBody wf rank child) bound
    have family : RankSlice.Family r a := ⟨wf,q,child,lower⟩
    exact (update.lowerRead fullWF degree origin (RankBoolean.base family)).mpr
      (candidate.2.2 x a v old wf z domain f step)
  · have sameBinder : x = j := (pair_inj (pair_inj equal).2).1
    have sameBody : a = b := (pair_inj (pair_inj (pair_inj equal).2).2).1
    subst x a v
    obtain ⟨q,child⟩ := KeyDegree.total b
    have family : RankSlice.Family r b :=
      ⟨formed,q,child,KeyDegree.forallBody formed degree child⟩
    exact (update.lowerRead fullWF degree origin (RankBoolean.base family)).mpr
      (body z domain f step)

theorem insertTrue (candidate : Candidate h cut archive)
    (formed : WF b) (small : lt (pair (atom 4 j b) e) cut)
    (degree : Degree (atom 4 j b) r)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      Read h archive b f) :
    ∃ out, Update archive r (atom 4 j b) e out ∧
      Candidate h cut out ∧ Read h out (atom 4 j b) e := by
  obtain ⟨out,update,newCandidate⟩ := insert candidate formed small degree body
  exact ⟨out,update,newCandidate,archived newCandidate
    ((update (atom 4 j b) e).mpr (.inr ⟨rfl,rfl⟩))⟩

#print axioms candidateDefined
#print axioms archived
#print axioms noNegativeHead
#print axioms insert
#print axioms insertTrue
end LTF.RULES.MultiArchive
