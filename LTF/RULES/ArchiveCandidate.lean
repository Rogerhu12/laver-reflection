import LTF.RULES.ArchiveForwardRaw

/-! A candidate is one actual internally finite archive. Its reading
uses that same archive at every assignment. Only root universal codes
below the fixed cutoff are recorded. Trimming above a new head's degree
preserves every retained head's strictly lower-degree body. -/
namespace LTF.RULES.ArchiveCandidate
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h e cut archive out j a b c f g key r z : M}

/-- The excluded binder is the cutoff itself. Every universal code
below the cutoff has a strictly smaller binder, so this records all
well-formed universal heads in the root prefix. -/
def Candidate (h e cut archive : M) :=
  KeyArchive.OtherHeads cut cut archive ∧
  KeyArchive.NoNegative h e archive ∧
  KeyArchive.Forward h e archive

theorem defined (h e cut : M) : Definable (Candidate h e cut) := by
  unfold Definable Candidate
  exact dp_and (app₁ (KeyArchive.otherHeadsDefined cut cut) (dt_var 0))
    (dp_and (app₁ (KeyArchive.noNegativeDefined h e) (dt_var 0))
      (app₁ (KeyArchive.forwardDefined h e) (dt_var 0)))

theorem empty (h e cut : M) : Candidate h e cut (num 0 : M) := by
  refine ⟨KeyArchive.emptyOtherHeads cut cut,KeyArchive.emptySafe h e,?_⟩
  intro j a hit
  exact (not_lt_zero _ (Names.bit_lt hit)).elim

theorem archived (candidate : Candidate h e cut archive) (hit : bit archive c) :
    KeyArchive.Read h e archive c e := by
  obtain ⟨_,j,a,_,wf,rfl⟩ := candidate.1 c hit
  obtain ⟨key,graph⟩ := Key.total e (atom 4 j a) (num 0)
  have leaf : Free.Leaf (atom 4 j a) := ⟨j,a,.inr (.inr rfl)⟩
  exact ⟨key,graph,(KeyArchive.truthLeaf (Key.leaf graph leaf)).mpr
    (.inr ⟨atom 4 j a,hit,RawTree.wfAllIntro j wf,graph⟩)⟩

theorem noNegativeHead (candidate : Candidate h e cut archive)
    (formed : WF b) (origin : Key.Graph (num 0) e (atom 4 j b) key)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      KeyArchive.Read h e archive b f) :
    ∀ c g, WF c → Assignment.Admissible (names h) g →
      Key.Graph (num 0) g c key → ¬ Free.Negative (names h) (chart selector) c g := by
  intro c g wf admitted graph
  exact KeyArchive.excludeUniversal
    (fun d f key wf valid graph no =>
      (KeyArchive.signs candidate.2.1 wf valid graph).2 no)
    formed origin body wf admitted graph

/-- The repair stays inside exactly the same definable candidate
family. Its premise is actual truth of every domain update of the body;
no completion bit is converted to an old positive or negative sign. -/
theorem insert (candidate : Candidate h e cut archive)
    (formed : WF b) (small : lt (atom 4 j b) cut)
    (degree : Degree (atom 4 j b) r)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      KeyArchive.Read h e archive b f) :
    ∃ out, KeyArchive.Update archive r (atom 4 j b) out ∧
      Candidate h e cut out := by
  obtain ⟨chosen,origin⟩ := Key.total e (atom 4 j b) (num 0)
  obtain ⟨out,update⟩ := KeyArchive.trimAdd archive r (atom 4 j b)
  have fullWF := RawTree.wfAllIntro j formed
  have excluded := noNegativeHead candidate formed origin body
  have safe := update.safe origin candidate.2.1 excluded
  have different : j ≠ cut := by
    intro equal
    have below := lt_trans (Choice.leftSmall 4 j b) small
    exact lt_irrefl cut (equal ▸ below)
  have heads := update.otherHeads candidate.1 small ⟨j,b,different,formed,rfl⟩
  refine ⟨out,update,heads,safe,?_⟩
  intro x a hit wf z domain f step
  rcases (update (atom 4 x a)).mp hit with ⟨old,s,rank,bound⟩ | equal
  · obtain ⟨q,child⟩ := KeyDegree.total a
    have lower := lt_of_lt_of_le (KeyDegree.forallBody wf rank child) bound
    have family : RankSlice.Family r a := ⟨wf,q,child,lower⟩
    exact (update.lowerRead fullWF degree origin (RankBoolean.base family)).mpr
      (candidate.2.2 x a old wf z domain f step)
  · have sameBinder : x = j := (pair_inj (pair_inj equal).2).1
    have sameBody : a = b := (pair_inj (pair_inj (pair_inj equal).2).2).1
    subst x a
    obtain ⟨q,child⟩ := KeyDegree.total b
    have family : RankSlice.Family r b :=
      ⟨formed,q,child,KeyDegree.forallBody formed degree child⟩
    exact (update.lowerRead fullWF degree origin (RankBoolean.base family)).mpr
      (body z domain f step)

/-- The chosen head is genuinely included after the repair. -/
theorem insertTrue (candidate : Candidate h e cut archive)
    (formed : WF b) (small : lt (atom 4 j b) cut)
    (degree : Degree (atom 4 j b) r)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      KeyArchive.Read h e archive b f) :
    ∃ out, KeyArchive.Update archive r (atom 4 j b) out ∧
      Candidate h e cut out ∧ KeyArchive.Read h e out (atom 4 j b) e := by
  obtain ⟨out,update,newCandidate⟩ := insert candidate formed small degree body
  exact ⟨out,update,newCandidate,archived newCandidate
    ((update (atom 4 j b)).mpr (.inr rfl))⟩

#print axioms defined
#print axioms empty
#print axioms archived
#print axioms noNegativeHead
#print axioms insert
#print axioms insertTrue
end LTF.RULES.ArchiveCandidate
