import LTF.TOP2.LanguageCompare
import LTF.TOP2.TableShift
import LTF.TOP3.Reading

/-!
# One PA choice of the language and the two satisfaction sets

The width is an object named by the newest slot of the fifteen-variable
context. The three witnesses are bound together after this slot. Their
cut has all four T14–T17 tests on the actual names, leaving exactly the
agreement test for the transfer argument.
-/
namespace LTF.TOP2.Interface
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env atUn pop)
open LTF.D.Internal.Supply (hide)
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.B.EmbeddingFormula (language tarski limit rankStage mapsTo)
open LTF.H6.Rank (Stage SubsetOf)
open LTF.H6.FiniteGraph (Maps)
open LTF.TOP3 (Reading)
open LTF.TOP3.Reading (index snoc)

variable {α : Type} {r : α → α → Prop} {a : I.Levels} {Δ : Context 14}

/-- In the final environment slots 2, 1 and 0 hold F, S and T.
The width remains in slot 3. -/
def cut (a : I.Levels) : Form 18 :=
  .and (Top.typedTables a) (.and (Top.syntaxSet a)
    (.and (Top.sourceTable a) (Top.targetTable a)))

def widths (a : I.Levels) (Δ : Context 14) : Context 15 :=
  Top.width a :: raiseCtx Δ

def selected (a : I.Levels) (Δ : Context 14) : Context 18 :=
  cut a :: Top.raised (widths a Δ) 3

/-- The common first twelve fields supply these particular derivations. -/
structure Premises (a : I.Levels) (Δ : Context 14) : Prop where
  labels : Proof Δ (Top.domain a)
  left : Proof Δ (Top.leftLimit a)
  right : Proof Δ (Top.rightLimit a)
  order : Proof Δ (Top.ordered a)
  source : Proof Δ (Top.sourceRank a)
  target : Proof Δ (Top.targetRank a)
  maps : Proof Δ (Top.functionGraph a)

/-- Ambient powers suffice on their own. With regularity, comparison
of the two histories allows a single power of W or the fixed tests
of an action on W. -/
structure Support (r : α → α → Prop) (V W e : α) : Prop where
  extensional : Update.SetExt r
  separation : ∀ p, B.Valid r (B.ZAx.sep p).form
  construction :
    (G.Rows r ∧ ∀ B, G.Row r (fun s => SubsetOf r s B)) ∨
    ((∀ D, (∃ i, r i D) → ∃ i, r i D ∧ ∀ j, r j i → ¬ r j D) ∧
      ((G.Rows r ∧ ∃ P, Assignments.Power r W P) ∨
        ((∀ x y, ∃ w, Pair r w x y) ∧
          ∃ h : α → α, TableShift.Tests r W h ∧
            (∀ x, r x V → Entry r e x (h x)) ∧ h V = W)))

/-- All representation inputs are supplied at the original six names,
before the width binder. None is a language or table existence assertion. -/
def Input (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (α : Type) (r : α → α → Prop) (R : Reading a (env 6 σ) r),
      ∀ θ : Nat → α, (∀ i, R.link (σ (index 6 i)) (θ i)) →
        Support r (θ 3) (θ 4) (θ 5)

structure Histories (r : α → α → Prop) (θ : Nat → α) : Prop where
  left : G.Limit r (θ 1)
  right : G.Limit r (θ 2)
  order : r (θ 1) (θ 2)
  source : Stage r (θ 1) (θ 3)
  target : Stage r (θ 2) (θ 4)
  maps : Maps r (θ 5) (θ 3) (θ 4)

/-- One simultaneous triple for the actual source and target. -/
def Triple (r : α → α → Prop) (n V W F S T : α) :=
  Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T

theorem construct {θ : Nat → α} (H : Histories r θ)
    (C : Support r (θ 3) (θ 4) (θ 5)) {n : α} (hn : InOmega r n) :
    ∃ F S T, Triple r n (θ 3) (θ 4) F S T := by
  rcases C.construction with ⟨rows,powers⟩ | ⟨reg,bound⟩
  · obtain ⟨F,lang⟩ := languageOfSeparation H.left H.source hn (C.separation _)
    have table (V : α) : ∃ S, FullTable r n V F S := by
      have tuples := Assignments.ofRows C.extensional rows powers
        (mapsSliceOfSeparation (C.separation _) n V)
      exact fullTableOfRows lang rows tuples (tableCutsOfSeparation C.separation n V F)
    obtain ⟨S,src⟩ := table (θ 3)
    obtain ⟨T,dst⟩ := table (θ 4)
    exact ⟨F,S,T,lang,src,dst⟩
  · have inside := rankMember H.right.1.1 H.order H.source H.target (C.separation _) reg
    rcases bound with ⟨rows,P,power⟩ | ⟨pairs,h,tests,act,image⟩
    · have sub := (rankBound H.right H.target).closed (θ 3) inside
      exact tablesOfTargetPower H.right H.target sub hn rows power C.separation
    · obtain ⟨_,_,F,S,_,_,_,_,_,lang,src,dst,_⟩ :=
        TableShift.tables H.left H.source H.right H.target inside hn pairs
          C.separation C.extensional tests H.maps act image
      exact ⟨F,S,h S,lang,src,dst⟩

section Models
variable {M : Type} [Ops M] {ρ : Fin 8 → M}

/-- Decode every one of the six given labels. The saturation of index
above the last position is the same one used by Top.part. -/
theorem labels (σ : Fin 14 → M) (R : Reading a (env 6 σ) r)
    (d : sat σ (Top.domain a)) :
    ∃ θ : Nat → α, ∀ i, R.link (σ (index 6 i)) (θ i) := by
  simp only [Top.domain,sat_and,atUn 6] at d
  have typed (i : Fin 14) (hi : i.val < 6) : sat (ext (σ i) (env 6 σ)) a.upper := by
    obtain ⟨j,_⟩ := i
    change j < 6 at hi
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact d.2.2.2.2.2
    · exact d.2.2.2.2.1
    · exact d.2.2.2.1
    · exact d.2.2.1
    · exact d.2.1
    · exact d.1
  have name (i : Nat) : ∃ x, R.link (σ (index 6 i)) x :=
    (R.typed _).mp (typed (index 6 i) (by change 6-1-i < 6; omega))
  exact ⟨fun i => Classical.choose (name i),fun i => Classical.choose_spec (name i)⟩

/-- The six original fields are read in exactly the context in which
they were proved. No assignment extension changes their values. -/
theorem histories [IsPA M] (P : Premises a Δ) (σ : Fin 14 → M) (ctx : SatCtx σ Δ)
    (R : Reading a (env 6 σ) r) (θ : Nat → α)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i)) : Histories r θ := by
  have read (p : B.ArithGraph.Scoped 6) :
      sat σ (Top.part a 6 p) ↔ B.Fm.Holds r θ p.body :=
    R.part p σ θ rfl names
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (holds_limit (r := r) (θ := θ) (m := 6) 1).mp ((read (limit 1)).mp (soundCtx P.left σ ctx))
  · exact (holds_limit (r := r) (θ := θ) (m := 6) 2).mp ((read (limit 2)).mp (soundCtx P.right σ ctx))
  · exact (R.member (j := 6) σ 4 3 rfl (names 1) (names 2)).mp (soundCtx P.order σ ctx)
  · exact (H6.Rank.stageAt ..).mp ((read (rankStage 1 3)).mp (soundCtx P.source σ ctx))
  · exact (H6.Rank.stageAt ..).mp ((read (rankStage 2 4)).mp (soundCtx P.target σ ctx))
  · exact (H6.FiniteGraph.holds_maps ..).mp ((read (mapsTo 5 3 4)).mp (soundCtx P.maps σ ctx))

/-- Introduce F then S then T. The three typing tests and all three
set-language formulas below use this one extension of the assignment. -/
theorem put (R : Reading a ρ r) (σ : Fin 15 → M) (θ : Nat → α)
    (base : env 7 σ = ρ) (names : ∀ i, R.link (σ (index 7 i)) (θ i))
    {F S T : α} (tr : Triple r (θ 6) (θ 3) (θ 4) F S T) :
    sat σ (hide 15 3 (cut a)) := by
  obtain ⟨f,hf⟩ := R.onto F
  obtain ⟨s,hs⟩ := R.onto S
  obtain ⟨t,ht⟩ := R.onto T
  let τ := ext t (ext s (ext f σ))
  let η := snoc 9 (snoc 8 (snoc 7 θ F) S) T
  have links : ∀ i, R.link (τ (index 10 i)) (η i) :=
    R.extend (R.extend (R.extend names hf) hs) ht
  have old : env 10 τ = ρ := base
  have read (p : B.ArithGraph.Scoped 10) :
      sat τ (Top.part a 10 p) ↔ B.Fm.Holds r η p.body :=
    R.part p τ η old links
  simp only [hide,sat_ex]
  refine ⟨f,s,t,?_⟩
  change sat τ (cut a)
  simp only [cut,sat_and]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Top.typedTables,sat_and,atUn 10,old]
    exact ⟨(R.typed f).mpr ⟨F,hf⟩,(R.typed s).mpr ⟨S,hs⟩,(R.typed t).mpr ⟨T,ht⟩⟩
  · apply (read (language 6 7)).mpr
    apply (holds_language ..).mpr
    exact tr.1
  · apply (read (tarski 6 3 7 8)).mpr
    apply (holds_tarski ..).mpr
    exact tr.2.1
  · apply (read (tarski 6 4 7 9)).mpr
    apply (holds_tarski ..).mpr
    exact tr.2.2

theorem atWidth (R : Reading a ρ r) (σ : Fin 14 → M) (θ : Nat → α)
    (base : env 6 σ = ρ) (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (H : Histories r θ) (C : Support r (θ 3) (θ 4) (θ 5))
    (d : M) (width : sat (ext d σ) (Top.width a)) :
    sat (ext d σ) (hide 15 3 (cut a)) := by
  rw [Top.width,sat_and] at width
  have typed := width.1
  rw [atUn 7,pop 6,base] at typed
  obtain ⟨n,hn⟩ := (R.typed d).mp typed
  have more := R.extend names hn
  let σ' := ext d σ
  let θ' := snoc 6 θ n
  have test := (R.part (B.ArithGraph.natural 6 (m := 7)) σ' θ' base more).mp width.2
  have nat : InOmega r n := (B.ArithGraph.holds_natural ..).mp test
  obtain ⟨F,S,T,tr⟩ := construct H C nat
  exact put R σ' θ' base more (F := F) (S := S) (T := T) tr

/-- Read the same three selected objects back for T18, keeping the
transported assignment quantifier outside the formula quantifier. -/
theorem readCut (R : Reading a ρ r) (σ : Fin 18 → M) (θ : Nat → α)
    (base : env 10 σ = ρ) (names : ∀ i, R.link (σ (index 10 i)) (θ i))
    (test : sat σ (cut a)) :
    Triple r (θ 6) (θ 3) (θ 4) (θ 7) (θ 8) (θ 9) := by
  have read (p : B.ArithGraph.Scoped 10) :
      sat σ (Top.part a 10 p) ↔ B.Fm.Holds r θ p.body :=
    R.part p σ θ base names
  simp only [cut,sat_and] at test
  exact ⟨(holds_language ..).mp ((read (language 6 7)).mp test.2.1),
    (holds_tarski ..).mp ((read (tarski 6 3 7 8)).mp test.2.2.1),
    (holds_tarski ..).mp ((read (tarski 6 4 7 9)).mp test.2.2.2)⟩

end Models

theorem hidden (input : Input a Δ) (P : Premises a Δ) :
    Proof (widths a Δ) (hide 15 3 (cut a)) := by
  apply I.consequence
  intro M _ _ τ ctx
  let σ : Fin 14 → M := fun i => τ i.succ
  have e : τ = ext (τ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have rest : SatCtx τ (raiseCtx Δ) := fun _ h => ctx _ (.tail _ h)
  rw [e] at rest
  have prior := (raise_iff _).mp rest
  obtain ⟨A,r,R,supply⟩ := input M σ prior
  obtain ⟨θ,names⟩ := labels σ R (soundCtx P.labels σ prior)
  have H := histories P σ prior R θ names
  have w : sat τ (Top.width a) := ctx _ (.head _)
  rw [e] at w ⊢
  exact atWidth R σ θ rfl names H (supply θ names) (τ 0) w

structure Components (a : I.Levels) (Δ : Context 14) : Prop where
  choose : Proof (widths a Δ) (hide 15 3 (cut a))
  typed : Proof (selected a Δ) (Top.typedTables a)
  syntaxSet : Proof (selected a Δ) (Top.syntaxSet a)
  source : Proof (selected a Δ) (Top.sourceTable a)
  target : Proof (selected a Δ) (Top.targetTable a)

theorem components (input : Input a Δ) (P : Premises a Δ) : Components a Δ := by
  have h : Proof (selected a Δ) (cut a) := .here _ _
  unfold cut at h
  exact ⟨hidden input P,h.fst,h.snd.fst,h.snd.snd.fst,h.snd.snd.snd⟩

/-- The agreement argument uses the same cut as the five preceding
proofs. It cannot substitute another language or another pair of tables. -/
theorem tableProof (h : Components a Δ) (agree : Proof (selected a Δ) (Top.agrees a)) :
    Top.TableProof a Δ :=
  ⟨cut a,h.choose,h.typed,h.syntaxSet,h.source,h.target,agree⟩

#print axioms construct
#print axioms hidden
#print axioms components
#print axioms tableProof
end LTF.TOP2.Interface
