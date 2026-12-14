import LTF.TOP2.TableLow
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
open LTF.B.ArithGraph (Pair InOmega)
open LTF.B.EmbeddingFormula (language tarski limit rankStage)
open LTF.H6.Rank (Stage)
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
  source : Proof Δ (Top.sourceRank a)
  target : Proof Δ (Top.targetRank a)

/-- The full support used by the shared transfer and critical-sequence
consumers. Table construction projects just its seven separation tests. -/
structure Support (r : α → α → Prop) : Prop where
  pairs : ∀ x y, ∃ w, Pair r w x y
  separation : ∀ p, B.Valid r (B.ZAx.sep p).form

/-- All representation inputs are supplied at the original six names,
before the width binder. No language, table, or power row is requested. -/
def Input (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (α : Type) (r : α → α → Prop), Nonempty (Reading a (env 6 σ) r) ∧ Support r

/-- The table construction only requires this smaller input. No global
ordered-pair operation or extra raw representation hypothesis is used. -/
def InputOfTests (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (α : Type) (r : α → α → Prop), Nonempty (Reading a (env 6 σ) r) ∧ TableSeparation r

theorem Support.tests (h : Support r) : TableSeparation r :=
  TableSeparation.ofAll h.separation

theorem Input.ofAll (h : Input a Δ) : InputOfTests a Δ := by
  intro M _ _ σ ctx
  obtain ⟨A,r,read,full⟩ := h M σ ctx
  exact ⟨A,r,read,full.tests⟩

structure Histories (r : α → α → Prop) (θ : Nat → α) : Prop where
  left : G.Limit r (θ 1)
  right : G.Limit r (θ 2)
  source : Stage r (θ 1) (θ 3)
  target : Stage r (θ 2) (θ 4)

/-- One simultaneous triple for the actual source and target. -/
def Triple (r : α → α → Prop) (n V W F S T : α) :=
  Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T

theorem constructOfTests {θ : Nat → α} (H : Histories r θ)
    (C : TableSeparation r) {n : α} (hn : InOmega r n) :
    ∃ F S T, Triple r n (θ 3) (θ 4) F S T :=
  tablesOfTests H.left H.source H.right H.target hn C

theorem construct {θ : Nat → α} (H : Histories r θ)
    (C : Support r) {n : α} (hn : InOmega r n) :
    ∃ F S T, Triple r n (θ 3) (θ 4) F S T :=
  constructOfTests H C.tests hn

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

/-- The original rank fields are read in exactly the context in which
they were proved. No assignment extension changes their values. -/
theorem histories [IsPA M] (P : Premises a Δ) (σ : Fin 14 → M) (ctx : SatCtx σ Δ)
    (R : Reading a (env 6 σ) r) (θ : Nat → α)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i)) : Histories r θ := by
  have read (p : B.ArithGraph.Scoped 6) :
      sat σ (Top.part a 6 p) ↔ B.Fm.Holds r θ p.body :=
    R.part p σ θ rfl names
  refine ⟨?_,?_,?_,?_⟩
  · exact (holds_limit (r := r) (θ := θ) (m := 6) 1).mp ((read (limit 1)).mp (soundCtx P.left σ ctx))
  · exact (holds_limit (r := r) (θ := θ) (m := 6) 2).mp ((read (limit 2)).mp (soundCtx P.right σ ctx))
  · exact (H6.Rank.stageAt ..).mp ((read (rankStage 1 3)).mp (soundCtx P.source σ ctx))
  · exact (H6.Rank.stageAt ..).mp ((read (rankStage 2 4)).mp (soundCtx P.target σ ctx))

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

/-- The width is read before the one simultaneous choice of F, S and T.
The supplied construction applies at every internal natural. -/
theorem atWidthFrom (R : Reading a ρ r) (σ : Fin 14 → M) (θ : Nat → α)
    (base : env 6 σ = ρ) (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (build : ∀ n, InOmega r n → ∃ F S T, Triple r n (θ 3) (θ 4) F S T)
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
  obtain ⟨F,S,T,tr⟩ := build n nat
  exact put R σ' θ' base more (F := F) (S := S) (T := T) tr

theorem atWidthOfTests (R : Reading a ρ r) (σ : Fin 14 → M) (θ : Nat → α)
    (base : env 6 σ = ρ) (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (H : Histories r θ) (C : TableSeparation r)
    (d : M) (width : sat (ext d σ) (Top.width a)) :
    sat (ext d σ) (hide 15 3 (cut a)) :=
  atWidthFrom R σ θ base names (fun _ hn => constructOfTests H C hn) d width

theorem atWidth (R : Reading a ρ r) (σ : Fin 14 → M) (θ : Nat → α)
    (base : env 6 σ = ρ) (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (H : Histories r θ) (C : Support r)
    (d : M) (width : sat (ext d σ) (Top.width a)) :
    sat (ext d σ) (hide 15 3 (cut a)) := by
  exact atWidthOfTests R σ θ base names H C.tests d width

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

/-- Assemble a proved set-theoretic construction with its own input
condition. The reading and the rank histories are fixed before the
width is decoded. -/
theorem hiddenUsing {C : (A : Type) → (A → A → Prop) → Prop}
    (build : ∀ (A : Type) (r : A → A → Prop) (θ : Nat → A),
      Histories r θ → C A r → ∀ n, InOmega r n →
        ∃ F S T, Triple r n (θ 3) (θ 4) F S T)
    (input : ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
      ∃ (A : Type) (r : A → A → Prop), Nonempty (Reading a (env 6 σ) r) ∧ C A r)
    (P : Premises a Δ) :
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
  obtain ⟨A,r,⟨R⟩,supply⟩ := input M σ prior
  obtain ⟨θ,names⟩ := labels σ R (soundCtx P.labels σ prior)
  have H := histories P σ prior R θ names
  have w : sat τ (Top.width a) := ctx _ (.head _)
  rw [e] at w ⊢
  exact atWidthFrom R σ θ rfl names (build A r θ H supply) (τ 0) w

theorem hiddenOfTests (input : InputOfTests a Δ) (P : Premises a Δ) :
    Proof (widths a Δ) (hide 15 3 (cut a)) :=
  hiddenUsing (C := fun _ r => TableSeparation r)
    (fun _ _ _ h c _ hn => constructOfTests h c hn) input P

theorem hidden (input : Input a Δ) (P : Premises a Δ) :
    Proof (widths a Δ) (hide 15 3 (cut a)) :=
  hiddenOfTests (Input.ofAll input) P

structure Components (a : I.Levels) (Δ : Context 14) : Prop where
  choose : Proof (widths a Δ) (hide 15 3 (cut a))
  typed : Proof (selected a Δ) (Top.typedTables a)
  syntaxSet : Proof (selected a Δ) (Top.syntaxSet a)
  source : Proof (selected a Δ) (Top.sourceTable a)
  target : Proof (selected a Δ) (Top.targetTable a)

theorem componentsFromChoice (choice : Proof (widths a Δ) (hide 15 3 (cut a))) :
    Components a Δ := by
  have h : Proof (selected a Δ) (cut a) := .here _ _
  unfold cut at h
  exact ⟨choice,h.fst,h.snd.fst,h.snd.snd.fst,h.snd.snd.snd⟩

theorem componentsOfTests (input : InputOfTests a Δ) (P : Premises a Δ) : Components a Δ :=
  componentsFromChoice (hiddenOfTests input P)

theorem components (input : Input a Δ) (P : Premises a Δ) : Components a Δ :=
  componentsOfTests (Input.ofAll input) P

/-- The agreement argument uses the same cut as the five preceding
proofs. It cannot substitute another language or another pair of tables. -/
theorem tableProof (h : Components a Δ) (agree : Proof (selected a Δ) (Top.agrees a)) :
    Top.TableProof a Δ :=
  ⟨cut a,h.choose,h.typed,h.syntaxSet,h.source,h.target,agree⟩

#print axioms atWidthFrom
#print axioms hiddenUsing
#print axioms componentsFromChoice
#print axioms constructOfTests
#print axioms hiddenOfTests
#print axioms componentsOfTests
#print axioms construct
#print axioms hidden
#print axioms components
#print axioms tableProof
end LTF.TOP2.Interface
