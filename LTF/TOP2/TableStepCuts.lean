import LTF.TOP2.TableReliable
import LTF.TOP2.LanguageCuts

/-!
# The two fixed formulas for the ready domain and its table

In each formula slot zero is rebound by separation, and slots one,
two and three hold the width, the carrier and the language. Even
the existential clause tests expand to the five alternatives with
object quantifiers. No variable ranges over external syntax.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Entry u u₂ fresh)
open LTF.H6.FiniteGraph (Maps)
open Table (Clause)
variable {α : Type} {r : α → α → Prop} {m : Nat} {n V F B : α}

namespace StepCuts
open CutSyntax (partialTable overlap collected valid uses read each)

def existsClause
    {P : (A : Type) → (A → A → Prop) → (Fin m → A) → Clause A → Prop}
    (test : ∀ {j : Nat} (ρ : Fin m → Fin j) (c : Clause (Fin j)),
      Describes j (fun A r v => P A r (v ∘ ρ) (read v c))) :
    Describes m (fun A r v => ∃ c, P A r v c) := by
  let d : Describes m (fun A r v => ¬ Clause.Each (fun c => ¬ P A r v c)) := by
    apply Describes.neg
    apply each
    intro j ρ c
    exact .neg (test ρ c)
  refine ⟨d.code,fun A r θ => (d.eval A r θ).trans ?_⟩
  rw [Clause.each_iff]
  constructor
  · exact fun h => Classical.byContradiction fun miss => h fun c e => miss ⟨c,e⟩
  · exact fun ⟨c,e⟩ no => no c e

private def agreements (n V F D S p : Fin m) :
    Describes m (fun _ r v => ∀ E T, Table.Partial r (v n) (v V) (v F) E T →
      Table.Overlap r (v n) (v V) (v D) (v S) E T (v p)) := by
  apply Describes.all
  apply Describes.all
  let E := u (fresh m)
  let T := fresh (m+1)
  exact .imp (partialTable (u₂ n) (u₂ V) (u₂ F) E T)
    (overlap (u₂ n) (u₂ V) (u₂ D) (u₂ S) E T (u₂ p))

def reliable (n V F D S : Fin m) :
    Describes m (fun _ r v => Table.Reliable r (v n) (v V) (v F) (v D) (v S)) := by
  unfold Table.Reliable
  apply Describes.both
  · exact partialTable n V F D S
  apply Describes.all
  apply Describes.imp
  · exact .mem (fresh m) (u D)
  apply Describes.both
  · apply existsClause
    intro j ρ c
    exact valid c (ρ (u n)) (ρ (u F)) (ρ (fresh m))
  · exact agreements (u n) (u V) (u F) (u D) (u S) (fresh m)

def covered (n V F p : Fin m) :
    Describes m (fun _ r v => Table.Covered r (v n) (v V) (v F) (v p)) := by
  unfold Table.Covered
  apply Describes.ex
  apply Describes.ex
  exact .both (reliable (u₂ n) (u₂ V) (u₂ F) (u (fresh m)) (fresh (m+1)))
    (.mem (u₂ p) (u (fresh m)))

def readyAt (n V F p : Fin m) :
    Describes m (fun _ r v => Table.Ready r (v n) (v V) (v F) (v p)) := by
  unfold Table.Ready
  apply existsClause
  intro j ρ c
  apply Describes.both
  · exact valid c (ρ n) (ρ F) (ρ p)
  apply Describes.all
  exact .imp (uses c u (fresh j))
    (covered (u (ρ n)) (u (ρ V)) (u (ρ F)) (fresh j))

private def unchanged (i s t : Fin m) :
    Describes m (fun _ r v => AgreesOff r (v i) (v s) (v t)) :=
  ⟨LTF.B.EmbeddingFormula.agreesOff i s t,fun _ _ _ => holds_agreesOff i s t⟩

def fromChildren (c : Clause (Fin m)) (n V F s : Fin m) :
    Describes m (fun _ r v => (read v c).fromChildren r (v n) (v V) (v F) (v s)) := by
  cases c with
  | equal i j => exact .equalValue s i j
  | member i j => exact .memberValue s i j
  | neg a => exact .neg (collected n V F a s)
  | imp a b => exact .imp (collected n V F a s) (collected n V F b s)
  | all i a =>
    change Describes m (fun _ r v => ∀ t, Maps r t (v n) (v V) ∧ AgreesOff r (v i) (v s) t →
      Table.Collected r (v n) (v V) (v F) (v a) t)
    apply Describes.all
    exact .imp (.both (.maps (fresh m) (u n) (u V)) (unchanged (u i) (u s) (fresh m)))
      (collected (u n) (u V) (u F) (u a) (fresh m))

def step (n V F p s : Fin m) :
    Describes m (fun _ r v => Table.Step r (v n) (v V) (v F) (v p) (v s)) := by
  unfold Table.Step
  apply Describes.both
  · exact .mem p F
  apply Describes.both
  · exact .maps s n V
  apply each
  intro j ρ c
  exact .imp (valid c (ρ n) (ρ F) (ρ p)) (fromChildren c (ρ n) (ρ V) (ρ F) (ρ s))

def entriesAt (n V F w : Fin m) :
    Describes m (fun _ r v => G.Scan r (Table.Step r (v n) (v V) (v F)) (v w)) := by
  unfold G.Scan
  apply Describes.ex
  apply Describes.ex
  exact .both (step (u₂ n) (u₂ V) (u₂ F) (u (fresh m)) (fresh (m+1)))
    (.pair (u₂ w) (u (fresh m)) (fresh (m+1)))

@[irreducible] def ready : Describes 4 (fun _ r v => Table.Ready r (v 1) (v 2) (v 3) (v 0)) :=
  readyAt 1 2 3 0

@[irreducible] def entries : Describes 4 (fun _ r v => G.Scan r (Table.Step r (v 1) (v 2) (v 3)) (v 0)) :=
  entriesAt 1 2 3 0

/-- Parameter specialization is proved before any concrete descriptor is expanded. -/
theorem three {P : (A : Type) → (A → A → Prop) → A → A → A → A → Prop}
    (d : Describes 4 (fun A r v => P A r (v 1) (v 2) (v 3) (v 0)))
    (h : LTF.B.Valid r (LTF.B.ZAx.sep d.code.body).form) (n V F : α) :
    G.Slice r (P α r n V F) := by
  let θ := fun i : Nat => if i = 1 then n else if i = 2 then V else F
  intro D
  obtain ⟨S,row⟩ := Describes.slice d h θ D
  exact ⟨S,fun x => row x⟩

theorem slice (h : LTF.B.Valid r (LTF.B.ZAx.sep entries.code.body).form) (n V F : α) :
    G.Slice r (G.Scan r (Table.Step r n V F)) := by
  exact three (r := r) (P := fun _ r n V F w => G.Scan r (Table.Step r n V F) w)
    entries h n V F

theorem select (h : LTF.B.Valid r (LTF.B.ZAx.sep entries.code.body).form) (box : Table.Box r n V F B) :
    ∃ S, TableDomain r n V F S ∧ ∀ p s, Entry r S p s ↔ Table.Step r n V F p s :=
  box.select (R := Table.Step r n V F) (fun _ _ e => ⟨e.1,e.2.1⟩) (slice (r := r) h n V F)

end StepCuts

def stepMatrices : List LTF.B.Fm :=
  [StepCuts.ready.code.body,StepCuts.entries.code.body]

def StepSeparation (r : α → α → Prop) :=
  ∀ p ∈ stepMatrices, LTF.B.Valid r (LTF.B.ZAx.sep p).form

namespace StepSeparation

theorem domain (h : StepSeparation r) (n V F : α) :
    G.Row r (fun p => r p F ∧ Table.Ready r n V F p) := by
  exact StepCuts.three (r := r) (P := fun _ r n V F p => Table.Ready r n V F p)
    StepCuts.ready (h StepCuts.ready.code.body (.head _)) n V F F

theorem entries (h : StepSeparation r) (n V F : α) :
    G.Slice r (G.Scan r (Table.Step r n V F)) :=
  StepCuts.slice (r := r) (h StepCuts.entries.code.body (.tail _ (.head _))) n V F

theorem select (h : StepSeparation r) (box : Table.Box r n V F B) :
    ∃ S, TableDomain r n V F S ∧ ∀ p s, Entry r S p s ↔ Table.Step r n V F p s :=
  StepCuts.select (r := r) (h StepCuts.entries.code.body (.tail _ (.head _))) box

end StepSeparation

theorem fullTableOfStepTests (lang : Language r n F) (box : Table.Box r n V F B)
    (h : StepSeparation r) : ∃ S, FullTable r n V F S :=
  fullTableOfStep lang box (h.domain n V F) (h.entries n V F)

#print axioms StepCuts.ready
#print axioms StepCuts.entries
#print axioms StepCuts.select
#print axioms StepSeparation.select
#print axioms fullTableOfStepTests
end LTF.TOP2
