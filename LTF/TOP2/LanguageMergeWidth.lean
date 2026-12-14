import LTF.TOP2.LanguageMergeReady

/-!
# The original three tables at every internal width

The five counter equations suffice for this choice. With a live
program they give both stage histories on the actual reading. When
the program has no arbitrarily late certificates the very same
reading has an empty membership relation. Every width then has no
coordinates, so all five satisfaction rules can be verified directly.
This second case cannot witness a left limit.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open LTF.B (Fm)
open LTF.B.EmbeddingFormula (limit rankStage)
variable {α M : Type} [Ops M] {r : α → α → Prop} {a : I.Levels}

private theorem emptyTable {n V F S : α} (zero : ∀ i, ¬ r i n)
    (hf : ∀ p, ¬ r p F) (hs : ∀ p, ¬ r p S) : FullTable r n V F S := by
  refine ⟨fun w hw => (hs w hw).elim,?_⟩
  intro s _
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun i _ _ h => (zero i h.1).elim
  · exact fun i _ _ h => (zero i h.1).elim
  · exact fun u _ h => (hf u h.1).elim
  · exact fun u _ _ h => (hf u h.1).elim
  exact fun i _ _ h => (zero i h.1).elim

private theorem emptyTriple (clear : ∀ x y, ¬ r x y) (n V W : α) :
    ∃ F S T, Interface.Triple r n V W F S T :=
  ⟨n,n,n,language_empty (fun i => clear i n) (fun i => clear i n),
    emptyTable (fun i => clear i n) (fun i => clear i n) (fun i => clear i n),
    emptyTable (fun i => clear i n) (fun i => clear i n) (fun i => clear i n)⟩

private theorem readHistory (σ : Fin 14 → M) (R : TOP3.Reading a (env 6 σ) r)
    (θ : Nat → α) (links : ∀ i, R.link (names σ i) (θ i))
    (rank : sat σ (Fixed.eight a)) : Interface.Histories r θ := by
  have read (p : B.ArithGraph.Scoped 6) :
      sat σ (Top.part a 6 p) ↔ B.Fm.Holds r θ p.body :=
    R.part p σ θ rfl links
  simp only [Fixed.eight,sat_and] at rank
  obtain ⟨left,right,_,_,source,target,_,_⟩ := rank
  refine ⟨?_,?_,?_,?_⟩
  · exact (holds_limit (r := r) (θ := θ) (m := 6) 1).mp ((read (limit 1)).mp left)
  · exact (holds_limit (r := r) (θ := θ) (m := 6) 2).mp ((read (limit 2)).mp right)
  · exact (H6.Rank.stageAt ..).mp ((read (rankStage 1 3)).mp source)
  exact (H6.Rank.stageAt ..).mp ((read (rankStage 2 4)).mp target)

variable [IsPA M] (ss rs ps fs : List Fm)

theorem atWidth (σ : Fin 14 → M) (binds : sat σ (Fixed.five fixedTerms))
    (d : M) (width : sat (ext d σ) (Top.width (levels (display ss rs ps fs) (fixedTerms 4)))) :
    sat (ext d σ) (hide 15 3 (Interface.cut (levels (display ss rs ps fs) (fixedTerms 4)))) := by
  let p := runAt ss rs ps fs
  by_cases late : Late (check p (env 6 σ))
  · obtain ⟨t,L,upper,pay,s⟩ := upperOfLate ss rs ps fs (env 6 σ) late
    have rank := L.select σ (Equalities.atoms t) s pay binds upper
    let R := L.reading (Equalities.atoms t) (fixedTerms 4)
    let θ := L.cls ∘ Equalities.obj t ∘ names σ
    have H := readHistory σ R θ (fun _ => rfl) rank
    exact Interface.atWidthOfTests R σ θ rfl (fun _ => rfl) H (tables pay) d width
  let R := reading (wrapper (readF p)) (fixedTerms 4) (env 6 σ) (idle p (env 6 σ) late)
  refine Interface.atWidthFrom R σ (fun _ => ()) rfl (fun _ => rfl) ?_ d width
  intro n _
  exact emptyTriple (r := fun _ _ : Unit => False) (fun _ _ h => h) n () ()

#print axioms atWidth
end LTF.TOP2.Branch.Merge
