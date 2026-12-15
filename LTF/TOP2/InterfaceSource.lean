import LTF.TOP2.TableInternal
import LTF.TOP2.TableImage
import LTF.TOP2.LanguageStep
import LTF.TOP2.Interface

/-!
# A source table from local tests on the actual target rank

The premise V ∈ W is explicit. In the PA proof it is the same
membership field as Seven.Proofs.inside. The two existential witnesses
are F and S. The syntax and source formulas hold after adjoining any
typed final name, so the target remains free for the transfer.

At the relation level the two positive tests of Seven.Tests suffice
to construct that target. The test on the Tarski formula is still
required. No step of the argument assumes table agreement.
-/
namespace LTF.TOP2
open Laver.Arith LTF.A.Model
open LTF.B.ArithGraph (InOmega Entry)
open LTF.B.EmbeddingFormula (language tarski)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
open LTF.L1
open LTF.L1.Rows (env atUn un pop)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3 (Reading)
open LTF.TOP3.Reading (index snoc)
variable {α : Type} {r : α → α → Prop} {n V W F U l t : α}

namespace RangeCut

/-- Every assignment is bounded in V before the scan is evaluated
inside W. Its external truth parameter is then restricted to V. -/
theorem sourceOfLocal (d : Data r W) (localRows : LocalRows r W)
    (left : G.Limit r l) (src : Stage r l V) (inside : r V W)
    (hn : InOmega r n) (lang : Language r n F) : ∃ S, FullTable r n V F S := by
  have lower : Data r V := ⟨rankBound left src,d.rows,d.extn,d.cuts⟩
  have rowsV := localRows.below d (d.rank.closed V inside)
  have low (s : α) (hs : Maps r s n V) := lower.assignmentOfLocal rowsV left src hn hs
  exact lower.fullOfRow rowsV hn lang low (stepLower d localRows lower.rank inside hn lang low)

/-- The arguments base, fixed, member, truth and image are available
at the original call to Seven.agree, in addition to the local rows.
The same h transports the selected S and the codes used to trim it. -/
theorem tablesByImage {h : α → α}
    (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (rows : G.Rows r) (extn : Update.SetExt r) (cuts : Five r)
    (localRows : LocalRows r W)
    (base : RankBound r U) (fixed : ∀ x, r x U → h x = x)
    (member : ∀ x y, r x W → r y W → r x y → r (h x) (h y))
    (truth : TableShift.Carries r W h (tarski (m := 4) 0 1 2 3).body)
    (image : h V = W) (hn : InOmega r n) :
    ∃ F S T, Interface.Triple r n V W F S T ∧
      ∀ p s, Entry r T p s ↔ r p F ∧ Entry r (h S) p s := by
  have d : Data r W := ⟨rankBound right tgt,rows,extn,cuts⟩
  obtain ⟨F,lang⟩ := d.languageOfLocal localRows hn
  obtain ⟨S,source⟩ := sourceOfLocal d localRows left src inside hn lang
  obtain ⟨T,target,read⟩ := targetOfImage left src right tgt inside cuts.keep
    base fixed member truth image hn lang source
  exact ⟨F,S,T,⟨lang,source,target⟩,read⟩

end RangeCut

namespace Interface
variable {a : I.Levels} {Δ : Context 14}

def SourceInput (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (A : Type) (r : A → A → Prop) (R : Reading a (env 6 σ) r),
      G.Rows r ∧ Update.SetExt r ∧ RangeCut.Five r ∧
      ∀ θ : Nat → A, (∀ i, R.link (σ (index 6 i)) (θ i)) → RangeCut.LocalRows r (θ 4)

/-- F and S are typed before the last name is introduced. The final
two conjuncts are literally the original syntax and source formulas. -/
def sourceCut (a : I.Levels) : Form 17 :=
  .and (.and (un 9 a.upper 1) (un 9 a.upper 0))
    (.all (.imp (un 10 a.upper 0) (.and (Top.syntaxSet a) (Top.sourceTable a))))

private theorem putSource {M : Type} [Ops M] {ρ : Fin 8 → M}
    (R : Reading a ρ r) (σ : Fin 15 → M) (θ : Nat → α)
    (base : env 7 σ = ρ) (names : ∀ i, R.link (σ (index 7 i)) (θ i))
    {F S : α} (lang : Language r (θ 6) F) (source : FullTable r (θ 6) (θ 3) F S) :
    sat σ (hide 15 2 (sourceCut a)) := by
  obtain ⟨f,hf⟩ := R.onto F
  obtain ⟨s,hs⟩ := R.onto S
  let τ := ext s (ext f σ)
  have old : env 9 τ = ρ := base
  simp only [hide,sat_ex]
  refine ⟨f,s,?_⟩
  change sat τ (sourceCut a)
  simp only [sourceCut,sat_and,atUn 9,old]
  refine ⟨⟨(R.typed f).mpr ⟨F,hf⟩,(R.typed s).mpr ⟨S,hs⟩⟩,?_⟩
  intro t typed
  have prior : env 10 (ext t τ) = ρ := base
  rw [atUn 10,prior] at typed
  obtain ⟨T,ht⟩ := (R.typed t).mp typed
  let η := snoc 9 (snoc 8 (snoc 7 θ F) S) T
  have links : ∀ i, R.link (ext t τ (index 10 i)) (η i) :=
    R.extend (R.extend (R.extend names hf) hs) ht
  rw [sat_and]
  constructor
  · apply (R.part (language (m := 10) 6 7) (ext t τ) η prior links).mpr
    apply (holds_language ..).mpr
    exact lang
  · apply (R.part (tarski (m := 10) 6 3 7 8) (ext t τ) η prior links).mpr
    apply (holds_tarski ..).mpr
    exact source

theorem hiddenSource (input : SourceInput a Δ) (P : Premises a Δ)
    (inside : Proof Δ (Top.member a 6 2 1)) :
    Proof (widths a Δ) (hide 15 2 (sourceCut a)) := by
  apply I.consequence
  intro M _ _ τ ctx
  let σ : Fin 14 → M := fun i => τ i.succ
  have e : τ = ext (τ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have rest : SatCtx τ (raiseCtx Δ) := fun _ h => ctx _ (.tail _ h)
  rw [e] at rest
  have prior := (raise_iff _).mp rest
  obtain ⟨A,s,R,rows,extn,cuts,localRows⟩ := input M σ prior
  obtain ⟨θ,names⟩ := labels σ R (soundCtx P.labels σ prior)
  have H := histories P σ prior R θ names
  have vw := (R.member (j := 6) σ 2 1 rfl (names 3) (names 4)).mp
    (soundCtx inside σ prior)
  have w : sat τ (Top.width a) := ctx _ (.head _)
  rw [e] at w ⊢
  rw [Top.width,sat_and] at w
  have typed := w.1
  rw [atUn 7,pop 6] at typed
  obtain ⟨m,hm⟩ := (R.typed (τ 0)).mp typed
  let θ' := snoc 6 θ m
  have more := R.extend names hm
  have test := (R.part (B.ArithGraph.natural (m := 7) 6) (ext (τ 0) σ) θ' rfl more).mp w.2
  have hn : InOmega s m := (B.ArithGraph.holds_natural ..).mp test
  have d : RangeCut.Data s (θ 4) := ⟨rankBound H.right H.target,rows,extn,cuts⟩
  have localW := localRows θ names
  obtain ⟨F,lang⟩ := d.languageOfLocal localW hn
  obtain ⟨S,source⟩ := RangeCut.sourceOfLocal d localW H.left H.source vw hn lang
  exact putSource R (ext (τ 0) σ) θ' rfl more (F := F) (S := S) lang source

end Interface

#print axioms RangeCut.sourceOfLocal
#print axioms RangeCut.tablesByImage
#print axioms Interface.hiddenSource
end LTF.TOP2
