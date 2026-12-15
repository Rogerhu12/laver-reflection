import LTF.TOP2.TableBound
import LTF.TOP2.LanguageCuts
import LTF.G.Internal

/-!
# The coding hypothesis of the common-width transfer lemma

The language and both tables now have their literal five-constructor
meaning. The coding hypothesis follows from one limit stage, separation,
pair and tuple bounds. A separate lemma selects low names when the two
cuts satisfy the Tarski–Vaught criterion. It leaves the action on those
names to the transfer argument.
-/
namespace LTF.TOP2
open LTF.B.Fm (Holds)
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.H6.FiniteGraph (Maps holds_maps)
open LTF.H6.Rank (Stage SubsetOf)
variable {α : Type} {r : α → α → Prop} {ω l A n V F : α}

/-- The two graph conventions differ in the direction of the
uniqueness equality and in the grouping of the three clauses. -/
theorem mapsTo_iff (s n V : α) : G.MapsTo r s n V ↔ Maps r s n V := by
  constructor
  · rintro ⟨domain,total,range⟩
    refine ⟨⟨domain,?_⟩,range⟩
    intro i hi
    obtain ⟨x,hx,unique⟩ := total i hi
    exact ⟨x,hx,fun y hy => (unique y hy).symm⟩
  · rintro ⟨⟨domain,total⟩,range⟩
    refine ⟨domain,?_,range⟩
    intro i hi
    obtain ⟨x,hx,unique⟩ := total i hi
    exact ⟨x,hx,fun y hy => (unique y hy).symm⟩

theorem agreement_iff (e n V W F S T : α) :
    G.Internal.Agreement r e n V W F S T ↔ H6.Atomic.Agree r e n V W F S T := by
  constructor
  · intro agree s hs
    obtain ⟨t,ht,moved,same⟩ := agree s ((mapsTo_iff s n V).mpr hs)
    exact ⟨t,(mapsTo_iff t n W).mp ht,moved,same⟩
  · intro agree s hs
    obtain ⟨t,ht,moved,same⟩ := agree s ((mapsTo_iff s n V).mp hs)
    exact ⟨t,(mapsTo_iff t n W).mpr ht,moved,same⟩

def internalForms (r : α → α → Prop) : G.Internal.Forms α :=
  ⟨Language r,FullTable r⟩

/-- The transported assignment is still chosen before the formula. -/
theorem holds_elementary {θ : Nat → α} {m : Nat} (e V W : Fin m)
    (numbers : ∀ n, r n ω ↔ InOmega r n) :
    Holds r θ (elementary e V W).body ↔
      G.Internal.Elementary r (internalForms r) ω (θ e) (θ V) (θ W) := by
  let N := u₃ (fresh m)
  let F := u₂ (fresh (m+1))
  let S := u (fresh (m+2))
  let T := fresh (m+3)
  change Holds r θ (conj (mapsTo e V W) (univ (arr (natural (fresh m))
    (existsF (existsF (existsF (conj (language N F)
      (conj (tarski N (u₄ V) F S) (conj (tarski N (u₄ W) F T)
        (agreement (u₄ e) N (u₄ V) (u₄ W) F S T)))))))))).body ↔ _
  simp only [holds_conj,holds_maps,holds_univ,holds_arr,holds_natural,holds_ex,
    holds_language,holds_tarski,H6.Atomic.holds_agreement,N,F,S,T,u₄,u₃,u₂,
    read_old,read_new,G.Internal.Elementary,internalForms,mapsTo_iff,agreement_iff,numbers]

/-- Construct both kinds of witnesses for all carriers from the same
family of formula cuts. The row of assignments is independent of F. -/
theorem internalCodingOfCuts
    (syntaxRows : ∀ n, r n ω → ∃ F, Language r n F)
    (rows : G.Rows r) (tuples : ∀ n V, r n ω → G.Row r (fun s => Maps r s n V))
    (cuts : ∀ n V F, TableCuts r n V F) :
    G.Internal.Coding r (internalForms r) ω := by
  refine ⟨syntaxRows,?_,?_⟩
  · intro n V F hn lang
    exact fullTableOfRows lang rows (tuples n V hn) (cuts n V F)
  · intro n V hn
    obtain ⟨D,row⟩ := tuples n V hn
    exact ⟨D,fun s => (row s).trans (mapsTo_iff s n V).symm⟩

/-- The actual closed separation scheme suffices for all the cuts.
Only the names below the internal width enter the language. -/
theorem internalCoding (lim : G.Limit r l) (stage : Stage r l A)
    (numbers : ∀ n, r n ω → InOmega r n) (ext : Update.SetExt r) (rows : G.Rows r)
    (powers : ∀ B, G.Row r (fun s => SubsetOf r s B))
    (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) :
    G.Internal.Coding r (internalForms r) ω := by
  refine internalCodingOfCuts (fun n hn =>
    languageOfSeparation lim stage (numbers n hn) (sep languageMatrix.body))
    rows ?_ (tableCutsOfSeparation sep)
  intro n V _
  exact Assignments.ofRows ext rows powers
    (mapsSliceOfSeparation (sep (mapsTo (m := 3) 0 1 2).body) n V)

theorem internalCodingOfComprehension (lim : G.Limit r l) (stage : Stage r l A)
    (numbers : ∀ n, r n ω → InOmega r n) (ext : Update.SetExt r) (rows : G.Rows r)
    (powers : ∀ B, G.Row r (fun s => SubsetOf r s B)) (comp : G.Comprehension r) :
    G.Internal.Coding r (internalForms r) ω := by
  refine internalCodingOfCuts (fun n hn =>
    languageOfComprehension ((rankBound lim stage).generated (numbers n hn)) comp)
    rows ?_ (tableCutsOfComprehension comp)
  intro n V _
  exact Assignments.ofRows ext rows powers
    (comp (fun s => Maps r s n V) (pure_maps .root (.param n) (.param V)))

section Low
variable {base lo : α}

private theorem lowParam {Γ : Type} {x D : α} (inside : r x D) :
    G.Var (G.Incl r D) (fun _ : Γ => x) :=
  G.Var.param (i := G.Incl r D) (Γ := Γ) ⟨x,inside⟩

theorem languageIn (tv : G.TV r (G.Incl r base)) (hn : r n base)
    (existsF : ∃ F, Language r n F) : ∃ F, r F base ∧ Language r n F := by
  obtain ⟨F,hf⟩ := tv (fun F => Language r n F)
    (pure_language (lowParam hn) .root) existsF
  exact ⟨F.val,F.property,hf⟩

theorem tableIn (tv : G.TV r (G.Incl r lo)) (hn : r n lo) (hv : r V lo) (hf : r F lo)
    (existsS : ∃ S, FullTable r n V F S) : ∃ S, r S lo ∧ FullTable r n V F S := by
  obtain ⟨S,hs⟩ := tv (fun S => FullTable r n V F S)
    (pure_fullTable (lowParam hn) (lowParam hv) (lowParam hf) .root) existsS
  exact ⟨S.val,S.property,hs⟩

theorem tuplesIn (tv : G.TV r (G.Incl r lo)) (hn : r n lo) (hv : r V lo)
    (row : G.Row r (fun s => G.MapsTo r s n V)) :
    ∃ D, r D lo ∧ ∀ s, r s D ↔ G.MapsTo r s n V := by
  have defn : G.Pure r (G.Incl r lo) (fun D => ∀ s, r s D ↔ Maps r s n V) := by
    apply G.Pure.all
    exact .iff' (.mem .top (.wk .root)) (pure_maps .top (lowParam hn) (lowParam hv))
  obtain ⟨A,ra⟩ := row
  obtain ⟨D,hD⟩ := tv _ defn ⟨A,fun s => (ra s).trans (mapsTo_iff s n V)⟩
  exact ⟨D.val,D.property,fun s => (hD s).trans (mapsTo_iff s n V).symm⟩

/-- One choice of F and S, plus an object containing every assignment
that can occur in the source test. No action is required to choose them. -/
theorem lowWitnesses (coding : G.Internal.Coding r (internalForms r) ω)
    (small : G.TV r (G.Incl r base)) (large : G.TV r (G.Incl r lo))
    (sub : ∀ x, r x base → r x lo) (hn : r n ω) (nb : r n base) (hv : r V lo) :
    ∃ F S D, r F base ∧ r S lo ∧ r D lo ∧ Language r n F ∧ FullTable r n V F S ∧
      ∀ s, r s D ↔ Maps r s n V := by
  obtain ⟨F,bf,lang⟩ := languageIn small nb (coding.lang n hn)
  obtain ⟨S,ls,table⟩ := tableIn large (sub n nb) hv (sub F bf) (coding.truth n V F hn lang)
  obtain ⟨D,ld,row⟩ := tuplesIn large (sub n nb) hv (coding.tuples n V hn)
  exact ⟨F,S,D,bf,ls,ld,lang,table,fun s => (row s).trans (mapsTo_iff s n V)⟩

end Low

#print axioms holds_elementary
#print axioms internalCoding
#print axioms internalCodingOfComprehension
#print axioms lowWitnesses
end LTF.TOP2
