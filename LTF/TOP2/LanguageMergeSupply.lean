import LTF.TOP2.BranchGrowUpper
import LTF.TOP2.BranchPower
import LTF.TOP2.LanguageMergeSelect
import LTF.TOP2.LanguageGatherList

/-!
# One program for the upper history and the eight selected tests

The witness collection formulas, the subset trace test, and the
translated common goal all use the same tape. The three collection
matrices deal with intersection, earlier bounds and the successor
graph. No replacement or foundation schema is assumed.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env)
open LTF.B (Fm ZAx)
open FullInput (retained)
variable {M : Type} [Ops M] [IsPA M]

def matricesAt := (crop :: growthQueries).map pull

def additions (fs : List Fm) := [powerTest] ++ (matricesAt.map Collects.formula ++ fs)

def display (ss rs ps fs : List Fm) := output (growth ++ ss) rs ps (additions fs)

private theorem collected {v : M → Prop}
    (t : Traced v Equalities) (L : Base (Equalities.mem t)) (fs : List Fm)
    (extra : ∀ f ∈ additions fs, Traced v (Positive Bill.origin f)) :
    Grow.Power L.mem ∧ ∀ q ∈ growthQueries, Collects L.mem q := by
  have raw := TOP3.Command.Heredity.Expiry.Gather.readAll matricesAt t
    (fun f h => extra f (.tail _ (List.mem_append_left fs h)))
  have quotient (f : Fm) (h : f ∈ crop :: growthQueries) : Collects L.mem f :=
    L.collects (p := f) (raw _ (List.mem_map.mpr ⟨f,h,rfl⟩))
  have test := Bill.closedValid powerClosed t (extra powerTest (.head _))
  exact ⟨L.power test (quotient crop (.head _)),fun q h => quotient q (.tail _ h)⟩

theorem upperOnTape (ss rs ps fs : List Fm) {n : Nat}
    (closed : ∀ f ∈ additions fs, ∀ i, f.free i = false)
    (paid : TOP3.Command.Heredity.Expiry.Added.Paid (additions fs) n) (ρ : Fin 8 → M)
    (bad : SatCtx (Branch.base ρ) I.Schedule.bad) :
    let v := signal (tape (growth ++ ss) rs ps (additions fs)) ρ
    ∃ t : Traced v Equalities, ∃ L : Base (Equalities.mem t),
      FullInput.Upper L.mem ∧ PaidCuts L.mem (targets (growth ++ ss)) ∧
      Traced v (fun k u => Equalities k u ∧ Signed k u (pull Common.goal)) := by
  obtain ⟨t,L,_,⟨e,empty⟩,pay,_,law,extra,cert⟩ :=
    onBranch (growth ++ ss) rs ps (additions fs) ρ
      (FullInput.Nested.extended (charges (growth ++ ss)) rs (query ps)
        (additions fs) closed paid ρ bad)
  obtain ⟨U,ind⟩ := L.infinity (Equalities.obj t (num 0))
    (law ZAx.infinity (.tail _ (.head _)))
  obtain ⟨power,col⟩ := collected t L fs extra
  have p : PaidCuts L.mem growth :=
    fun q h => paidExtra pay q (List.mem_append_left ss h)
  exact ⟨t,L,L.upper e empty ind pay p col power,pay,
    cert.map (fun _ _ d => ⟨d.1,d.2.2.1 _ (.tail _ (.tail _ (.head _)))⟩)⟩

theorem chosen (ss rs ps fs : List Fm) {n : Nat}
    (closed : ∀ f ∈ additions fs, ∀ i, f.free i = false)
    (paid : TOP3.Command.Heredity.Expiry.Added.Paid (additions fs) n) :
    Fixed.Front (display ss rs ps fs) fixedTerms retained := by
  let w := display ss rs ps fs
  let Δ := Fixed.context w fixedTerms retained
  have init := firstFive (growth ++ ss) rs ps (additions fs) closed paid fixedTerms
  have rank : Proof Δ (Fixed.eight (levels w (fixedTerms 4))) := by
    apply I.consequence
    intro N _ _ σ ctx
    have old := Fixed.retainedAt (w := w) (φ := fixedTerms) (Γ := retained) ctx
    have bad := TrialLower.badAt (env 6 σ) (fun _ h => old _ (.tail _ h)) (old _ (.head _))
    obtain ⟨t,L,upper,pay,s⟩ := upperOnTape ss rs ps fs closed paid (env 6 σ) bad
    have cut : sat σ (Fixed.batch w fixedTerms) := ctx _ (.head _)
    exact L.select σ (Equalities.atoms t) s pay ((sat_and ..).mp cut).2 upper
  refine ⟨init,rank,?_⟩
  have tests : Interface.InputOfTests (levels w (fixedTerms 4)) Δ :=
    input (growth ++ ss) rs ps (additions fs) closed paid (fixedTerms 4)
      (fun _ h => .tail _ h)
  unfold Fixed.eight at rank
  exact Interface.componentsOfTests tests
    ⟨init.labels,rank.fst,rank.snd.fst,rank.snd.snd.snd.snd.fst,rank.snd.snd.snd.snd.snd.fst⟩

#print axioms upperOnTape
#print axioms chosen
end LTF.TOP2.Branch.Merge
