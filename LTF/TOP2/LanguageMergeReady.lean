import LTF.TOP2.LanguageMergeFront
import LTF.TOP2.LanguageMergeTests

/-!
# The exact support for the five rank names

Recover the selected history directly from arbitrarily late
certificates of this very program. No assumption on failed trials
occurs in this direction. The converse uses the literal left limit
of any successful choice.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env)
open LTF.B (Fm ZAx)
open FullInput (axiomsAt diagonal tests)
variable {M : Type} [Ops M] [IsPA M] (ss rs ps fs : List Fm)

def runAt : Form 10 :=
  Bill.program (axiomsAt (diagonal.body :: charges (growth ++ ss)) rs)
    (tests (query ps)) (FullInput.Nested.roots (additions fs))

theorem upperOfLate (ρ : Fin 8 → M) (late : Late (check (runAt ss rs ps fs) ρ)) :
    let v := signal (readF (runAt ss rs ps fs)) ρ
    ∃ t : Traced v Equalities, ∃ L : Base (Equalities.mem t),
      FullInput.Upper L.mem ∧ PaidCuts L.mem (targets (growth ++ ss)) ∧
      Traced v (fun k u => Equalities k u ∧ Signed k u (pull Common.goal)) := by
  obtain ⟨t,L,_,⟨e,empty⟩,pay,_,law,extra,cert⟩ :=
    onBranch (growth ++ ss) rs ps (additions fs) ρ late
  obtain ⟨U,ind⟩ := L.infinity (Equalities.obj t (num 0))
    (law ZAx.infinity (.tail _ (.head _)))
  have raw := TOP3.Command.Heredity.Expiry.Gather.readAll matricesAt t
    (fun f h => extra f (.tail _ (List.mem_append_left fs h)))
  have quotient (f : Fm) (h : f ∈ crop :: growthQueries) : Collects L.mem f :=
    L.collects (p := f) (raw _ (List.mem_map.mpr ⟨f,h,rfl⟩))
  have test := Bill.closedValid powerClosed t (extra powerTest (.head _))
  have power := L.power test (quotient crop (.head _))
  have p : PaidCuts L.mem growth :=
    fun q h => paidExtra pay q (List.mem_append_left ss h)
  exact ⟨t,L,L.upper e empty ind pay p (fun q h => quotient q (.tail _ h)) power,pay,
    cert.map (fun _ _ d => ⟨d.1,d.2.2.1 _ (.tail _ (.tail _ (.head _)))⟩)⟩

theorem fieldsOfLate (σ : Fin 14 → M) (binds : sat σ (Fixed.five fixedTerms))
    (late : Late (check (runAt ss rs ps fs) (env 6 σ))) :
    sat σ (Fixed.eight (levels (display ss rs ps fs) (fixedTerms 4))) := by
  obtain ⟨t,L,upper,pay,s⟩ := upperOfLate ss rs ps fs (env 6 σ) late
  exact L.select σ (Equalities.atoms t) s pay binds upper

theorem fieldsIff (σ : Fin 14 → M) (binds : sat σ (Fixed.five fixedTerms)) :
    sat σ (Fixed.eight (levels (display ss rs ps fs) (fixedTerms 4))) ↔
      Late (check (runAt ss rs ps fs) (env 6 σ)) := by
  refine ⟨fun h => ?_,fieldsOfLate ss rs ps fs σ binds⟩
  exact lateOfLimit (runAt ss rs ps fs) (fixedTerms 4) σ ((sat_and ..).mp h).1

#print axioms upperOfLate
#print axioms fieldsIff
end LTF.TOP2.Branch.Merge
