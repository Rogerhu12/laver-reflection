import LTF.TOP2.BranchDiagonal
import LTF.TOP2.LanguageFullLive

/-!
# The common positive address on the graded branch

Only the diagonal separation instance is added to the axioms.
The common formula and the eight old conditions are signed, with
neither asserted as a positive root in the arithmetic program.

For this single program, the common bit is equivalent to existence
of a genuine upper history whose index has a limit above omega below
it. A positive read then gives the original five counterexample terms
and the same trace for the construction of K.
-/
namespace LTF.TOP2.Branch.FullInput
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open LTF.TOP3.Command.Heredity.Expiry (extras stageCutsOn)
open Bill (queries flatten program origin)
variable {M : Type} [Ops M]

def tests (ps : List Fm) := Common.goal :: Common.tests ps

def wire (ss rs ps : List Fm) := stream (diagonal.body :: ss) rs (tests ps)

private def ask (w : Form 9) (p : Fm) : Form 8 :=
  w.sub (Fin.cases (Compile.pos p (fun _ => .num 0)) (fun i => .var i))

private theorem atAsk (w : Form 9) (p : Fm) (ρ : Fin 8 → M) :
    sat ρ (ask w p) ↔ signal w ρ (address p origin) := by
  rw [ask,sat_sub,signal]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ w)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change val ρ (Compile.pos p (fun _ => .num 0)) = address p origin
    rw [Compile.atPos]
    <;> rfl
  · rfl

def hit (ss rs ps : List Fm) : Form 8 := ask (wire ss rs ps) Common.goal

theorem atHit (ss rs ps : List Fm) (ρ : Fin 8 → M) :
    sat ρ (hit ss rs ps) ↔ signal (wire ss rs ps) ρ (address Common.goal origin) :=
  atAsk (wire ss rs ps) Common.goal ρ

theorem diagonalPaid (ss rs : List Fm) :
    ZAx.sep diagonal.body ∈ axiomsAt (diagonal.body :: ss) rs := by
  have inner : diagonal.body ∈ flatten :: (tableMatrices ++ (diagonal.body :: ss)) :=
    .tail _ (List.mem_append.mpr (.inr (.head _)))
  have test : diagonal.body ∈ queries (flatten :: (tableMatrices ++ (diagonal.body :: ss))) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ inner)))))
  exact .tail _ (.tail _ (.tail _ (List.mem_append.mpr
    (.inl (List.mem_map.mpr ⟨_,test,rfl⟩)))))

variable [IsPA M]

/-- All readings of the atomic quotient on this signal see the same
upper-history condition. Even a reflexive equality implies cofinality. -/
theorem hitIff (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (t : Traced (signal (wire ss rs ps) ρ) Equalities) :
    sat ρ (hit ss rs ps) ↔ Upper (Equalities.mem t) := by
  have late := lateOfSignal (program (axiomsAt (diagonal.body :: ss) rs) (tests ps) extras)
    ρ (Equalities.reflAt t (num 0))
  obtain ⟨_,_,_,rows,_,_,law,cert⟩ :=
    stageCutsOn (tableMatrices ++ (diagonal.body :: ss)) rs (tests ps) ρ late
  have signed : Traced (signal (wire ss rs ps) ρ) (fun k u => Signed k u Common.goal) :=
    cert.map (fun _ _ d => d.2.2.1 Common.goal (.head _))
  have read := (Equalities.atoms t).holds Common.goal signed origin
  exact (atHit ss rs ps ρ).trans (read.trans
    (upperIff (r := Equalities.mem t) rows (law _ (diagonalPaid ss rs)) _))

theorem hitExactly (ss rs ps : List Fm) (ρ : Fin 8 → M) :
    sat ρ (hit ss rs ps) ↔
      ∃ t : Traced (signal (wire ss rs ps) ρ) Equalities, Upper (Equalities.mem t) := by
  constructor
  · intro h
    have late := lateOfSignal (program (axiomsAt (diagonal.body :: ss) rs) (tests ps) extras)
      ρ ((atHit ss rs ps ρ).mp h)
    obtain ⟨cert,_⟩ := Bill.collect (axiomsAt (diagonal.body :: ss) rs) (tests ps) extras ρ late
    have t : Traced (signal (wire ss rs ps) ρ) Equalities := cert.map (fun _ _ d => d.1)
    exact ⟨t,(hitIff ss rs ps ρ t).mp h⟩
  rintro ⟨t,upper⟩
  exact (hitIff ss rs ps ρ t).mpr upper

private theorem recover {v : M → Prop} {zs : List ZAx} {ps : List Fm}
    (t : Traced v Equalities) (rows : G.Rows (Equalities.mem t))
    (cuts : RangeCut.Five (Equalities.mem t))
    (cert : Traced v (Bill.Evidence zs (tests ps)))
    (yes : v (address Common.goal origin)) (ρ : Fin 8 → M) :
    Traced v (Ranks (Compile.eval (Common.terms (fun _ => .num 0)) ρ)) := by
  have old : Traced v (fun k u => Equalities k u ∧ Signed k u Witnesses.conditions.body) :=
    cert.map (fun _ _ d => ⟨d.1,d.2.2.1 _ (.tail _ (.head _))⟩)
  have both := Picks.appendHit (p := Common.goal) (θ := origin) cert
    (fun _ _ d => d.2.2.1 _ (.head _)) yes
  have a : Traced v (Picks.Has Equalities origin Common.goal) :=
    both.map (fun _ _ d => ⟨d.1.1,d.2⟩)
  exact Common.readAt t rows cuts old
    (Picks.unpack [1,2,3,4,5] Common.clauses.body ρ (fun _ => .num 0) a)

theorem readHit (ss rs ps : List Fm) (ρ : Fin 8 → M) (h : sat ρ (hit ss rs ps)) :
    ∃ t : Traced (signal (wire ss rs ps) ρ) Equalities,
      G.Rows (Equalities.mem t) ∧ (∃ a, ∀ x, ¬ Equalities.mem t x a) ∧
      Traced (signal (wire ss rs ps) ρ)
        (Ranks (Compile.eval (Common.terms (fun _ => .num 0)) ρ)) := by
  have yes := (atHit ss rs ps ρ).mp h
  have late := lateOfSignal (program (axiomsAt (diagonal.body :: ss) rs) (tests ps) extras) ρ yes
  obtain ⟨t,cuts,_,rows,empty,_,_,cert⟩ :=
    stageCutsOn (tableMatrices ++ (diagonal.body :: ss)) rs (tests ps) ρ late
  exact ⟨t,rows,empty,recover (ps := ps) t rows cuts cert yes ρ⟩

#print axioms atHit
#print axioms diagonalPaid
#print axioms hitIff
#print axioms hitExactly
#print axioms readHit
end LTF.TOP2.Branch.FullInput
