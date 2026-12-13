/- Adapted for the G14 column construction from LTF/UG3/Relative.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Square

namespace LTF.UG2.Column.Relative
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open RankRule (sub)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def included (r x y : Nat) := all 72 (imp (mem 72 r) (imp (mem 72 x) (mem 72 y)))
def closedUnder (r : Nat) := all 64 (all 65 (imp (mem 64 r) (imp (sub 65 64) (mem 65 r))))
def points (r s t v : Nat) := conj (mem s r) (conj (mem t r) (mem v r))
def subTest : Tree (all 80 (all 81 (all 82 (imp (Endpoint.trans 80)
    (imp (mem 81 80) (iff (sub 81 82) (included 80 81 82))))))) := by
  let Γ := [mem 81 80,Endpoint.trans 80]
  have h : Seq Γ (Endpoint.trans 80) := Seq.top.weak
  have a : Seq Γ (imp (sub 81 82) (included 80 81 82)) := by
    have s : Seq (sub 81 82::Γ) (sub 81 82) := Seq.top
    have d : Seq (sub 81 82::Γ) (imp (mem 72 81) (mem 72 82)) := s.inst 72 (by decide)
    exact (Seq.gen 72 d.weak.intro (fresh (by decide))).intro
  have b : Seq Γ (imp (included 80 81 82) (sub 81 82)) := by
    have s : Seq (included 80 81 82::Γ) (included 80 81 82) := Seq.top
    have x : Seq Γ (all 81 (imp (mem 81 80) (all 72 (imp (mem 72 81) (mem 72 80))))) :=
      Alpha.convert h (by decide)
    have v := (x.spec.mp (Seq.top (p := mem 81 80))).spec
    have y : Seq (mem 72 81::included 80 81 82::Γ) (mem 72 82) :=
      (s.spec.weak.mp (v.weak.weak.mp Seq.top)).mp Seq.top
    have z : Seq (included 80 81 82::Γ) (sub 81 82) :=
      Alpha.convert (Seq.gen 72 y.intro (fresh (by decide))) (by decide)
    exact z.intro
  exact .generalize 80 (.generalize 81 (.generalize 82 (Seq.pair a b).intro.intro.proof))

end LTF.UG2.Column.Relative
