import LTF.H6.Trace

/-!
# The four fresh witnesses and T21 through T25

The same proof context selects a concrete graph and supplies the
checks on it. The final iterate test reduces to the embedding's values
on the explicitly named points.
-/
namespace LTF.H6.Run
open Laver.Arith LTF.A.Model
open LTF.H6.Names (ord domain mem)
open LTF.L1.Rows (env atUn un)
open LTF.L1
open LTF.D.Internal.Supply (hide)
variable {M : Type} [Ops M] [IsPA M] {σ : Fin 18 → M}

namespace Data

theorem typed (d : Data σ) : sat σ (Top.typedRun a) := by
  simp only [Top.typedRun,a,sat_and,atUn 10,Adjacent.high]
  exact ⟨d.all 3 (by decide),d.all 2 (by decide),d.all 1 (by decide),d.all 0 (by decide)⟩

theorem part (d : Data σ) (p : B.ArithGraph.Scoped 10) :
    sat σ (Top.part a 10 p) ↔ B.Fm.Holds rel d.obj p.body :=
  Semantics.part stage p σ d.obj rfl (fun _ => rfl)

theorem index (d : Data σ) : d.obj 0 = Omega.numeral (height 10 σ) (σ 10) :=
  Subtype.ext d.numeral

theorem bound (d : Data σ) : d.obj 6 = Omega.numeral (height 10 σ) (S (σ 10)) :=
  Subtype.ext d.endAt

theorem base (d : Data σ) : d.obj 8 = Omega.numeral (height 10 σ) (num 0) :=
  Subtype.ext d.zero

theorem successor (d : Data σ) : sat σ (Top.successor a) := by
  apply (d.part (B.ArithGraph.successor 0 6)).mpr
  apply (B.ArithGraph.holds_successor ..).mpr
  change B.IsSucc rel (d.obj 0) (d.obj 6)
  rw [d.index,d.bound]
  exact Omega.step _ _

theorem graph (d : Data σ) : sat σ (Top.sequenceGraph a) := by
  apply (d.part (B.EmbeddingFormula.mapsTo 7 6 1)).mpr
  apply (FiniteGraph.holds_maps ..).mpr
  change FiniteGraph.Maps rel (d.obj 7) (d.obj 6) (d.obj 1)
  rw [d.bound]
  exact maps d.trace d.limit

theorem zeroIndex (d : Data σ) : sat σ (Top.zeroIndex a) := by
  apply (d.part (B.ArithGraph.numeral 0 8)).mpr
  apply (B.ArithGraph.holds_numeral ..).mpr
  change B.IsNum rel 0 (d.obj 8)
  rw [d.base]
  exact Omega.zero _

theorem initialEntry (d : Data σ) : sat σ (Top.initialEntry a) := by
  apply (d.part (B.ArithGraph.entry 7 8 9)).mpr
  apply (B.ArithGraph.holds_entry ..).mpr
  change B.ArithGraph.Entry rel (d.obj 7) (d.obj 8) (d.obj 9)
  rw [d.base]
  exact initial d.trace d.start

/-- Give all slots, including the new index, their actual values. -/
theorem extra (d : Data σ) {x : M} (dx : domain x (height 10 σ)) :
    AllIn 11 (ext x σ) := by
  intro i
  refine Fin.cases ?_ (fun k hk => ?_) i
  · exact fun _ => dx
  · exact d.all k (Nat.lt_of_succ_lt_succ hk)

theorem iteration (d : Data σ)
    (edges : ∀ i, lt i (σ 10) → G.Reads mem (σ 4) (point i) (point (S i))) :
    sat σ (Top.iteration a) := by
  rw [Top.iteration,sat]
  intro x
  rw [sat,atUn 11,a,Adjacent.high,sat]
  intro dx hx
  have all := d.extra (x := x) dx
  let θ : Nat → Obj (height 10 σ) := fun i =>
    ⟨ext x σ (Semantics.index 11 i),all _ (by change 11-1-i < 11; omega)⟩
  have dk : domain (ext x σ 10) (height 11 (ext x σ)) := d.all 9 (by decide)
  have hit : mem x (σ 9) := (Semantics.member (j := 11) stage (ext x σ) 0 10 dk).mp hx
  rw [d.numeral,History.below] at hit
  obtain ⟨i,hi,e⟩ := hit
  apply (Semantics.part stage (B.EmbeddingFormula.iterateAt 7 5 10 (m := 11))
    (ext x σ) θ rfl (fun _ => rfl)).mpr
  exact iterate θ d.trace d.limit hi (Subtype.ext e) (edges i hi)

end Data

def checks : Form 18 :=
  .and (Top.typedRun a) (.and (Top.successor a) (.and (Top.sequenceGraph a)
    (.and (Top.zeroIndex a) (Top.initialEntry a))))

theorem verify {Γ : Context 18} (sel : Proof Γ selector) : Proof Γ checks := by
  apply I.consequence
  intro N _ _ ρ ctx
  have d := read ρ (soundCtx sel ρ ctx)
  simp only [checks,sat_and]
  exact ⟨d.typed,d.successor,d.graph,d.zeroIndex,d.initialEntry⟩

theorem realize {Γ : Context 14} (s : Proof Γ seed) :
    Proof Γ (hide 14 4 checks) :=
  Top.mapHidden 4 (choose s) (verify (.here _ _))

/-- Convenient projections in the original context for T26 and T27. -/
theorem components (Γ : Context 14) :
    let Ξ := selector :: Top.raised Γ 4
    Proof Ξ (Top.typedRun a) ∧ Proof Ξ (Top.successor a) ∧
    Proof Ξ (Top.sequenceGraph a) ∧ Proof Ξ (Top.zeroIndex a) ∧
    Proof Ξ (Top.initialEntry a) := by
  have p := verify (Γ := selector :: Top.raised Γ 4) (.here _ _)
  exact ⟨p.fst,p.snd.fst,p.snd.snd.fst,p.snd.snd.snd.fst,p.snd.snd.snd.snd⟩

#print axioms verify
#print axioms realize
#print axioms Data.iteration
end LTF.H6.Run
