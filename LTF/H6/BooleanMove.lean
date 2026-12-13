import LTF.H6.GraphOrder
import LTF.H6.FreeConservative

/-!
The lifting graph preserves and reflects both signs of every internally
Boolean formula. The induction is inside the given PA model. Its only
syntactic parameter is a formation table, which need not be standard.
-/
namespace LTF.H6.Free
open Laver.Arith LTF.A.Model
open Tower (names)
open Choice (chart)
open Diagonal (Lookup)
open BoolSigns (Boolean Realizes decideBoolean eqRealized memRealized)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

def moveSignsF (w : Form 4) (h c e v : Term n) : Form n :=
  .and (.iff (positiveF w h c e) (positiveF w (Laver.Arith.next h) c v))
    (.iff (negF w h c e) (negF w (Laver.Arith.next h) c v))

theorem sat_moveSigns (ρ : Fin n → M) (w : Form 4) (h c e v : Term n) :
    sat ρ (moveSignsF w h c e v) ↔
      (Positive (names (val ρ h)) (chart w) (val ρ c) (val ρ e) ↔
        Positive (names (S (val ρ h))) (chart w) (val ρ c) (val ρ v)) ∧
      (Negative (names (val ρ h)) (chart w) (val ρ c) (val ρ e) ↔
        Negative (names (S (val ρ h))) (chart w) (val ρ c) (val ρ v)) := by
  simp only [moveSignsF,sat_and,sat_iff,sat_positive,sat_neg]
  <;> rfl

private def Moves (w : Form 4) (h e v c : M) :=
  (Positive (names h) (chart w) c e ↔ Positive (names (S h)) (chart w) c v) ∧
  (Negative (names h) (chart w) c e ↔ Negative (names (S h)) (chart w) c v)

private theorem moveDef (w : Form 4) (h e v : M) : Definable (Moves w h e v) := by
  let p : Form 4 := moveSignsF w (.var 1) (.var 0) (.var 2) (.var 3)
  let σ := ext h (ext e (ext v Fin.elim0))
  have hp (c : M) : sat (ext c σ) p ↔ Moves w h e v c := by
    unfold p
    rw [sat_moveSigns]
    rfl
  have eq : Moves w h e v = (fun c => sat (ext c σ) p) :=
    funext (fun c => propext (hp c).symm)
  rw [eq]
  apply Cutoff.dp_sat (n := 1) p (fun r => ext (r 0) σ)
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact dt_var 0
  · exact dt_const (σ k)

private theorem moveRealized {w : Form 4} {h e v c : M} {P Q : Prop}
    (a : Realizes (names h) (chart w) e c P)
    (b : Realizes (names (S h)) (chart w) v c Q) (r : P ↔ Q) :
    Moves w h e v c :=
  ⟨(realized a).1.trans (r.trans (realized b).1.symm),
    (realized a).2.trans ((not_congr r).trans (realized b).2.symm)⟩

/-- The induction hypothesis aligns the truth values of the two
independently constructed diagrams. The diagrams may be different. -/
private theorem shareRealization {w : Form 4} {h e v c : M}
    (m : Moves w h e v c) (b : Boolean c) :
    ∃ P, Realizes (names h) (chart w) e c P ∧ Realizes (names (S h)) (chart w) v c P := by
  obtain ⟨P,a⟩ := (decideBoolean w h e c b).realized
  obtain ⟨Q,d⟩ := (decideBoolean w (S h) v c b).realized
  have eq : P ↔ Q := (realized a).1.symm.trans (m.1.trans (realized d).1)
  refine ⟨P,a,?_⟩
  rw [propext eq]
  exact d

theorem moveBoolean (w : Form 4) {h c e v : M}
    (f : ∀ i x y, Lookup e i x → Lookup v i y → G.Reads Names.mem (Names.graph h) x y)
    (b : Boolean c) :
    (Positive (names h) (chart w) c e ↔ Positive (names (S h)) (chart w) c v) ∧
    (Negative (names h) (chart w) c e ↔ Negative (names (S h)) (chart w) c v) := by
  obtain ⟨t,seen,closed⟩ := b
  have dp : Definable (fun z => bit t z → Moves w h e v z) := by
    unfold Definable
    apply dp_imp
    · apply dp_bit <;> definable
    · exact moveDef w h e v
  suffices bit t c → Moves w h e v c from this seen
  apply strong_induction_on c dp
  intro z ih hz
  obtain ⟨i,j,step⟩ := closed z hz
  obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
  obtain ⟨y,hy⟩ := Diagonal.existsLookup e j
  obtain ⟨x',hx'⟩ := Diagonal.existsLookup v i
  obtain ⟨y',hy'⟩ := Diagonal.existsLookup v j
  have fx := f i x x' hx hx'
  have fy := f j y y' hy hy'
  rcases step with rfl|rfl|⟨rfl,hi⟩|⟨rfl,hi,hj⟩
  · exact moveRealized (eqRealized hx hy) (eqRealized hx' hy') (Names.graph_equality fx fy)
  · exact moveRealized (memRealized hx hy) (memRealized hx' hy') (Names.graph_mem fx fy)
  · obtain ⟨P,a,d⟩ := shareRealization (ih i (Choice.negSmall i) hi) ⟨t,hi,closed⟩
    exact moveRealized a.neg d.neg Iff.rfl
  · obtain ⟨P,a,d⟩ := shareRealization (ih i (Choice.leftSmall 3 i j) hi) ⟨t,hi,closed⟩
    obtain ⟨Q,b,g⟩ := shareRealization (ih j (Choice.rightSmall 3 i j) hj) ⟨t,hj,closed⟩
    exact moveRealized (a.imp b) (d.imp g) Iff.rfl

#print axioms sat_moveSigns
#print axioms moveBoolean
end LTF.H6.Free
