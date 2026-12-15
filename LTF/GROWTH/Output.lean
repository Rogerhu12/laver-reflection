import LTF.GROWTH.Determinism

/-! The verifier bounds its output using the original history. This is
a PA theorem, with no use of LT. The two runs in the functionality
statement use independent history codes. -/
namespace LTF.GROWTH.Execution
open Laver.Arith (Form PA)
open LTF.A.Model
open Machine (verifier)
variable {M : Type} [Ops M] [IsPA M]

def raw : Form 3 := .ex verifier.toForm
def packed : Form 3 := (Record.body verifier).toForm

def sameRecord : Form 0 := .all (.all (.all (.iff raw packed)))
def sameTotality : Form 0 :=
  .all (.iff (.all (.ex raw)) (.all (.ex packed)))

theorem pack_iff (e x c : M) :
    sat (ext c (ext x (ext e Fin.elim0))) raw ↔
    sat (ext c (ext x (ext e Fin.elim0))) packed := by
  rw [raw,sat_ex]
  refine Iff.trans ?_ (Record.output verifier e x c).symm
  apply exists_congr
  intro z
  exact ⟨fun h => ⟨output_lt ((checked e x c z).mp h),h⟩,And.right⟩

theorem normal : PA sameRecord := by
  apply completeness
  intro A _ _ e x c
  exact (sat_iff ..).mpr (pack_iff e x c)

theorem total : PA sameTotality := by
  apply completeness
  intro A _ _ e
  apply (sat_iff ..).mpr
  rw [sat,sat]
  apply forall_congr'
  intro x
  rw [sat_ex,sat_ex]
  exact exists_congr (pack_iff e x)

/-- Extend the environment e,x,c,z by a new history d and output w.
Slot 0 names w and slot 2 still names z. -/
def again : Laver.Arith.Sub 4 6 := Fin.cases (.var 0)
  (Fin.cases (.var 1) (Fin.cases (.var 4) (fun _ => .var 5)))

def functional : Form 0 :=
  .all (.all (.all (.all (.imp verifier.toForm
    (.all (.all (.imp (verifier.toForm.sub again) (.eq (.var 2) (.var 0)))))))))

omit [IsPA M] in
private theorem againAt (e x c z d w : M) :
    sat (ext w (ext d (ext z (ext c (ext x (ext e Fin.elim0))))))
      (verifier.toForm.sub again) ↔ Run e x d w := by
  let ρ := ext w (ext d (ext z (ext c (ext x (ext e Fin.elim0)))))
  have env : (fun i => val ρ (again i)) = ext w (ext d (ext x (ext e Fin.elim0))) := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  change sat ρ (verifier.toForm.sub again) ↔ _
  rw [sat_sub,env]
  exact checked ..

theorem unique : PA functional := by
  apply completeness
  intro A _ _ e x c z first d w second
  exact deterministic ((checked e x c z).mp first) ((againAt e x c z d w).mp second)

#print axioms normal
#print axioms total
#print axioms unique
end LTF.GROWTH.Execution
