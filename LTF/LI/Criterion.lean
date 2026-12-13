import LTF.LI.Cover

/-! Express the coverage test itself in PA. The label argument of
the active test is immaterial by LT3.visitChange. Select zero there
while keeping the original start and answer times. -/
namespace LTF.LI
open Laver.Arith LTF.A.Model
open LTF.Endpoint (q a source)
open LTF.L1

set_option maxRecDepth 4096

def onlyNumbers : Form 8 :=
  .all (.imp (Rows.old a) (.ex (.eq (.var 1) (G.UnitPA.beta (.var 0)))))

def outsideVisit : Form 8 :=
  let args : Laver.Arith.Sub 12 9 := Fin.cases (.num 0)
    (Fin.cases G.UnitPA.Data.zero.lift (Fin.cases source.start.lift (fun i => .var i)))
  .ex (.and (.neg q.record) ((source.visit.inst source.query.answer).sub args))

def oldImage : Form 8 := .ex (.and (Rows.old a) Endpoint.row)

def test : Form 8 := .imp (.neg onlyNumbers) (.and (.neg outsideVisit) oldImage)

variable {M : Type} [Ops M]

private theorem numsAt (ρ : Fin 8 → M) : sat ρ onlyNumbers ↔ Numbers ρ := by
  simp only [onlyNumbers,sat,sat_ex,oldAt] <;> rfl

private theorem liveAt (ρ : Fin 8 → M) : sat ρ outsideVisit ↔ Live ρ := by
  rw [outsideVisit,sat_ex]
  apply exists_congr
  intro z
  rw [sat_and,sat_sub,sat_inst]
  apply and_congr Iff.rfl
  let v (σ : Fin 12 → M) := sat (ext (val σ source.query.answer) σ) source.visit
  apply Iff.of_eq
  apply congrArg v
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · change val (ext z ρ) G.UnitPA.Data.zero.lift = val ρ G.UnitPA.Data.zero
    rw [val_lift]
  refine Fin.cases ?_ (fun m => ?_) k
  · change val (ext z ρ) source.start.lift = val ρ source.start
    rw [val_lift]
  · rfl

private theorem imageAt (ρ : Fin 8 → M) : sat ρ oldImage ↔ Image ρ := by
  rw [oldImage,sat_ex]
  apply exists_congr
  intro t
  rw [sat_and,oldAt]
  apply and_congr Iff.rfl
  have e : Endpoint.Raw.two = Rows.rel := rfl
  simp only [Endpoint.row,e,sat,sat_iff,sat_ex,atRel 2,atRel 3,pop 0,pop 1,pop 2]
  apply forall_congr'
  intro y
  apply iff_congr Iff.rfl
  rw [← oldAt]
  simp only [Rows.old,sat_ex,atRel 2,pop 0,pop 1] <;> rfl

theorem coverTest (Γ : Context 8) : Proof Γ (.iff (Rows.cover a) test) := by
  apply I.consequence
  intro K _ _ ρ _
  rw [sat_iff,hullsAt,criterion]
  simp only [test,sat,sat_and,numsAt,liveAt,imageAt]
  constructor
  · rintro (h|h) no
    · exact (no h).elim
    · exact h
  · intro h
    by_cases n : Numbers ρ
    · exact Or.inl n
    · exact Or.inr (h n)

#print axioms coverTest
end LTF.LI
