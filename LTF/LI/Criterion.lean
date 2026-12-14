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

/-- The first path marker is strictly positive. The orbit index is
still m+2, and there is no record or window premise here. -/
def positivePath : Form 8 :=
  .ex (.and (G.UnitPA.first source.path) (.lt (.num 0) (.var 0)))

theorem markerAt [IsPA M] (ρ : Fin 8 → M) : Numbers ρ ↔ ¬ sat ρ positivePath := by
  rw [positivePath,sat_ex]
  constructor
  · rintro numbers ⟨p,h⟩
    obtain ⟨hp,pos⟩ := (sat_and ..).mp h
    let xs := fun _ : Fin 7 => (num 0 : M)
    let x := pair (A.Model.pack xs) (num 0)
    have old : O ρ x := (oldMarker ρ p hp x).mpr ((codeBelow ρ xs (num 0) p).mpr pos)
    obtain ⟨j,eq⟩ := numbers x old
    change pair (A.Model.pack xs) (num 0) = pair (num 0) j at eq
    have nz : lt (num 0) (A.Model.pack xs) :=
      pair_pos (xs 0) (A.Model.pack (fun i : Fin 6 => xs i.succ))
    rw [(pair_inj eq).1] at nz
    exact lt_irrefl _ nz
  · intro absence x ox
    obtain ⟨p,hp,b⟩ := (source.old_spec ρ x).mp ox
    change B ρ x p at b
    have decomp := b
    change sat (ext x (ext p ρ)) (G.UnitPA.Coded.cellBelow (.var 0) (.var 1)) at decomp
    simp only [G.UnitPA.Coded.cellBelow,sat_ex,sat_and] at decomp
    obtain ⟨c,v,e,_⟩ := decomp
    have eq : x = pair c v := e
    by_cases zero : c = num 0
    · subst c
      exact ⟨v,eq⟩
    · exact (absence ⟨p,(sat_and ..).mpr ⟨hp,positiveThreshold ρ b eq zero⟩⟩).elim

/-- For any actual outside visit, the literal R03 is equivalent to
absence of a positive marker. Both directions work before selection
and qualification, even with nonstandard labels and answer times. -/
theorem coverOnVisit (Γ : Context 8) :
    Proof Γ (.imp outsideVisit (.iff (Rows.cover a) (.neg positivePath))) := by
  apply I.consequence
  intro K _ _ ρ _ h
  rw [sat_iff,hullsAt,criterion]
  change _ ↔ ¬ sat ρ positivePath
  rw [← markerAt]
  exact ⟨fun v => v.elim id (fun no => (no.1 ((liveAt ρ).mp h)).elim),Or.inl⟩

/-- If every first path is absent or at zero, the numerical construction
of the hull is unconditional. In particular it needs no order witness. -/
theorem coverWithoutMarker (Γ : Context 8) :
    Proof Γ (.imp (.neg positivePath) (Rows.cover a)) := by
  apply I.consequence
  intro K _ _ ρ _ no
  exact (hullsAt ρ).mpr ((criterion ρ).mpr (Or.inl ((markerAt ρ).mpr no)))

#print axioms coverTest
#print axioms coverOnVisit
#print axioms coverWithoutMarker
end LTF.LI
