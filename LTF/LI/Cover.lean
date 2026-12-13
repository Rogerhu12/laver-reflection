import LTF.LI.Cut

/-! Exactly when a transitive old cover exists for the fixed edge.
The obstruction concerns positive labels and is independent of inc.
Live is an actual successful outside visit at the specified answer
time, with no change to the trial. -/
namespace LTF.LI
open Laver.Arith LTF.A.Model
open LTF.Endpoint (a q r source)
open LTF.G.UnitPA (first)
open LTF.D.Internal.Supply (hide)
open LTF.L1

set_option maxRecDepth 4096
variable {M : Type} [Ops M]

def Number (x : M) := ∃ n, x = pair (num 0) n
def Numbers (ρ : Fin 8 → M) := ∀ x, O ρ x → Number x
def Image (ρ : Fin 8 → M) := ∃ t, O ρ t ∧ ∀ y, E ρ y t ↔ O ρ y
def ClosedRow (ρ : Fin 8 → M) (t : M) :=
  ∀ v, E ρ v t → ∀ u, E ρ u v → E ρ u t
def Hulls (ρ : Fin 8 → M) := ∀ x, O ρ x → ∃ t, O ρ t ∧ E ρ x t ∧ ClosedRow ρ t

theorem hullsAt (ρ : Fin 8 → M) : sat ρ (Rows.cover a) ↔ Hulls ρ := by
  simp only [Rows.cover,sat,sat_ex,sat_and,atUn 1,atUn 2,atRel 2,atRel 3,
    atRel 4,pop 0,pop 1,pop 2,pop 3,oldAt] <;> rfl

variable [IsPA M]

/-- Take a child with marker d+1 but last field 0. Its own row
includes a label whose last field d puts it outside the proposed hull. -/
theorem notClosed (ρ : Fin 8 → M) (live : Live ρ) (t d : M) (pos : lt (num 0) d)
    (row : ∀ x, E ρ x t ↔ B ρ x d) : ¬ ClosedRow ρ t := by
  intro closed
  obtain ⟨v,hv,child⟩ := recode ρ live (S d)
  let xs := fun _ : Fin 7 => d
  let u := pair (A.Model.pack xs) (num 0)
  have uv := (child u).mpr ((codeBelow ρ xs (num 0) (S d)).mpr (lt_succ_self d))
  have ut := closed v ((row v).mpr (hv d pos)) u uv
  exact lt_irrefl d ((codeBelow ρ xs (num 0) d).mp ((row u).mp ut))

private theorem nonzero (ρ : Fin 8 → M) (x d : M) (b : B ρ x d) (n : ¬ Number x) :
    lt (num 0) d := by
  have y := b
  change sat (ext x (ext d ρ)) (G.UnitPA.Coded.cellBelow (.var 0) (.var 1)) at y
  simp only [G.UnitPA.Coded.cellBelow,sat_ex,sat_and] at y
  obtain ⟨c,v,e,_⟩ := y
  have eq : x = pair c v := e
  apply positiveThreshold ρ b eq
  rintro rfl
  exact n ⟨v,eq⟩

theorem necessary (ρ : Fin 8 → M) (h : Hulls ρ) (x : M) (ox : O ρ x) (n : ¬ Number x) :
    ¬ Live ρ ∧ Image ρ := by
  obtain ⟨t,ot,xt,closed⟩ := h x ox
  obtain ⟨p,hp,_⟩ := (source.old_spec ρ x).mp ox
  rcases shape ρ p hp t with none | ⟨i,_,row⟩ | ⟨d,row,kind⟩
  · exact (none x xt).elim
  · obtain ⟨j,e,_⟩ := (row x).mp xt
    exact (n ⟨j,e⟩).elim
  · have pos := nonzero ρ x d ((row x).mp xt) n
    have no : ¬ Live ρ := fun live => notClosed ρ live t d pos row closed
    refine ⟨no,t,ot,?_⟩
    rcases kind with ⟨e,_⟩|⟨live,_⟩
    · subst d
      exact fun y => (row y).trans (oldMarker ρ p hp y).symm
    · exact (no live).elim

private theorem imageHulls (ρ : Fin 8 → M) (image : Image ρ) (safe : Numbers ρ ∨ ¬ Live ρ) :
    Hulls ρ := by
  obtain ⟨t,ot,row⟩ := image
  obtain ⟨p,hp,_⟩ := (source.old_spec ρ t).mp ot
  intro x ox
  refine ⟨t,ot,(row x).mpr ox,?_⟩
  intro v vt u uv
  apply (row u).mpr
  have ov := (row v).mp vt
  rcases shape ρ p hp v with none | ⟨i,_,nums⟩ | ⟨d,cell,kind⟩
  · exact (none u uv).elim
  · obtain ⟨j,e,_⟩ := (nums u).mp uv
    rw [e]
    exact numeralOld ρ ot j
  · rcases kind with ⟨e,_⟩|⟨live,_⟩
    · subst d
      exact (oldMarker ρ p hp u).mpr ((cell u).mp uv)
    · rcases safe with numbers|no
      · obtain ⟨i,eq⟩ := numbers v ov
        by_cases recV : sat (ext v ρ) q.record
        · have hu : sat (ext u (ext v ρ)) Endpoint.cut := by
            simp only [E,Endpoint.edge,sat_and,sat,sat_lift] at uv
            exact (uv.1 recV).1
          exact (cutAt ρ v recV u).mp hu
        · obtain ⟨j,ej,_⟩ := (numericRow ρ v i recV eq u).mp uv
          rw [ej]
          exact numeralOld ρ ot j
      · exact (no live).elim

/-- A one-entry payload can never be the tail of an eleven-entry
restriction descriptor. This supplies an unreserved numerical row
above any prescribed numeral, including nonstandard indices. -/
private theorem freeNumeral (ρ : Fin 8 → M) (i : M) :
    ¬ sat (ext (pair (num 0) (pair i (num 0))) ρ) q.record := by
  intro h
  change sat _ E.Coded.record at h
  rw [E.Coded.record,sat_sub,sat_sub,sat_sub,E.Coded.onTriple,sat_sub,sat_sub,sat_sub] at h
  simp only [E.Coded.rawRecord,hide,sat_ex,E.Coded.Data.equations,sat_and] at h
  obtain ⟨s,H,n,d,p,x,l,v,_,w⟩ := h
  let tail := pair d (pair x (pair (num 3) (pair (num 4)
    (pair p (pair l (pair (num 1) (pair (num 2) (num 0))))))))
  have eq : pair (num 0) (pair i (num 0)) = pair s (pair H (pair n tail)) := w
  have e := (pair_inj (pair_inj eq).2).2
  have pos := pair_pos n tail
  rw [← e] at pos
  exact lt_irrefl _ pos

private theorem numberHulls (ρ : Fin 8 → M) (numbers : Numbers ρ) : Hulls ρ := by
  by_cases image : Image ρ
  · exact imageHulls ρ image (Or.inl numbers)
  intro x ox
  obtain ⟨p,hp,_⟩ := (source.old_spec ρ x).mp ox
  obtain ⟨i,e⟩ := numbers x ox
  let k := pair i (num 0)
  let t := pair (num 0) k
  have row := numericRow ρ t k (freeNumeral ρ i) rfl
  refine ⟨t,numeralOld ρ ox k,(row x).mpr ⟨i,e,fst_lt_pair i (num 0)⟩,?_⟩
  intro v vt u uv
  obtain ⟨j,ej,ltj⟩ := (row v).mp vt
  have ov : O ρ v := by rw [ej]; exact numeralOld ρ ox j
  by_cases recV : sat (ext v ρ) q.record
  · have full : ∀ y, E ρ y v ↔ O ρ y := by
      simp only [E,Endpoint.edge,sat_and,sat,sat_lift,cutAt ρ v recV] at uv ⊢
      exact fun y => ⟨fun h => (h.1 recV).1,
        fun h => ⟨fun _ => ⟨h,(uv.1 recV).2⟩,fun no => (no recV).elim⟩⟩
    exact (image ⟨v,ov,full⟩).elim
  · obtain ⟨b,eb,hb⟩ := (numericRow ρ v j recV ej u).mp uv
    exact (row u).mpr ⟨b,eb,lt_trans hb ltj⟩

theorem criterion (ρ : Fin 8 → M) : Hulls ρ ↔ Numbers ρ ∨ (¬ Live ρ ∧ Image ρ) := by
  constructor
  · intro hulls
    by_cases no : ¬ Live ρ ∧ Image ρ
    · exact Or.inr no
    · exact Or.inl fun x ox => Classical.byContradiction fun n => no (necessary ρ hulls x ox n)
  · rintro (num|⟨no,img⟩)
    · exact numberHulls ρ num
    · exact imageHulls ρ img (Or.inr no)

end LTF.LI
