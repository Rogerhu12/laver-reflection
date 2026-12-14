import LTF.TOP2.TagCoordinates
import LTF.G.UnitRaw

/-!
# A recorded output cell is outside the old copy

The complete history checks an orbit for each coordinate. Its first
one gives a path for the actual trial, and its last output is strictly
larger. Consequently the last output cannot lie below the least path
value. This argument does not apply to an isolated visit.
-/
namespace LTF.TOP2.TagRecord
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (first_spec)
open LTF.G.UnitPA.Coded (data tests path history truthTag parameters sat_read sat_cell)
open LTF.D.Internal.Supply (trial5 slots hide)
open LTF.E.Coded.PAQuery (input openTrial8 table_of_check row_bound sat_below)
open LTF.TOP2.TagCoordinates (Orbit orbitAt coordAt leftEnds ordered)

variable {M : Type} [Ops M] [IsPA M]

omit [IsPA M] in
private theorem consTest {n : Nat} (σ : Fin n → M) (p : Form n) (ps : List (Form n)) :
    sat σ (tests (p :: ps)) ↔ sat σ p ∧ sat σ (tests ps) :=
  sat_and σ p (tests ps)

private def Output (r j d : M) :=
  ∃ s A P c, Gets r (num 0) s ∧ Gets r (num 2) A ∧
    Gets r (num 4) P ∧ Gets r (num 6) c ∧
    ∀ i, lt i (num 7) → ∃ x y, Gets c i x ∧ Gets d i y ∧ Orbit s A P j x y

private theorem readHistory (ρ : Fin 8 → M) (z : M) (h : sat (ext z ρ) history) :
    ∃ d body, z = pair d body ∧ Output (ρ 3) (add (ρ 0) (num 2)) d := by
  simp only [history,hide,sat_ex,consTest] at h
  obtain ⟨s,H,A,B,P,X,O,V,c,d,params,left,_,_,moves,_,_,eq,_⟩ := h
  simp only [parameters,consTest,sat_read] at params
  rw [sat_read] at left
  simp only [sat_below,coordAt] at moves
  exact ⟨d,pair (num 0) (pair (ρ 3) (pair O (pair V P))),eq,
    s,A,P,c,params.1,params.2.2.1,params.2.2.2.2.1,left,moves⟩

private theorem pathOf (ρ : Fin 8 → M) {s A P c x y : M}
    (hs : Gets (ρ 3) (num 0) s) (hA : Gets (ρ 3) (num 2) A)
    (hP : Gets (ρ 3) (num 4) P) (hc : Gets (ρ 3) (num 6) c)
    (hx : Gets c (num 0) x) (move : Orbit s A P (add (ρ 0) (num 2)) x y) :
    sat (ext y ρ) path := by
  simp only [path,hide,sat_ex,consTest,sat_read,orbitAt]
  exact ⟨s,A,P,c,x,hs,hA,hP,hc,hx,move,Eq.refl _⟩

private theorem fields (d : E.Coded.Data M) :
    Gets (E.Coded.PAQuery.pack d) (num 0) d.s ∧
    Gets (E.Coded.PAQuery.pack d) (num 2) d.M ∧
    Gets (E.Coded.PAQuery.pack d) (num 4) d.P ∧
    Gets (E.Coded.PAQuery.pack d) (num 6) d.left := by
  let c : Fin 8 → M := ext d.s (ext d.H (ext d.M (ext d.B (ext d.P (ext d.X
    (ext d.left (fun _ : Fin 1 => d.right)))))))
  exact ⟨gets_pack c 0,gets_pack c 2,gets_pack c 4,gets_pack c 6⟩

/-- Only the input cell and the table packaged in slot 3 are used. -/
theorem history_fields (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (z : M) (h : sat (ext z ρ) history) :
    ∃ d body a b, z = pair d body ∧ Gets d (num 0) a ∧ Gets d (num 6) b ∧
      sat (ext a ρ) path ∧ lt a b := by
  obtain ⟨σ,ok,trial,_⟩ := openTrial8 ρ tr
  obtain ⟨d,body,eq,s,A,P,c,hs,hA,hP,hc,moves⟩ := readHistory ρ z h
  obtain ⟨x,a,hx,ha,lo⟩ := moves (num 0) (num_lt.mpr (by decide))
  obtain ⟨y,b,hy,hb,hi⟩ := moves (num 6) (num_lt.mpr (by decide))
  have live := pathOf ρ hs hA hP hc hx lo
  rw [trial] at hs hA hP hc
  obtain ⟨us,uA,uP,uc⟩ := fields (input σ)
  rw [gets_unique hs us,gets_unique hA uA,gets_unique hP uP] at lo hi
  rw [gets_unique hc uc] at hx hy
  obtain ⟨v,w,hv,hw,gap⟩ := leftEnds σ ok
  have xy : lt x y := by
    rw [gets_unique hx hv,gets_unique hy hw]
    exact gap
  let L := (table_of_check σ slots ok).table.laws
  exact ⟨d,body,a,b,eq,ha,hb,live,ordered L (row_bound σ slots ok) lo hi xy⟩

theorem history_fresh (f : Form 10) (o : Form 13)
    (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (z : M) (h : sat (ext z ρ) history) : ¬ sat (ext z ρ) (data f o).old := by
  intro old
  obtain ⟨d,body,a,b,eq,ha,hb,live,gap⟩ := history_fields ρ tr z h
  obtain ⟨p,hp,below⟩ := ((data f o).old_spec ρ z).mp old
  have nz : d ≠ num 0 := by
    intro zero
    obtain ⟨t,ht,_⟩ := ha
    rw [zero] at ht
    exact not_lt_zero _ ht
  obtain ⟨v,hv,small⟩ := (sat_cell (ext z (ext p ρ)) (.var 0) (.var 1)
    d body eq).mp below nz
  have low : lt b p := by
    rw [gets_unique hb hv]
    exact small
  exact ((first_spec path ρ p).mp hp).2 a (lt_trans gap low) live

theorem record_fresh (f : Form 10) (o : Form 13)
    (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (z : M) (hz : sat (ext z ρ) (data f o).record) : ¬ sat (ext z ρ) (data f o).old := by
  have h := (((data f o).record_spec ρ z).mp hz).1
  exact history_fresh f o ρ tr z (((sat_and (ext z ρ) truthTag history).mp h).2)

#print axioms history_fields
#print axioms history_fresh
#print axioms record_fresh
end LTF.TOP2.TagRecord
