import LTF.TOP2.TagCoordinates
import LTF.G.CodedUnit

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

private theorem checkedBase (σ : Fin 33 → M) (ok : sat σ slots.checked) :
    lt (num 0) (val σ slots.w.left.p) ∧
      E.Coded.PAQuery.Act (input σ).s (input σ).M (input σ).P (num 0) (num 0) := by
  have res := ((sat_and ..).mp ok).2
  simp only [D.Internal.Window.result,D.Internal.Window.cells,D.Internal.Window.sends,
    sat_and] at res
  have lower : lt (val σ slots.w.base) (val σ slots.w.left.p) :=
    ((sat_and ..).mp res.2.1.1).1
  have fixed := (E.Coded.PAQuery.sat_fixes σ slots.w.s slots.w.M slots.w.P
    (Laver.Arith.next slots.w.base)).mp res.2.2.1.2.1
  exact ⟨lt_of_le_of_lt (zero_le _) lower,fixed (num 0) (zero_lt_succ (val σ slots.w.base))⟩

private theorem zeroRun {s A P : M} (j : M)
    (fixed : E.Coded.PAQuery.Act s A P (num 0) (num 0)) :
    Orbit s A P j (num 0) (num 0) := by
  have d (i : M) : E.Coded.PAQuery.Digit s (num 0) i (num 0) := by
    refine ⟨fixed.1,num 0,zero_lt_succ _,num 0,pow_pos fixed.1 i,?_⟩
    simp only [mul_zero,add_zero]
  exact ⟨num 0,d _,d _,fun _ _ => ⟨num 0,num 0,d _,d _,fixed⟩⟩

/-- Positivity at any path value uses only the checked trial, even
when no additional assumptions from a selected line are available. -/
theorem pathPositive (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (p : M) (hp : sat (ext p ρ) path) : lt (num 0) p := by
  obtain ⟨σ,ok,trial,_⟩ := openTrial8 ρ tr
  simp only [path,hide,sat_ex,consTest,sat_read,orbitAt] at hp
  obtain ⟨s,A,P,c,x,hs,hA,hP,hc,hx,h,_⟩ := hp
  have clean : Gets (ρ 3) (num 0) s ∧ Gets (ρ 3) (num 2) A ∧
      Gets (ρ 3) (num 4) P ∧ Gets (ρ 3) (num 6) c := ⟨hs,hA,hP,hc⟩
  rw [trial] at clean
  obtain ⟨us,uA,uP,uc⟩ := fields (input σ)
  have moved : Orbit s A P (add (ρ 0) (num 2)) x p := h
  have read : Gets c (num 0) x := hx
  rw [gets_unique clean.1 us,gets_unique clean.2.1 uA,
    gets_unique clean.2.2.1 uP] at moved
  rw [gets_unique clean.2.2.2 uc] at read
  let b := slots.w.left
  let t := D.Internal.consT b.a (D.Internal.consT b.b (D.Internal.consT b.c
    (D.Internal.consT b.d (D.Internal.consT b.e (D.Internal.consT b.f (.num 0))))))
  have left : Gets (input σ).left (num 0) (val σ b.p) :=
    gets_first (val σ b.p) (val σ t)
  obtain ⟨gap,fixed⟩ := checkedBase σ ok
  have pos : lt (num 0) x := by
    rw [gets_unique read left]
    exact gap
  let L := (table_of_check σ slots ok).table.laws
  exact ordered L (row_bound σ slots ok) (zeroRun _ fixed) moved pos

theorem marker (f : Form 10) (o : Form 13)
    (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (law : sat ρ (G.UnitPA.Coded.q f o).law) :
    ∃ p, sat (ext p ρ) (G.UnitPA.first path) ∧ lt (num 0) p := by
  obtain ⟨z,hz,_⟩ := (data f o).same_record ρ law
  obtain ⟨_,p,hp,_⟩ := ((data f o).record_spec ρ z).mp hz
  exact ⟨p,hp,pathPositive ρ tr p (((first_spec path ρ p).mp hp).1)⟩

/-- The PA premise for the intersection law at the original eight slots. -/
theorem selectedMarker (rd : I.Lines.Reading) (f : Form 10) (o : Form 13) :
    Proof (rd.qualified (G.UnitPA.Coded.q f o))
      (.ex (.and (G.UnitPA.first path) (.lt (.num 0) (.var 0)))) := by
  apply I.consequence
  intro N _ _ ρ ctx
  have sel : SatCtx ρ rd.selected := fun _ h => ctx _ (.tail _ h)
  have tr := soundCtx (G.UnitPA.Coded.selected_trial rd) ρ sel
  obtain ⟨p,hp,pos⟩ := marker f o ρ tr (ctx _ (.head _))
  exact (sat_ex ..).mpr ⟨p,(sat_and ..).mpr ⟨hp,pos⟩⟩

#print axioms pathPositive
#print axioms marker
#print axioms selectedMarker
#print axioms history_fields
#print axioms history_fresh
#print axioms record_fresh
end LTF.TOP2.TagRecord
