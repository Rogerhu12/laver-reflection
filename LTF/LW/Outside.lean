import LTF.LW.Visit

/-! Analysis of an edge whose second argument is not the E descriptor.
The alternative reader of G cannot fire there, because it reconstructs
that very descriptor from the eight entries of the same trial. -/
namespace LTF.LW
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint (q source edge available found permitted)
open LTF.G.UnitPA (numeric positive numeric_spec positive_spec not_numeric Data)
open LTF.G.UnitPA.Coded (visit reading truthTag number_below)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] {ρ : Fin 8 → M} {x y z : M}

def Elt (ρ : Fin 8 → M) (y z : M) := sat (ext y (ext z ρ)) edge
def RecAt (ρ : Fin 8 → M) (z : M) := sat (ext z ρ) q.record
def NumAt (ρ : Fin 8 → M) (y z : M) := sat (ext y (ext z ρ)) numeric
def Below (ρ : Fin 8 → M) (y p : M) := sat (ext y (ext p ρ)) source.below

theorem ofRecord (h : Elt ρ y z) (r : RecAt ρ z) : sat ρ available := by
  unfold Elt at h
  rw [edge,sat_and] at h
  have g := ((sat_and ..).mp (h.1 ((sat_lift ..).mpr r))).2
  rw [sat_lift,found,sat_ex] at g
  obtain ⟨k,hk⟩ := g
  exact (sat_ex ρ permitted).mpr ⟨k,(I.sat_skip ..).mp ((sat_and ..).mp hk).1⟩

theorem exceptRecord (r : ¬ RecAt ρ z) :
    Elt ρ y z ↔ sat (ext y (ext z ρ)) source.edge := by
  have no : ¬ sat (ext y (ext z ρ)) q.record.lift := fun h => r ((sat_lift ..).mp h)
  rw [Elt,edge,sat_and]
  exact ⟨fun h => h.2 no,fun h => ⟨fun a => (no a).elim,fun _ => h⟩⟩

def inputs (ρ : Fin 8 → M) (y z : M) :=
  ext y (ext (val ρ Data.zero) (ext (val ρ source.start) (ext z ρ)))

def atRead (ρ : Fin 8 → M) (y z : M) :=
  ext (val (inputs ρ y z) source.query.answer) (inputs ρ y z)

private theorem readForces (h : sat (atRead ρ y z) E.Coded.readAt) : RecAt ρ z := by
  simp only [E.Coded.readAt,E.Coded.usingZ,E.Coded.lookup,hide,sat_ex,sat_and] at h
  obtain ⟨s,H,t,b,p,X,l,v,h₁,h₂,_⟩ := h
  change sat (ext z ρ) E.Coded.record
  rw [E.Coded.record,sat_sub,sat_sub,sat_sub,E.Coded.onTriple,sat_sub,sat_sub,sat_sub]
  simp only [E.Coded.rawRecord,hide,E.Coded.Data.equations,sat_ex,sat_and]
  exact ⟨s,H,t,b,p,X,l,v,h₁,h₂⟩

private theorem splitRead (r : ¬ RecAt ρ z) (n : ¬ NumAt ρ y z) :
    Elt ρ y z ↔ sat (ext y (ext z ρ)) source.range ∧ sat (atRead ρ y z) source.visit := by
  rw [exceptRecord r,Data.edge,sat,sat,source.apply_args]
  refine Iff.trans (b := sat (inputs ρ y z) source.query.read)
    ⟨fun h => h n,fun h _ => h⟩ ?_
  rw [I.Query.read,sat_inst]
  change sat _ (.and source.query.inRange.lift source.visit) ↔ _
  rw [sat_and,sat_lift]
  refine and_congr ?_ Iff.rfl
  change sat (inputs ρ y z) (.and (.eq (.var 1) Data.zero.lift.lift.lift.lift)
    (F.Internal.skip (F.Internal.skip source.range))) ↔ _
  unfold inputs
  rw [sat_and,sat,val_lift,val_lift,val_lift,val_lift,I.sat_skip,I.sat_skip]
  exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

theorem readOutside (r : ¬ RecAt ρ z) (n : ¬ NumAt ρ y z) (e : Elt ρ y z) :
    (∃ p, sat (ext p (ext z ρ)) positive ∧ Below ρ y p) ∧ sat (atRead ρ y z) visit := by
  obtain ⟨range,seen⟩ := (splitRead r n).mp e
  refine ⟨(source.range_spec ..).mp range,?_⟩
  change sat _ (reading E.Coded.readAt) at seen
  rw [reading,sat_and] at seen
  exact seen.1 (Classical.byContradiction fun ht => r (readForces (seen.2 ht)))

theorem writeOutside [IsPA M] {p : M} (r : ¬ RecAt ρ z)
    (tag : sat (ext z ρ) truthTag) (pos : sat (ext p (ext z ρ)) positive)
    (v : sat (atRead ρ y z) visit) (b : Below ρ y p) : Elt ρ y z := by
  have n := not_numeric ρ p y z pos
  refine (splitRead r n).mpr ⟨(source.range_spec ..).mpr ⟨p,pos,b⟩,?_⟩
  have t : sat (atRead ρ y z) truthTag.lift.lift.lift.lift := by
    unfold atRead inputs
    rw [sat_lift,sat_lift,sat_lift,sat_lift]
    exact tag
  change sat _ (reading E.Coded.readAt)
  rw [reading,sat_and]
  exact ⟨fun _ => v,fun h => (h t).elim⟩

theorem addressTag {c u v p : M} (e : z = address c (ρ 3) u v p) :
    sat (ext z ρ) truthTag := by
  rw [truthTag,sat_ex]
  exact ⟨c,(sat_ex ..).mpr ⟨pair (ρ 3) (pair u (pair v p)),e⟩⟩

variable [IsPA M]

private theorem firstField {c b : M} (r : RecAt ρ (pair c b)) : lt c (ρ 3) := by
  change sat (ext (pair c b) ρ) E.Coded.record at r
  rw [E.Coded.record,sat_sub,sat_sub,sat_sub,E.Coded.onTriple,sat_sub,sat_sub,sat_sub] at r
  simp only [E.Coded.rawRecord,hide,E.Coded.Data.equations,sat_ex,sat_and] at r
  obtain ⟨s,H,t,B,P,X,l,v,trial,recEq⟩ := r
  have code : ρ 3 = pair s (pair H (pair t (pair B (pair P (pair X
      (pair l (pair v (num 0)))))))) := trial
  have eq : pair c b = pair s (pair H (pair t (pair B (pair X (pair (num 3)
      (pair (num 4) (pair P (pair l (pair (num 1) (pair (num 2) (num 0))))))))))) := recEq
  rw [(pair_inj eq).1,code]
  exact fst_lt_pair _ _

/-- A tagged visit gives a raw row at every marker. Make its seventh
entry zero so that the new row itself lies below every positive marker.
The final tail keeps the cell strictly above the trial code. -/
theorem rowFor (h : sat (atRead ρ y z) visit) (p : M) :
    ∃ w, (∀ r, lt (num 0) r → Below ρ w r) ∧ (∀ x, Elt ρ x w ↔ Below ρ x p) := by
  obtain ⟨c,l,u,v,P,_,_,move⟩ := visitData _ h
  let zero : M := num 0
  let rest := pair zero (pair zero (pair zero (pair zero (pair zero (ρ 3)))))
  let d := pair p (pair l rest)
  let tail := pair zero (pair (ρ 3) (pair u (pair v P)))
  let w := address d (ρ 3) u v P
  have grow (a b : M) (bigger : lt (ρ 3) b) : lt (ρ 3) (pair a b) :=
    lt_trans bigger (snd_lt_pair _ _)
  have large : lt (ρ 3) d := grow p _ (grow l _ (grow zero _ (grow zero _
    (grow zero _ (grow zero _ (snd_lt_pair zero (ρ 3)))))))
  have away : ¬ RecAt ρ w :=
    fun hw => lt_asymm large (firstField (c := d) (b := tail) hw)
  have pos : sat (ext p (ext w ρ)) positive :=
    (positive_spec ..).mpr ⟨pair l rest,tail,rfl⟩
  have got : Gets d (num 1) l := by
    rw [numeral 0]
    exact gets_next p (gets_first l rest)
  have last : Gets d (num 6) zero := by
    rw [numeral 5,numeral 4,numeral 3,numeral 2,numeral 1,numeral 0]
    exact gets_next p (gets_next l (gets_next zero (gets_next zero (gets_next zero
      (gets_next zero (gets_first zero (ρ 3)))))))
  refine ⟨w,?_,fun x => ⟨?_,?_⟩⟩
  · intro r hr
    exact (G.UnitPA.Coded.sat_cell (ext w (ext r ρ)) (.var 0) (.var 1) d tail rfl).mpr
      (fun _ => ⟨zero,last,hr⟩)
  · intro e
    obtain ⟨⟨t,pt,b⟩,_⟩ := readOutside away (not_numeric ρ p x w pos) e
    rwa [G.UnitPA.positive_unique ρ p t w pos pt]
  · exact writeOutside away (addressTag (c := d) (u := u) (v := v) (p := P) rfl)
      pos (move d got (atRead ρ x w) rfl rfl rfl)

end LTF.LW
