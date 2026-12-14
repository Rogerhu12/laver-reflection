import LTF.LD.Visit
import LTF.Endpoint.Fixed

/-! Adapted from LT3/Zero on integration/LT3, revision 9a6d1a9.
Kept local until both branches share this dependency.
 Incidence in the fixed upper world. The answer in the constant
branch is independent of its input label. The alternative branch
requires the very record excluded by the outside clause. -/
namespace LTF.LD.Root
open Laver.Arith LTF.A.Model
open LTF.Endpoint (q source edge cut found)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (number_below truthTag visit reading)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

def bottom : M := pair (num 0) (num 0)

private theorem readRecord (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) E.Coded.readAt) :
    sat (ext z ρ) q.record := by
  change sat _ E.Coded.record
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub]
  simp only [E.Coded.readAt, E.Coded.usingZ, E.Coded.lookup,
    E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at h ⊢
  obtain ⟨s,H,N,B,P,X,L,R,trial,desc,_⟩ := h
  exact ⟨s,H,N,B,P,X,L,R,trial,desc⟩

private theorem otherInput (ρ : Fin 8 → M) (z k x y t : M)
    (no : ¬ sat (ext z ρ) q.record)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) source.visit) :
    sat (ext t (ext bottom (ext x (ext k (ext z ρ))))) source.visit := by
  change sat _ (reading E.Coded.readAt) at h ⊢
  simp only [reading, sat_and, sat, sat_lift] at h ⊢
  exact ⟨fun tag => (visitChange _ _ _ _).mp (h.1 tag),
    fun neg => (no (readRecord ρ z k x y t (h.2 neg))).elim⟩

variable [IsPA M]

private theorem bottomNotRecord (ρ : Fin 8 → M) : ¬ sat (ext bottom ρ) q.record := by
  intro h
  change sat _ E.Coded.record at h
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at h
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at h
  obtain ⟨s,H,N,B,P,X,L,R,_,desc⟩ := h
  have bad {u v w : M} (e : pair (num 0) (num 0) = pair u (pair v w)) : False :=
    not_lt_of_le (zero_le (num 0 : M)) (by
      have pos := pair_pos v w
      rw [← (pair_inj e).2] at pos
      exact pos)
  exact bad (u := s) (v := H) (w := pair N (pair B (pair X (pair (num 3)
    (pair (num 4) (pair P (pair L (pair (num 1) (pair (num 2) (num 0)))))))))) desc

private theorem cutZero (ρ : Fin 8 → M) (z y : M) (h : sat (ext y (ext z ρ)) cut) :
    sat (ext bottom (ext z ρ)) cut := by
  simp only [cut, sat_ex, sat_and, I.sat_skip] at h ⊢
  obtain ⟨b,hb,_⟩ := h
  refine ⟨b,hb,?_⟩
  rw [sat_sub,sat_sub]
  exact number_below _ _ _ (num 0) rfl

private theorem readZero (ρ : Fin 8 → M) (z k x y : M)
    (no : ¬ sat (ext z ρ) q.record)
    (h : sat (ext y (ext x (ext k (ext z ρ)))) source.query.read) :
    sat (ext bottom (ext x (ext k (ext z ρ)))) source.query.read := by
  have rangeY := source.answer_domain ρ k x y z h
  obtain ⟨p,hp,_⟩ := (source.range_spec ρ y z).mp rangeY
  have range0 : sat (ext bottom (ext z ρ)) source.range :=
    (source.range_spec ..).mpr ⟨p,hp,number_below (ext bottom (ext p ρ))
      (.var 0) (.var 1) (num 0) rfl⟩
  let t := val (ext y (ext x (ext k (ext z ρ)))) source.query.answer
  rw [I.Query.read,sat_inst] at h ⊢
  change sat (ext t _) (.and source.query.inRange.lift source.visit) at h ⊢
  rw [sat_and,sat_lift] at h ⊢
  refine ⟨?_,otherInput ρ z k x y t no h.2⟩
  have g := h.1
  change sat _ (.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
    (F.Internal.skip (F.Internal.skip source.range))) at g ⊢
  simp only [sat_and,I.sat_skip,sat,val_lift] at g ⊢
  exact ⟨g.1,range0⟩

private theorem outsideZero (ρ : Fin 8 → M) (z y : M)
    (no : ¬ sat (ext z ρ) q.record)
    (h : sat (ext y (ext z ρ)) source.edge) :
    sat (ext bottom (ext z ρ)) source.edge := by
  rw [G.UnitPA.Data.edge,sat,sat,source.apply_args] at h ⊢
  intro neg
  apply readZero ρ z _ _ y no
  apply h
  intro n
  obtain ⟨u,v,_,ez,ltuv⟩ := (numeric_spec ..).mp n
  exact neg ((numeric_spec ..).mpr ⟨num 0,v,rfl,ez,lt_of_le_of_lt (zero_le u) ltuv⟩)

/-- Every nonempty raw row has the same predecessor. No trial,
window or represented-row hypothesis is needed. -/
theorem common (ρ : Fin 8 → M) (z y : M) (h : sat (ext y (ext z ρ)) edge) :
    sat (ext bottom (ext z ρ)) edge := by
  simp only [edge,sat_and,sat,sat_lift] at h ⊢
  exact ⟨fun recZ => ⟨cutZero ρ z y (h.1 recZ).1,(h.1 recZ).2⟩,
    fun no => outsideZero ρ z y no (h.2 no)⟩

theorem empty (ρ : Fin 8 → M) (y : M) : ¬ sat (ext y (ext bottom ρ)) edge := by
  intro h
  rw [edge,sat_and] at h
  have out : sat (ext y (ext bottom ρ)) source.edge :=
    h.2 (fun recZ => bottomNotRecord ρ ((sat_lift ..).mp recZ))
  rw [G.UnitPA.Data.edge,sat,sat,source.apply_args] at out
  have no : ¬ sat (ext y (ext bottom ρ)) numeric := by
    intro hy
    obtain ⟨u,v,_,ev,hlt⟩ := (numeric_spec ..).mp hy
    rw [← (pair_inj ev).2] at hlt
    exact not_lt_of_le (zero_le u) hlt
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp (source.answer_domain _ _ _ _ _ (out no))
  obtain ⟨tail,_,eq⟩ := (positive_spec ..).mp hp
  have pos := pair_pos p tail
  rw [← (pair_inj eq).1] at pos
  exact lt_irrefl _ pos

end LTF.LD.Root
