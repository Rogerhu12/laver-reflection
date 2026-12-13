import LTF.Endpoint.Fixed
import LTF.B.HeadModel
import LTF.A.ArithmeticNum

/-! Test the domain and equality of the fixed interior relation, before
imposing any condition on the tape. Zero is the raw label 0. It is
distinct from the numeric label beta(0), whose code is 1. -/
namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint
open LTF.Endpoint.Signs (interior)
open LTF.B.HeadCheck (nonzero)
open LTF.G.UnitPA.Coded (cellBelow)
open LaverReflection (slot)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M]

private theorem label {n : Nat} {σ : Fin n → M} {x y : Term n}
    (h : sat σ (cellBelow x y)) : val σ x ≠ num 0 := by
  rw [cellBelow,sat_ex] at h
  obtain ⟨a,h⟩ := h
  obtain ⟨b,h⟩ := (sat_ex ..).mp h
  have e := ((sat_and ..).mp h).1
  rw [sat,val_lift,val_lift] at e
  have eq : val σ x = pair a b := e
  exact fun hz => nonzero a b (eq.symm.trans hz)

theorem leftLabel {ρ : Fin 10 → M} (h : sat ρ interior) : ρ 0 ≠ num 0 := by
  have bound : sat ρ (Signs.below (slot 4) (slot 6) (slot 9) 10) :=
    ((sat_and ..).mp h).1
  simp only [Signs.below, LaverReflection.someF, LaverReflection.both,
    sat_ex, sat_and] at bound
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ok⟩ := bound
  exact label ok

private theorem shortRecord (ρ : Fin 8 → M) :
    ¬ sat (ext (num 1) ρ) q.record := by
  intro h
  change sat _ E.Coded.record at h
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at h
  simp only [E.Coded.rawRecord, D.Internal.Supply.hide, sat_ex,
    E.Coded.Data.equations, sat_and] at h
  obtain ⟨s,H,N,B,P,X,L,R,_,e⟩ := h
  let tail := pair N (pair B (pair X (pair (num 3) (pair (num 4)
    (pair P (pair L (pair (num 1) (pair (num 2) (num 0)))))))))
  have eq : num 1 = pair s (pair H tail) := e
  have one : (num 1 : M) = pair (num 0) (num 0) := num_pair 0 0
  exact nonzero H tail (pair_inj (eq.symm.trans one)).2

private theorem noOne (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext y (ext (num 1) ρ)) edge := by
  intro h
  have one : (num 1 : M) = pair (num 0) (num 0) := num_pair 0 0
  have no : ¬ sat (ext y (ext (num 1) ρ)) G.UnitPA.numeric := by
    intro hn
    obtain ⟨u,v,_,he,ltv⟩ := (G.UnitPA.numeric_spec ..).mp hn
    rw [(pair_inj (he.symm.trans one)).2] at ltv
    exact not_lt_zero u ltv
  have off : ¬ sat (ext y (ext (num 1) ρ)) q.record.lift :=
    fun e => shortRecord ρ ((sat_lift ..).mp e)
  have out : sat (ext y (ext (num 1) ρ)) source.edge :=
    ((sat_and ..).mp h).2 off
  rw [G.UnitPA.Data.edge,sat,sat,source.apply_args] at out
  have rangeOk := source.answer_domain ρ _ _ _ _ (out no)
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp rangeOk
  obtain ⟨t,u,e⟩ := (G.UnitPA.positive_spec ..).mp hp
  exact nonzero p t (pair_inj (e.symm.trans one)).1

omit [IsPA M] in
theorem binaryAt {n : Nat} (σ : Fin n → M) (f : Signs.Frame) (s : Form 10)
    (x y : LaverReflection.T) :
    sat σ (Signs.binary f s x y n) ↔
      sat (ext (val σ (x n)) (ext (val σ (y n)) (fun i => val σ (f i n)))) s := by
  rw [Signs.binary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun e => sat e s)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

private theorem noOneAt {σ : Fin 10 → M} (h : sat σ interior) :
    σ 1 ≠ num 1 := by
  intro e
  let f : Signs.Frame := fun j => slot (7 - j.val)
  have he : sat σ (Signs.binary f edge (slot 9) (slot 8) 10) :=
    ((sat_and ..).mp ((sat_and ..).mp h).2).2
  rw [binaryAt] at he
  change sat (ext (σ 0) (ext (σ 1) (fun i => val σ (f i 10)))) edge at he
  rw [e] at he
  exact noOne _ _ he

omit [IsPA M] in
private theorem rawAt (k : Nat) (σ : Fin (8+k) → M) (i j : Fin (8+k)) :
    sat σ (Raw.two k interior i j) ↔
      sat (ext (σ i) (ext (σ j) (fun l => σ (param k l)))) interior := by
  rw [Raw.two,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun e => sat e interior)
  funext t
  refine Fin.cases ?_ (fun u => ?_) t
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) u <;> rfl

/-- Both actual values of the one-element assignment [0] pass the
domain check, for every choice of the eight ambient parameters. -/
theorem wellSmall (ρ : Fin 8 → M) (x : M) (hx : x = num 0 ∨ x = num 1) :
    sat (ext x ρ) (Raw.well interior) := by
  rw [Raw.well,sat,sat_ex]
  rintro ⟨z,h⟩
  obtain ⟨entry,step⟩ := (sat_and ..).mp h
  rw [rawAt 2] at entry
  rcases hx with rfl|rfl
  · exact leftLabel entry rfl
  · have mem : sat (ext (num 1) (ext z (ext (num 1) ρ)))
        (Raw.two 3 interior 0 1) := by
      rw [rawAt 3]
      exact entry
    obtain ⟨y,hy⟩ := (sat_ex ..).mp (step (num 1) mem)
    have hyx := ((sat_and ..).mp hy).2
    rw [Raw.two,sat_sub] at hyx
    exact noOneAt hyx rfl

/-- A Kuratowski pair reading forces an edge from its first component
to the singleton in the pair. The left marker test forbids this at 0. -/
theorem noSelf (ρ : Fin 8 → M) :
    ¬ sat (ext (num 0) (ext (num 0) ρ)) (Raw.sim interior) := by
  intro h
  obtain ⟨z,hz⟩ := (sat_ex ..).mp h
  have hr := ((sat_and ..).mp hz).2
  rw [Raw.reads,sat_ex] at hr
  obtain ⟨t,ht⟩ := hr
  obtain ⟨u,hu⟩ := (sat_ex ..).mp ((sat_and ..).mp ht).2
  obtain ⟨v,hv⟩ := (sat_ex ..).mp hu
  have s := ((sat_and ..).mp hv).1
  rw [Raw.double,sat] at s
  have edgeAt := ((sat_iff ..).mp (s (num 0))).mpr (fun _ => rfl)
  rw [Raw.two,sat_sub] at edgeAt
  exact leftLabel edgeAt rfl

def zeroTest : Form 8 :=
  .and ((Raw.well interior).inst (.num 0))
    (.neg (((Raw.sim interior).inst (.num 0)).inst (.num 0)))

theorem zeroTestPA : Proof [] zeroTest := by
  apply I.consequence
  intro N o a ρ _
  rw [zeroTest,sat_and,sat_inst,sat,sat_inst,sat_inst]
  exact ⟨wellSmall ρ _ (.inl rfl),noSelf ρ⟩

#print axioms zeroTestPA
end LTF.LA2
