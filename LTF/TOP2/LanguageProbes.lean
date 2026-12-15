import LTF.TOP2.LanguageIntersections
import LTF.TOP2.LabelProfiles

/-!
# Finite observations of the guarded composite rows

The probes inspect equality, the original guarded reader, the cell
range, the numeric relation and a separately supplied predicate.
They make no reference to the composite reader.

One internal bound suffices for each composite column, even when
that column contains arbitrarily large inputs. At a high descriptor
the requested profile length is bounded by the stored query address,
which is itself smaller than the column label.
-/
namespace LTF.TOP2.Probes
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (Data numeric)
open LTF.G.UnitPA.Coded (data)
open LTF.L1.Rows (rel atRel)
open LTF.H6.Names.Code (alt sat_alt)
open LTF.D.Internal.Supply (trial5)
open LTF.E.Coded.PAQuery (descriptor input)
open LabelMatrices (inputs)
open LabelProfiles (Same)
open Extension (slots)
open Intersections (base result combine)
open LabelCollect (All)

variable {M : Type} [Ops M]

private def branch (k : Nat) (A : Form 10) : Form 10 :=
  .ex (.and (.eq (.var 2) (G.UnitPA.pack (.num k) (.var 0))) (rel 3 A 1 0))

variable (f : Form 10) (o : Form 13) (P : Form 10)

def probe : Form 10 :=
  alt (branch 0 (.eq (.var 0) (.var 1)))
    (alt (branch 1 (Guard.guarded f o).edge)
      (alt (branch 2 (data f o).range) (alt (branch 3 numeric) (branch 4 P))))

def test : Form 11 := LabelProfiles.reader (probe f o P)

def bound (d : M) := pair (num 5) d

variable [IsPA M]

private theorem atBranch (ρ : Fin 8 → M) (x z : M) (j k : Nat) (A : Form 10) :
    sat (ext x (ext (pair (num j) z) ρ)) (branch k A) ↔
      j = k ∧ sat (ext x (ext z ρ)) A := by
  rw [branch,sat_ex]
  constructor
  · rintro ⟨v,h⟩
    rw [sat_and,atRel 3] at h
    have eq : pair (num j) z = pair (num k) v := h.1
    obtain ⟨first,rfl⟩ := pair_inj eq
    exact ⟨num_inj.mp first,h.2⟩
  · rintro ⟨rfl,h⟩
    refine ⟨z,?_⟩
    rw [sat_and,atRel 3]
    exact ⟨rfl,h⟩

private theorem atProbe (ρ : Fin 8 → M) (x z : M) (j : Nat) :
    sat (ext x (ext (pair (num j) z) ρ)) (probe f o P) ↔
      (j = 0 ∧ x = z) ∨ (j = 1 ∧ GuardCut.edge f o ρ x z) ∨
      (j = 2 ∧ sat (ext x (ext z ρ)) (data f o).range) ∨
      (j = 3 ∧ sat (ext x (ext z ρ)) numeric) ∨
      (j = 4 ∧ sat (ext x (ext z ρ)) P) := by
  simp only [probe,sat_alt,atBranch] <;> rfl

theorem observed (ρ : Fin 8 → M) (d x y z : M) (hz : lt z d)
    (h : Same (probe f o P) ρ (bound d) x y) :
    (x = z ↔ y = z) ∧
    (GuardCut.edge f o ρ x z ↔ GuardCut.edge f o ρ y z) ∧
    (sat (ext x (ext z ρ)) (data f o).range ↔ sat (ext y (ext z ρ)) (data f o).range) ∧
    (sat (ext x (ext z ρ)) numeric ↔ sat (ext y (ext z ρ)) numeric) ∧
    (sat (ext x (ext z ρ)) P ↔ sat (ext y (ext z ρ)) P) := by
  have seen (k : Nat) (small : k < 5) :=
    (atProbe f o P ρ x z k).symm.trans
      ((h (pair (num k) z) (pair_lt_pair (num_lt.mpr small) hz)).trans
        (atProbe f o P ρ y z k))
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using seen 0 (by decide)
  · simpa using seen 1 (by decide)
  · simpa using seen 2 (by decide)
  · simpa using seen 3 (by decide)
  · simpa using seen 4 (by decide)

theorem unique (ρ : Fin 8 → M) (d x y : M) (small : lt x d)
    (h : Same (probe f o P) ρ (bound d) x y) : x = y :=
  (((observed f o P ρ d x y x small h).1).mp rfl).symm

theorem extra (ρ : Fin 8 → M) (d x y : M)
    (h : Same (probe f o P) ρ (bound d) x y) : Same P ρ d x y :=
  fun z hz => (observed f o P ρ d x y z hz h).2.2.2.2

private theorem stored (ρ : Fin 8 → M) {u : E.Coded.Data M}
    (trial : ρ 3 = E.Coded.PAQuery.pack u) (c a x : M)
    (reserved : Extension.Reserved f o ρ (pair c (pair (descriptor u) a))) :
    let z := pair c (pair (descriptor u) a)
    sat (ext x (ext z ρ)) (base f o (test f o P)).edge ↔
      (¬ sat (ext x (ext z ρ)) numeric →
        sat (ext x (ext z ρ)) (data f o).range ∧ sat (inputs ρ a (num 0) x) (test f o P)) := by
  intro z
  let T := test f o P
  let t := Extension.arrival ρ x z
  let l := val ρ Data.zero
  let k := val ρ G.UnitPA.Coded.start
  have no := GuardCut.payload ρ c (descriptor u) a (pair_pos _ _)
  have hit := (Extension.alternative f o T ρ t x l k z reserved).trans
    (Extension.packedAt T ρ (u := u) trial c a t x l k)
  rw [base,Guard.alternative f (Extension.extend f o T) ρ x z no,
    Extension.edgeAt,Extension.sat_reading]
  refine imp_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact ⟨fun h => hit.mp (h.2 no),
    fun h => ⟨fun tag => (no tag).elim,fun _ => hit.mpr h⟩⟩

private theorem plain (ρ : Fin 8 → M) (x z : M)
    (free : ¬ Extension.Reserved f o ρ z) :
    sat (ext x (ext z ρ)) (base f o (test f o P)).edge ↔ GuardCut.edge f o ρ x z := by
  rw [base,GuardCut.edge,Guard.edgeAt f (Extension.extend f o (test f o P)),
    Guard.edgeAt f o]
  exact and_congr (Extension.unreserved f o (test f o P) ρ x z free) Iff.rfl

private theorem baseAt (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (d x y z : M) (hz : lt z d) (h : Same (probe f o P) ρ (bound d) x y) :
    sat (ext x (ext z ρ)) (base f o (test f o P)).edge ↔
      sat (ext y (ext z ρ)) (base f o (test f o P)).edge := by
  obtain ⟨_,edge,range,nums,_⟩ := observed f o P ρ d x y z hz h
  by_cases r : Extension.Reserved f o ρ z
  · obtain ⟨σ,_,trial,_⟩ := E.Coded.PAQuery.openTrial8 ρ tr
    obtain ⟨c,a,s,eq,name⟩ := r.2
    have eqs := (LabelPA.fixed ρ (d := input σ) trial a s).mp name
    subst s z
    have az := lt_trans (snd_lt_pair (descriptor (input σ)) a)
      (snd_lt_pair c (pair (descriptor (input σ)) a))
    have small := lt_trans (lt_trans az hz) (snd_lt_pair (num 5) d)
    have same : Same (probe f o P) ρ a x y := fun i hi => h i (lt_trans hi small)
    refine (stored f o P ρ (u := input σ) trial c a x r).trans ?_
    refine Iff.trans ?_ (stored f o P ρ (u := input σ) trial c a y r).symm
    exact imp_congr (not_congr nums)
      (and_congr range (LabelProfiles.stable (probe f o P) ρ a x y same))
  · exact (plain f o P ρ x z r).trans (edge.trans (plain f o P ρ y z r).symm)

omit [IsPA M] in
private theorem transport (ρ : Fin 8 → M) (A : Form 10) (b x y : M)
    (step : ∀ z, bit b z → (sat (ext x (ext z ρ)) A ↔ sat (ext y (ext z ρ)) A)) :
    All A ρ x b ↔ All A ρ y b :=
  ⟨fun a z hit => (step z hit).mp (a z hit),fun a z hit => (step z hit).mpr (a z hit)⟩

/-- Column support is computed after both masks have been selected.
There is no bound on the labels x and y under comparison. -/
theorem support (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (z : M) (hz : TagCut.prior f o ρ z) :
    ∃ d, ∀ x y, Same (probe f o P) ρ d x y →
      (GuardCut.edge f (combine f o (test f o P)) ρ x z ↔
       GuardCut.edge f (combine f o (test f o P)) ρ y z) := by
  let T := test f o P
  let A := base f o T
  obtain ⟨b,r,_,read⟩ := Intersections.classify f o T ρ z
  let d := add b r
  refine ⟨bound d,fun x y h => ?_⟩
  have eb := transport ρ A.edge b x y (fun a ha =>
    baseAt f o P ρ tr d x y a (lt_of_lt_of_le (Inst.bit_lt ha) (le_add_right b r)) h)
  have er := transport ρ A.range r x y (fun a ha =>
    (observed f o P ρ d x y a (lt_of_lt_of_le (Inst.bit_lt ha) (le_add_left b r)) h).2.2.1)
  have atOld (v : M) := (GuardCut.old f (combine f o T) T ρ v z hz).symm.trans (read v)
  exact (atOld x).trans ((and_congr eb er).trans (atOld y).symm)

#print axioms observed
#print axioms unique
#print axioms extra
#print axioms support
end LTF.TOP2.Probes
