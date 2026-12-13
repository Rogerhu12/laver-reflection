import LTF.H6.Domain

/-! The relative complement of the domain is kept outside the well-founded
part by singleton self loops. No loop can occur at an admissible point.
The same ambient incidence is used in every domain. -/
namespace LTF.H6
open Laver.Arith LTF.A.Model
open LTF.L1.Rows (un rel atUn atRel pop env)
open Names (domain mem boundary ord)
open Names.Code (domF memF sat_dom sat_mem)

def D : Form 10 := domF (.var 0) (.var 1)
def Elt : Form 10 := memF (.var 0) (.var 1)
def diagonal : Form 10 := .eq (.var 0) (.var 1)

def atHeight (t : Term 8) : Form 9 := domF (.var 0) t.lift

def adjacent (t : Term 8) : I.Levels where
  lower := atHeight t
  upper := atHeight (Laver.Arith.next t)
  copy := .and (F.Internal.skip (atHeight t)) diagonal
  edge := .and (.imp (atHeight (Laver.Arith.next t)).lift Elt)
    (.imp (.neg (atHeight (Laver.Arith.next t)).lift) diagonal)
  sim := diagonal

def stage : Term 8 := .add (.var 0) (.num 2)
def a := adjacent stage

namespace Adjacent
variable {M : Type} [Ops M] (t : Term 8) (ρ : Fin 8 → M) (x y : M)

def raw (h x y : M) := (domain y (S h) → mem x y) ∧ (¬domain y (S h) → x = y)

theorem low : sat (ext x ρ) (adjacent t).lower ↔ domain x (val ρ t) := by
  change sat _ (atHeight t) ↔ _
  rw [atHeight,sat_dom,val_lift]
  rfl

theorem high : sat (ext x ρ) (adjacent t).upper ↔ domain x (S (val ρ t)) := by
  exact low (Laver.Arith.next t) ρ x

theorem copy : sat (ext x (ext y ρ)) (adjacent t).copy ↔ domain x (val ρ t) ∧ x = y := by
  change sat _ (.and (F.Internal.skip (atHeight t)) diagonal) ↔ _
  rw [sat_and,I.sat_skip]
  exact and_congr (low t ρ x) Iff.rfl

theorem sim : sat (ext x (ext y ρ)) (adjacent t).sim ↔ x = y := Iff.rfl

theorem edge : sat (ext x (ext y ρ)) (adjacent t).edge ↔ raw (val ρ t) x y := by
  let p := (adjacent t).upper
  change sat _ (.and (.imp p.lift Elt) (.imp (.neg p.lift) diagonal)) ↔ _
  simp only [p,sat_and,sat,sat_lift,high,Elt,sat_mem]
  <;> rfl

variable {h u v : M} [IsPA M]

omit [IsPA M] in
theorem typed (d : domain v (S h)) : raw h u v ↔ mem u v :=
  ⟨fun f => f.1 d,fun e => ⟨fun _ => e,fun n => (n d).elim⟩⟩

theorem border : raw h u (boundary h) ↔ domain u h :=
  (typed (Names.bound_dom (lt_succ_self _))).trans Names.mem_bound

theorem image (z : M) :
    (∃ b, sat (ext b (ext z ρ)) (adjacent t).copy) ↔ domain z (val ρ t) := by
  simp only [copy]
  exact ⟨by rintro ⟨b,d,rfl⟩; exact d,fun d => ⟨z,d,rfl⟩⟩

theorem unit (Γ : Context 8) : (adjacent t).Unit Γ := by
  apply I.consequence
  intro N _ _ σ _
  change sat σ (.ex (.all (.iff (rel 2 (adjacent t).edge 0 1)
    (.ex (rel 3 (adjacent t).copy 0 1)))))
  simp only [sat_ex,sat,sat_iff,atRel 2,atRel 3,pop 2,pop 1,pop 0]
  exact ⟨boundary (val σ t),fun z => (edge t σ z _).trans
    (border.trans (image t σ z).symm)⟩

theorem trim (Γ : Context 8) : (adjacent t).Trim Γ := by
  apply I.consequence
  intro N _ _ σ _
  change sat σ (.all (.ex (.all (.iff (rel 3 (adjacent t).edge 0 1)
    (.and (rel 3 (adjacent t).edge 0 2) (un 3 (adjacent t).upper 0))))))
  simp only [sat,sat_ex,sat_iff,sat_and,atRel 3,atUn 3,pop 2,pop 1,pop 0]
  intro z
  let h := val σ t
  by_cases d : domain z (S h)
  · refine ⟨z,fun w => ⟨fun e => ⟨e,?_⟩,And.left⟩⟩
    exact (high t σ w).mpr (Names.initial d (((edge t σ w z).mp e).1 d))
  · let o := ord (num 0 : N) (num 0)
    refine ⟨o,fun w => ?_⟩
    change sat (ext w (ext o σ)) (adjacent t).edge ↔
      sat (ext w (ext z σ)) (adjacent t).edge ∧ sat (ext w σ) (adjacent t).upper
    rw [edge t σ w o,typed (Names.finite_dom _ _),Names.mem_ord,edge t σ w z,high t σ w]
    constructor
    · rintro ⟨i,k,_,less|⟨_,less⟩⟩
      · exact (not_lt_zero _ less).elim
      · exact (not_lt_zero _ less).elim
    · rintro ⟨e,q⟩
      exact (d (e.2 d ▸ q)).elim

theorem upward (Γ : Context 8) : (adjacent t).WellFounded Γ := by
  apply I.consequence
  intro N _ _ σ _
  change sat σ (.all (.imp (.all (.imp (rel 2 (adjacent t).edge 0 1)
    (un 2 (adjacent t).upper 0))) (un 1 (adjacent t).upper 0)))
  simp only [sat,atRel 2,atUn 1,atUn 2,pop 1,pop 0]
  intro z all
  apply (high t σ z).mpr
  apply Classical.byContradiction
  intro hz
  exact hz ((high t σ z).mp (all z ((edge t σ z z).mpr
    ⟨fun d => (hz d).elim,fun _ => rfl⟩)))

theorem inclusion (Γ : Context 8) : (adjacent t).Inclusion Γ := by
  apply I.consequence
  intro N _ _ σ _
  change sat σ (.all (.all (.imp (rel 2 (adjacent t).copy 1 0)
    (.iff (un 2 (adjacent t).lower 1) (un 2 (adjacent t).upper 0)))))
  simp only [sat,sat_iff,atRel 2,atUn 2,pop 1,pop 0]
  intro b z e
  obtain ⟨p,rfl⟩ := (copy t σ b z).mp e
  exact iff_of_true ((low t σ _).mpr p) ((high t σ _).mpr (Names.inc p))

theorem closed (Γ : Context 8) : Proof Γ (L1.Rows.closed (adjacent t)) := by
  apply I.consequence
  intro N _ _ σ _
  simp only [L1.Rows.closed,sat,atRel 2,atUn 1,atUn 2,pop 1,pop 0]
  intro b d z e
  have db := (high t σ _).mp d
  exact (high t σ _).mpr (Names.initial db (((edge t σ z b).mp e).1 db))

theorem invariant (Γ : Context 8) : (adjacent t).Invariant Γ := by
  apply L1.Rows.inv _ (closed t Γ)
  · apply I.consequence
    intro N _ _ σ _
    simp only [L1.Rows.mirror,sat,atRel 2,pop 1,pop 0]
    intro b _ z _ e
    exact ((sim t σ b z).mp e).symm
  · apply I.consequence
    intro N _ _ σ _
    simp only [L1.Rows.compose,sat,atRel 3,pop 2,pop 1,pop 0]
    intro b _ z _ v _ e f
    exact ((sim t σ b z).mp e).trans ((sim t σ z v).mp f)
  · apply I.consequence
    intro N _ _ σ _
    simp only [L1.Rows.matchEdge,sat,sat_ex,sat_and,atRel 2,atRel 3,atRel 4,
      pop 3,pop 2,pop 1,pop 0]
    intro b _ z _ e w p
    obtain rfl := (sim t σ b z).mp e
    exact ⟨w,p,(sim t σ w w).mpr rfl⟩

theorem represented (Γ : Context 8) : Proof Γ (adjacent t).represented :=
  (adjacent t).represent Γ (unit t Γ) (trim t Γ) (upward t Γ)
    (inclusion t Γ) (invariant t Γ)

theorem rawAt (z : M) : sat (ext z ρ) (adjacent t).raw ↔
    ∀ w, raw (val ρ t) w z ↔ domain w (val ρ t) := by
  change sat _ (.all (.iff (rel 2 (adjacent t).edge 0 1)
    (.and (.ex (rel 3 (adjacent t).copy 0 1)) (un 2 (adjacent t).upper 0)))) ↔ _
  simp only [sat,sat_iff,sat_and,sat_ex,atRel 2,atRel 3,atUn 2,pop 2,pop 1,pop 0]
  apply forall_congr'
  intro w
  change (sat (ext w (ext z ρ)) (adjacent t).edge ↔
    (∃ b, sat (ext b (ext w ρ)) (adjacent t).copy) ∧ sat (ext w ρ) (adjacent t).upper) ↔ _
  rw [edge t ρ w z,image t ρ w,high t ρ w]
  exact iff_congr Iff.rfl ⟨And.left,fun p => ⟨p,Names.inc p⟩⟩

theorem chosen : sat (ext (boundary (val ρ t)) ρ) (adjacent t).raw :=
  (rawAt t ρ _).mpr fun _ => border

theorem reflexive : Proof [] (.all (rel 1 (adjacent t).sim 0 0)) := by
  apply I.consequence
  intro N _ _ σ _
  simp only [sat,atRel 1,pop 0]
  exact fun z => (sim t σ z z).mpr rfl

#print axioms represented
#print axioms chosen
#print axioms reflexive
end Adjacent
end LTF.H6
