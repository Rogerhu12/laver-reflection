import LTF.B.HeadGraph
import LTF.H6.Normalize

/-! Internal primitive recursion for the unchanged Raw graph compiler.
The time parameter and every history entry range over the PA model. -/
namespace LTF.RULES.RawRec
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck

variable {M : Type} [Ops M]
def Total (R : M → M → Prop) := ∀ x, ∃ y, R x y
def Functional (R : M → M → Prop) := ∀ x y z, R x y → R x z → y = z

def Row (R : M → M → Prop) (x b t i y : M) :=
  (i = num 0 ∧ y = b) ∨
    ∃ j z, i = S j ∧ mark t j z ∧ R (pair x (pair j z)) y

def Rows (R : M → M → Prop) (x b t : M) :=
  ∀ i y, mark t i y → Row R x b t i y

def History (R : M → M → Prop) (x b k t : M) :=
  Rows R x b t ∧ ∀ i, le i k → ∃ y, mark t i y

def Closed (R : M → M → Prop) (x b k t : M) :=
  mark t (num 0) b ∧ ∀ i, le i k → ∀ z w,
    mark t i z → R (pair x (pair i z)) w → mark t (S i) w

def Rec (R : M → M → Prop) (x b k y : M) :=
  ∀ t, Closed R x b k t → mark t k y

variable [IsPA M] {R : M → M → Prop} {x b k t u i y z : M}

private theorem historyDef (d : Definable₂ R) (x b : M) :
    Definable (fun k => ∃ t, History R x b k t) := by
  unfold Definable History Rows Row le S
  repeat' first
    | apply app₂ d
    | apply dp_mark
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_ex
    | apply dp_all

theorem history (d : Definable₂ R) (total : Total R) (x b k : M) :
    ∃ t, History R x b k t := by
  apply induction_on k (historyDef d x b)
  · obtain ⟨t,h⟩ := Diagonal.singleton (num 0) b
    refine ⟨t,?_,?_⟩
    · intro i y hi
      obtain ⟨rfl,rfl⟩ := (h i y).mp hi
      exact .inl ⟨rfl,rfl⟩
    · intro i hi
      obtain rfl := hi.resolve_left (not_lt_zero i)
      exact ⟨b,(h _ _).mpr ⟨rfl,rfl⟩⟩
  · intro k ih
    obtain ⟨t,rows,all⟩ := ih
    obtain ⟨z,hz⟩ := all k (le_refl k)
    obtain ⟨w,hw⟩ := total (pair x (pair k z))
    obtain ⟨v,hv⟩ := Diagonal.singleton (S k) w
    obtain ⟨u,hu⟩ := Join.combine t v
    have keep (j a : M) (ha : mark t j a) : mark u j a :=
      (hu j a).mpr (.inl ha)
    refine ⟨u,?_,?_⟩
    · intro j a hit
      rcases (hu j a).mp hit with old | new
      · rcases rows j a old with zero | ⟨i,z,e,hz,r⟩
        · exact .inl zero
        · exact .inr ⟨i,z,e,keep i z hz,r⟩
      · obtain ⟨rfl,rfl⟩ := (hv j a).mp new
        exact .inr ⟨k,z,rfl,keep k z hz,hw⟩
    · intro j hj
      rcases hj with low | rfl
      · obtain ⟨a,ha⟩ := all j (lt_succ.mp low)
        exact ⟨a,keep j a ha⟩
      · exact ⟨w,(hu _ _).mpr (.inr ((hv _ _).mpr ⟨rfl,rfl⟩))⟩

theorem Rows.zero (h : Rows R x b t) (hit : mark t (num 0) y) : y = b := by
  rcases h _ _ hit with ⟨_,e⟩ | ⟨i,z,e,_,_⟩
  · exact e
  · exact (succ_ne_zero i e.symm).elim

theorem Rows.next (h : Rows R x b t) (hit : mark t (S i) y) :
    ∃ z, mark t i z ∧ R (pair x (pair i z)) y := by
  rcases h _ _ hit with ⟨e,_⟩ | ⟨j,z,e,hz,r⟩
  · exact (succ_ne_zero i e).elim
  · have eq := succ_inj e
    rw [eq]
    exact ⟨z,hz,r⟩

theorem compare (single : Functional R) (h : Rows R x b t) (g : Rows R x b u)
    (i y z : M) (hy : mark t i y) (hz : mark u i z) : y = z := by
  let P := fun i => ∀ y z, mark t i y → mark u i z → y = z
  have dp : Definable P := by
    unfold Definable P
    repeat' first
      | apply dp_mark
      | apply dt_const
      | apply dt_var
      | apply dp_eq
      | apply dp_imp
      | apply dp_all
  suffices P i from this y z hy hz
  apply induction_on i dp
  · intro y z hy hz
    exact (h.zero hy).trans (g.zero hz).symm
  · intro i ih y z hy hz
    obtain ⟨a,ha,ra⟩ := h.next hy
    obtain ⟨c,hc,rc⟩ := g.next hz
    obtain rfl := ih a c ha hc
    exact single _ _ _ ra rc

theorem Rows.rec (h : Rows R x b t) (hit : mark t k y) : Rec R x b k y := by
  intro u closed
  let P := fun i => le i k → ∀ y, mark t i y → mark u i y
  have dp : Definable P := by
    unfold Definable P le
    repeat' first
      | apply dp_mark
      | apply dt_const
      | apply dt_var
      | apply dp_eq
      | apply dp_lt
      | apply dp_or
      | apply dp_imp
      | apply dp_all
  have all : P k := by
    apply induction_on k dp
    · intro _ y hy
      rw [h.zero hy]
      exact closed.1
    · intro i ih hi y hy
      obtain ⟨z,hz,r⟩ := h.next hy
      have small := le_trans (le_of_lt (lt_succ_self i)) hi
      exact closed.2 i small z y (ih small z hz) r
  exact all (le_refl k) y hit

theorem History.closed (h : History R x b (S k) t) (single : Functional R) :
    Closed R x b k t := by
  constructor
  · obtain ⟨z,hz⟩ := h.2 (num 0) (zero_le _)
    rw [← h.1.zero hz]
    exact hz
  · intro i hi z w hz r
    have small : le (S i) (S k) := hi.elim
      (fun l => le_of_lt (succ_lt_succ l)) (fun e => .inr (congrArg S e))
    obtain ⟨a,ha⟩ := h.2 (S i) small
    obtain ⟨c,hc,rc⟩ := h.1.next ha
    obtain rfl := compare single h.1 h.1 i c z hc hz
    rw [← single _ _ _ rc r]
    exact ha

theorem total (d : Definable₂ R) (all : Total R) (x b k : M) :
    ∃ y, Rec R x b k y := by
  obtain ⟨t,ht⟩ := history d all x b k
  obtain ⟨y,hy⟩ := ht.2 k (le_refl k)
  exact ⟨y,ht.1.rec hy⟩

theorem unique (d : Definable₂ R) (all : Total R) (single : Functional R)
    (p : Rec R x b k y) (q : Rec R x b k z) : y = z := by
  obtain ⟨t,ht⟩ := history d all x b (S k)
  exact compare single ht.1 ht.1 k y z (p t (ht.closed single)) (q t (ht.closed single))

theorem zero (d : Definable₂ R) (all : Total R) (single : Functional R) :
    Rec R x b (num 0) y ↔ y = b := by
  constructor
  · intro h
    exact unique d all single h (fun _ c => c.1)
  · rintro rfl t h
    exact h.1

theorem next (d : Definable₂ R) (all : Total R) (single : Functional R) :
    Rec R x b (S k) y ↔ ∃ z, Rec R x b k z ∧ R (pair x (pair k z)) y := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := history d all x b (S (S k))
    obtain ⟨z,hz,r⟩ := ht.1.next (h t (ht.closed single))
    exact ⟨z,ht.1.rec hz,r⟩
  · rintro ⟨z,hz,r⟩ t ht
    have small : le k (S k) := le_of_lt (lt_succ_self k)
    have cut : Closed R x b k t :=
      ⟨ht.1,fun i hi => ht.2 i (le_trans hi small)⟩
    exact ht.2 k small z y (hz t cut) r

theorem runDef (f : B.Raw.A) : Definable₂ (Runs (M := M) f) := by
  have eq : (fun ρ : Fin 2 → M => sat ρ (f.graph (.var 0) (.var 1))) =
      (fun ρ => Runs f (ρ 0) (ρ 1)) :=
    funext (fun ρ => propext (satGraph ρ f (.var 0) (.var 1)))
  unfold Definable₂
  rw [← eq]
  exact Cutoff.dp_sat _ (fun ρ => ρ) (fun i => dt_var i)

private theorem leWitness (a b : M) : le a b ↔ ∃ t, b = add a t := by
  constructor
  · rintro (h | rfl)
    · obtain ⟨t,e⟩ := lt_iff_add.mp h
      exact ⟨S t,e⟩
    · exact ⟨num 0,(add_zero a).symm⟩
  · rintro ⟨t,rfl⟩
    exact le_add_right a t

private theorem satLe (ρ : Fin n → M) (a b : Term n) :
    sat ρ (B.Order.le a b) ↔ le (val ρ a) (val ρ b) := by
  simp only [B.Order.le,sat_ex,sat,val_lift,val]
  exact (leWitness _ _).symm

theorem runPrim (a b f : B.Raw.A) (x y : M) :
    Runs (.prim a b f) x y ↔
      ∃ d, Runs a x d ∧ ∃ k, Runs b x k ∧ Rec (Runs f) x d k y := by
  change sat (ext x (ext y Fin.elim0))
    ((B.Raw.A.prim a b f).graph (.var 0) (.var 1)) ↔ _
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindTwo,B.Raw.bindOne,B.Raw.recGraph,B.Raw.closed,B.Raw.rule,
    B.Raw.advance,B.Raw.mark,B.Raw.stepArg,satBit,satLe,sat_and,sat_ex,sat,
    satGraph,valNext,valPair,val_lift,val,Rec,Closed]
  rfl

#print axioms history
#print axioms unique
#print axioms next
#print axioms runPrim
end LTF.RULES.RawRec
