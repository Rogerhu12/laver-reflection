import LTF.H6.LiftBase
import LTF.H6.LiftUnique
import LTF.H6.Definability

/-! Construct the action on all typed labels below an arbitrary bound by
one PA induction. No external iteration over the support of a bag occurs.
Rows may be extended without recomputing any prior images. -/
namespace LTF.H6.Names
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M] {c d x y h s t : M}

def PrefixLift (n c : M) :=
  GoodLift c ∧ ∀ x, lt x n → (∃ h, domain x h) → ∃ y, mark c x y

theorem lift_def : Definable (GoodLift (M := M)) := by
  let p : Form 1 := Code.liftF (.var 0)
  have e : (fun ρ : Fin 1 → M => GoodLift (ρ 0)) = (fun ρ => sat ρ p) :=
    funext fun ρ => propext (Code.sat_liftF ρ (.var 0)).symm
  unfold Definable
  rw [e]
  exact Cutoff.dp_sat p (fun ρ => ρ) dt_var

theorem prefix_def : Definable (fun n : M => ∃ c, PrefixLift n c) := by
  have d := FiniteGraph.domainDef (M := M)
  have l := lift_def (M := M)
  unfold PrefixLift mark bit pair S
  definable

theorem action_mono (a : action c x y) (p : ∀ v w, mark c v w → mark d v w) :
    action d x y := by
  rcases a with g|g|g|⟨i,j,rfl,rfl,ni,nj,f,b⟩
  · exact .inl g
  · exact .inr (.inl g)
  · exact .inr (.inr (.inl g))
  · refine .inr (.inr (.inr ⟨i,j,rfl,rfl,ni,nj,?_,?_⟩))
    · intro v hv
      obtain ⟨w,k,m⟩ := f v hv
      exact ⟨w,k,p v w m⟩
    · intro w hw
      obtain ⟨v,k,m⟩ := b w hw
      exact ⟨v,k,p v w m⟩

variable [IsPA M]

theorem build_action (a : PrefixLift x c) (v : ∃ h, domain x h) :
    ∃ y, action c x y := by
  obtain ⟨h,hx⟩ := v
  rcases inspect hx with ⟨i,k,rfl,_⟩|⟨j,rfl,_⟩|⟨s,rfl,n,ds⟩|⟨j,rfl,_⟩
  · by_cases b : ∃ u v, ord i k = ord (S (S u)) v
    · obtain ⟨u,v,e⟩ := b
      exact ⟨_,.inl ⟨⟨i,k,rfl⟩,.inl ⟨u,v,e,rfl⟩⟩⟩
    · exact ⟨_,.inl ⟨⟨i,k,rfl⟩,.inr ⟨b,rfl⟩⟩⟩
  · exact ⟨_,.inr (.inl ⟨j,rfl,rfl⟩)⟩
  · have total (z : M) (b : bit s z) := a.2 z (bit_below_label b) ⟨h,ds z b⟩
    have df : Definable₂ (mark c) := by
      unfold mark bit pair S
      definable
    obtain ⟨t,nt,e⟩ := image_normal df n total
      (fun _ _ _ _ p q => lift_unique a.1 a.1 p q)
      (fun _ _ _ _ _ p q => lift_inj a.1 a.1 p q)
      (fun z w k _ p => action_num (a.1 z w p).2.2 k)
    refine ⟨bag t,.inr (.inr (.inr ⟨s,t,rfl,rfl,n,nt,?_,fun z => (e z).mp⟩))⟩
    intro z bz
    obtain ⟨w,m⟩ := total z bz
    exact ⟨w,(e w).mpr ⟨z,bz,m⟩,m⟩
  · exact ⟨_,.inr (.inr (.inl ⟨j,rfl,rfl⟩))⟩

private theorem addEntry (c x y : M) :
    ∃ d, ∀ v w, mark d v w ↔ mark c v w ∨ v = x ∧ w = y := by
  let P := fun a => bit c a ∨ a = pair x y
  have dp : Definable P := by
    unfold P bit pair S
    definable
  obtain ⟨d,g,_⟩ := code_of dp (add c (S (pair x y))) (by
    rintro a (u|rfl)
    · exact lt_of_lt_of_le (bit_lt u) (le_add_right _ _)
    · exact lt_of_lt_of_le (lt_succ_self _) (le_add_left _ _))
  refine ⟨d,fun v w => (g (pair v w)).trans (or_congr Iff.rfl ?_)⟩
  exact ⟨pair_inj,fun ⟨e,f⟩ => by rw [e,f]⟩

theorem prefix_extend (a : PrefixLift x c) : ∃ d, PrefixLift (S x) d := by
  by_cases v : ∃ h, domain x h
  · obtain ⟨y,e⟩ := build_action a v
    obtain ⟨d,f⟩ := addEntry c x y
    have keep (u w : M) (z : mark c u w) := (f u w).mpr (.inl z)
    refine ⟨d,?_,?_⟩
    · intro u w z
      rcases (f u w).mp z with p|⟨rfl,rfl⟩
      · obtain ⟨k,g,b⟩ := a.1 _ _ p
        exact ⟨k,g,action_mono b keep⟩
      · exact ⟨v,action_domains a.1 e,action_mono e keep⟩
    · intro u l du
      rcases lt_succ.mp l with p|rfl
      · obtain ⟨w,z⟩ := a.2 u p du
        exact ⟨w,keep u w z⟩
      · exact ⟨y,(f _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  · refine ⟨c,a.1,fun u l du => ?_⟩
    rcases lt_succ.mp l with p|rfl
    · exact a.2 _ p du
    · exact (v du).elim

theorem prefix_total (n : M) : ∃ c, PrefixLift n c := by
  apply induction_on n prefix_def
  · exact ⟨num 0,fun _ _ m => (not_lt_zero _ (bit_lt m)).elim,
      fun u h => (not_lt_zero u h).elim⟩
  · rintro _ ⟨_,a⟩
    exact prefix_extend a

theorem target_total (x : M) : ∃ y, target x y := by
  by_cases v : ∃ h, domain x h
  · obtain ⟨c,a⟩ := prefix_total (S x)
    obtain ⟨y,e⟩ := a.2 x (lt_succ_self x) v
    exact ⟨y,.inl ⟨c,a.1,e⟩⟩
  · exact ⟨x,.inr ⟨v,rfl⟩⟩

#print axioms prefix_total
#print axioms target_total
end LTF.H6.Names
