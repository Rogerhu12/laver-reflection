import LTF.H6.Tower

/-! Recode one assignment in an internal diagram. A least update
can never be a nonleast code for the same valuation. This lets us
replace every root entry at the larger code, without changing any
binder successor of any visited entry. -/
namespace LTF.H6.Copy
open LTF.A.Model
open Tower (cap lim names selector)
open Assignment (Admissible Change)
open Choice (Next chart)
open Diagonal (Lookup atom)
variable {M : Type} [Ops M]

def Same (e v : M) := ∀ i x, Lookup e i x ↔ Lookup v i x
def Row (v e q a u w : M) := (u ≠ e ∧ w = u) ∨ (u = e ∧ w = v ∧ le a q)
def Image (v e q p r : M) :=
  ∀ a u, mark r a u ↔ (u ≠ e ∧ mark p a u) ∨ (u = e ∧ le a q ∧ mark p a v)

variable {v e q a u w j i y x r p d : M}

theorem source (f : Image v e q p r) (hit : mark r a u) :
    ∃ w, Row v e q a u w ∧ mark p a w := by
  rcases (f a u).mp hit with ⟨ne,h⟩|⟨eq,l,h⟩
  · exact ⟨u,.inl ⟨ne,rfl⟩,h⟩
  · exact ⟨v,.inr ⟨eq,rfl,l⟩,h⟩

theorem copyAt (f : Image v e q p r) (step : Row v e q a u w) :
    mark r a u ↔ mark p a w := by
  rw [f a u]
  rcases step with ⟨ne,rfl⟩|⟨rfl,rfl,l⟩
  · exact ⟨fun g => (g.resolve_right (fun h => ne h.1)).2,fun h => .inl ⟨ne,h⟩⟩
  · exact ⟨fun g => (g.resolve_left (fun h => h.1 rfl)).2.2,fun h => .inr ⟨rfl,l,h⟩⟩

theorem equivalent (h : Same e v) (step : Row v e q a u w) : Same u w := by
  rcases step with ⟨_,rfl⟩|⟨rfl,rfl,_⟩
  · exact fun _ _ => Iff.rfl
  · exact h

theorem changes (h : Same u w) : Change w i x d ↔ Change u i x d :=
  ⟨fun k => ⟨k.1,fun j ne z r => k.2 j ne z ((h j z).mp r)⟩,
   fun k => ⟨k.1,fun j ne z r => k.2 j ne z ((h j z).mpr r)⟩⟩

theorem moveNext (h : Same u w) (k : Next w i x d) : Next u i x d :=
  ⟨(changes h).mp k.1,fun t ht c => k.2 t ht ((changes h).mpr c)⟩

theorem avoid (sm : lt v e) (h : Same e v) (k : Next w i x d) : d ≠ e := by
  intro eq
  subst d
  apply k.2 v sm
  exact ⟨(h i x).mp k.1.1,fun j ne z r => (h j z).mp (k.1.2 j ne z r)⟩

variable [IsPA M]

theorem smaller {c : M} (step : Row v e q a u w) (l : lt c a) :
    Row v e q c u w := by
  rcases step with g|⟨eq,eq',bound⟩
  · exact .inl g
  · exact .inr ⟨eq,eq',.inl (lt_of_lt_of_le l bound)⟩

theorem copy (v e q p : M) : ∃ r, Image v e q p r := by
  let P := fun z => ∃ a u, z = pair a u ∧
    ((u ≠ e ∧ mark p a u) ∨ (u = e ∧ le a q ∧ mark p a v))
  have dp : Definable P := by
    unfold P mark bit pair S le
    definable
  obtain ⟨r,f,_⟩ := Names.code_of dp (add p (pair (S q) (S e))) (by
    rintro z ⟨a,u,rfl,h⟩
    rcases h with ⟨_,hit⟩|⟨g,l,_⟩
    · exact lt_of_lt_of_le (Names.bit_lt hit) (le_add_right _ _)
    · subst u
      exact lt_of_lt_of_le (pair_lt_pair (lt_succ.mpr l) (lt_succ_self e))
        (le_add_left _ _))
  refine ⟨r,fun a u => ?_⟩
  constructor
  · intro h
    obtain ⟨a',u',eq,k⟩ := (f (pair a u)).mp h
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact k
  · exact fun h => (f (pair a u)).mpr ⟨a,u,rfl,h⟩

theorem updates (h : Change u i x e) (k : Change u i x v) : Same e v := by
  intro j z
  by_cases eq : j = i
  · subst j
    exact ⟨fun g => Diagonal.unique h.1 g ▸ k.1,
      fun g => Diagonal.unique k.1 g ▸ h.1⟩
  obtain ⟨t,ht⟩ := Diagonal.existsLookup u j
  have he := h.2 j eq t ht
  have hv := k.2 j eq t ht
  exact ⟨fun g => Diagonal.unique he g ▸ hv,
    fun g => Diagonal.unique hv g ▸ he⟩

theorem capMono (h : le v e) : le (cap v) (cap e) := by
  have l := add_le_add_right (mul_le_mul_left (pow_le_pow_two h) (num 2)) (num 1)
  have r := add_le_add_right (add_le_add_right h (num 1)) (num 1)
  have k := add_le_add_right (mul_le_mul_left r (num 2)) (num 1)
  exact le_trans (mul_le_mul_right (pow_le_pow_two l) _)
    (mul_le_mul_left k _)

theorem limitMono {t : M} (h : le v e) (f : le y t) :
    le (lim (S (S (add v y)))) (lim (S (S (add e t)))) :=
  capMono (capMono (add_le_add_right (add_le_add_right
    (le_trans (add_le_add_right h y) (add_le_add_left f e)) _) _))

theorem permit (sm : lt v e) (h : Same e v) (step : Row v e q a u w)
    (g : chart selector i y w x) : chart selector i y u x := by
  rcases step with ⟨_,rfl⟩|⟨eq,rfl,_⟩
  · exact g
  · subst u
    obtain ⟨l,k⟩ := (Tower.eligible ..).mp g
    exact (Tower.eligible ..).mpr
      ⟨lt_of_lt_of_le l (limitMono (.inl sm) (le_refl _)),
       fun t f => k t (fun j z r => f j z ((h j z).mpr r))⟩

def budget (e q b : M) := add b (lim (S (S (add e q))))

theorem ask {b : M} (step : Row v e q (atom 4 i y) u w)
    (g : lt x b ∨ chart selector i y u x) :
    lt x (budget e q b) ∨ chart selector i y w x := by
  rcases g with l|t
  · exact .inl (lt_of_lt_of_le l (le_add_right _ _))
  rcases step with ⟨_,rfl⟩|⟨eq,rfl,bound⟩
  · exact .inr t
  · subst u
    have l := ((Tower.eligible ..).mp t).1
    have small := lt_of_lt_of_le (Choice.rightSmall 4 i y) bound
    exact .inl (lt_of_lt_of_le
      (lt_of_lt_of_le l (limitMono (le_refl _) (.inl small)))
      (le_add_left _ _))

#print axioms copy
#print axioms avoid
#print axioms permit
end LTF.H6.Copy