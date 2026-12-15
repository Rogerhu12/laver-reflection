import LTF.RULES.Live
import LTF.H6.Aliases

/-! A fixed finite negative support for false equality atoms. Its
members are legitimate original mask rows at every challenge. -/
namespace LTF.RULES.EqualitySupport
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom Lookup)
open LTF.H6.Free
variable {M : Type} [Ops M] [IsPA M]

def Unequal (e c : M) :=
  ∃ i j x y, c = atom 0 i j ∧ Lookup e i x ∧ Lookup e j y ∧ x ≠ y

def At (cut e s : M) :=
  ∀ c v, mark s c v ↔ v = e ∧ lt c cut ∧ Unequal e c

theorem existsSupport (cut e : M) : ∃ s, At cut e s := by
  let P := fun z => ∃ c, z = pair c e ∧ lt c cut ∧ Unequal e c
  have dp : Definable P := by
    unfold Definable P Unequal atom
    repeat' first
      | apply Assignment.dpLookup
      | apply dt_pair
      | apply dt_const
      | apply dt_var
      | apply dp_eq
      | apply dp_lt
      | apply dp_not
      | apply dp_and
      | apply dp_ex
  obtain ⟨s,hs,_⟩ := Names.code_of dp (pair cut (S e)) (by
    rintro z ⟨c,rfl,small,_⟩
    exact pair_lt_pair small (lt_succ_self e))
  refine ⟨s,?_⟩
  intro c v
  change bit s (pair c v) ↔ _
  rw [hs]
  constructor
  · rintro ⟨d,eq,small,bad⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨rfl,small,bad⟩
  · rintro ⟨rfl,small,bad⟩
    exact ⟨c,rfl,small,bad⟩

variable {D : M → Prop} {W : Choice.Choices M} {cut e s : M}

theorem mask (spec : At cut e s) (b : M) : Mask D W b (num 0) s := by
  intro c v hit
  rcases hit with empty | hit
  · exact (not_lt_zero _ (Names.bit_lt empty)).elim
  obtain ⟨rfl,_,i,j,x,y,rfl,hx,hy,different⟩ := (spec c v).mp hit
  refine ⟨⟨i,j,.inl rfl⟩,?_,?_⟩
  · intro k l z w hz hw
    constructor
    · intro eq
      have names := pair_inj (pair_inj eq).2
      have ik : i = k := names.1
      have jl : j = l := (pair_inj names.2).1
      subst k
      subst l
      exact ⟨fun empty => (not_lt_zero _ (Names.bit_lt empty)).elim,
        fun _ eq => different ((Diagonal.unique hx hz).trans
          (eq.trans (Diagonal.unique hw hy)))⟩
    · intro eq
      have bad : (0 : Nat) = 1 := num_inj.mp (pair_inj eq).1
      exact (Nat.zero_ne_one bad).elim
  · intro k body eq
    have bad : (0 : Nat) = 4 := num_inj.mp (pair_inj eq).1
    omega

theorem live (spec : At cut e s) : Stable.Live D W (num 0) s :=
  fun b => ⟨num 0,s,mask spec b,⟨fun _ _ h => h,fun _ _ h => h⟩⟩

theorem read {t x y : M} (spec : At cut e s)
    (compatible : Compatible (num 0) s cut e t)
    (small : lt (atom 0 x y) cut) (bitAt : bit t (atom 0 x y)) :
    Aliases.Same e x y := by
  obtain ⟨v,hv⟩ := Diagonal.existsLookup e x
  obtain ⟨w,hw⟩ := Diagonal.existsLookup e y
  by_cases eq : v = w
  · rw [← eq] at hw
    exact ⟨v,hv,hw⟩
  · have negative : mark s (atom 0 x y) e :=
      (spec _ _).mpr ⟨rfl,small,x,y,v,w,rfl,hv,hw,eq⟩
    exact ((compatible.2 _ small).2 negative bitAt).elim

#print axioms existsSupport
#print axioms mask
#print axioms live
#print axioms read
end LTF.RULES.EqualitySupport
