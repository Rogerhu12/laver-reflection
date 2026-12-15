import LTF.H6.Domain

/-! Least internally finite Horn closure for an arbitrary definable
two-premise relation. The intersection is constructed by PA comprehension.
No assumption of semantic or Boolean consistency is used. -/
namespace LTF.RULES.InternalHorn
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {R : M → M → Prop} {seed cut t a b c : M}

def Closed (R : M → M → Prop) (seed cut t : M) :=
  (∀ c, lt c cut → bit seed c → bit t c) ∧
  ∀ a b c, lt c cut → R (pair a b) c → bit t a → bit t b → bit t c

def Derived (R : M → M → Prop) (seed cut c : M) :=
  lt c cut ∧ ∀ t, Closed R seed cut t → bit t c

theorem closedDefined (defined : Definable₂ R) (seed cut : M) :
    Definable (Closed R seed cut) := by
  unfold Definable Closed
  repeat' first
    | apply app₂ defined
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all

theorem derivedDefined (defined : Definable₂ R) (seed cut : M) :
    Definable (Derived R seed cut) := by
  unfold Definable Derived
  apply dp_and
  · exact dp_lt (dt_var 0) (dt_const cut)
  · apply dp_all
    exact dp_imp (app₁ (closedDefined defined seed cut) (dt_var 0))
      (dp_bit (dt_var 0) (dt_var 1))

theorem inhabited (R : M → M → Prop) (seed cut : M) :
    ∃ t, Closed R seed cut t := by
  obtain ⟨t,spec,_⟩ := Names.code_of
    (P := fun c => lt c cut) (dp_lt (dt_var 0) (dt_const cut))
    cut (fun _ low => low)
  exact ⟨t,⟨fun c low _ => (spec c).mpr low,
    fun _ _ c low _ _ _ => (spec c).mpr low⟩⟩

theorem fromSeed (low : lt c cut) (hit : bit seed c) : Derived R seed cut c :=
  ⟨low,fun _ closed => closed.1 c low hit⟩

theorem fire (low : lt c cut) (rule : R (pair a b) c)
    (left : Derived R seed cut a) (right : Derived R seed cut b) :
    Derived R seed cut c :=
  ⟨low,fun _ closed => closed.2 a b c low rule
    (left.2 _ closed) (right.2 _ closed)⟩

theorem least (defined : Definable₂ R) (seed cut : M) :
    ∃ t, (∀ c, bit t c ↔ Derived R seed cut c) ∧ Closed R seed cut t := by
  obtain ⟨t,spec,_⟩ := Names.code_of (derivedDefined defined seed cut)
    cut (fun _ member => member.1)
  refine ⟨t,spec,?_,?_⟩
  · intro c low hit
    exact (spec c).mpr (fromSeed low hit)
  · intro a b c low rule left right
    exact (spec c).mpr (fire low rule ((spec a).mp left) ((spec b).mp right))

theorem invariant {P : M → Prop} (defined : Definable P)
    (initial : ∀ c, lt c cut → bit seed c → P c)
    (stable : ∀ a b c, lt c cut → R (pair a b) c → P a → P b → P c)
    (member : Derived R seed cut c) : P c := by
  have dp : Definable (fun c => lt c cut ∧ P c) :=
    dp_and (dp_lt (dt_var 0) (dt_const cut)) defined
  obtain ⟨t,spec,_⟩ := Names.code_of dp cut (fun _ hit => hit.1)
  have closed : Closed R seed cut t := by
    constructor
    · exact fun c low hit => (spec c).mpr ⟨low,initial c low hit⟩
    · intro a b c low rule left right
      exact (spec c).mpr ⟨low,stable a b c low rule
        ((spec a).mp left).2 ((spec b).mp right).2⟩
  exact ((spec c).mp (member.2 t closed)).2

/-- Removing the queried atom from the definable least set identifies
an actual last rule. Neither premise is the queried atom itself. -/
theorem unpack (defined : Definable₂ R) (member : Derived R seed cut c)
    (new : ¬ bit seed c) :
    ∃ a b, R (pair a b) c ∧ Derived R seed cut a ∧
      Derived R seed cut b ∧ a ≠ c ∧ b ≠ c := by
  apply Classical.byContradiction
  intro none
  have dp : Definable (fun q => Derived R seed cut q ∧ q ≠ c) :=
    dp_and (derivedDefined defined seed cut)
      (dp_not (dp_eq (dt_var 0) (dt_const c)))
  obtain ⟨t,spec,_⟩ := Names.code_of dp cut (fun _ hit => hit.1.1)
  have closed : Closed R seed cut t := by
    constructor
    · intro q low hit
      exact (spec q).mpr ⟨fromSeed low hit,fun eq => new (eq ▸ hit)⟩
    · intro a b q low rule left right
      have first := (spec a).mp left
      have second := (spec b).mp right
      exact (spec q).mpr ⟨fire low rule first.1 second.1,
        fun eq => none ⟨a,b,eq ▸ rule,first.1,second.1,first.2,second.2⟩⟩
  exact ((spec c).mp (member.2 t closed)).2 rfl

/-- Any proposed table excluding a derived atom and containing the
seed must violate a concrete rule of the same finite closure problem. -/
theorem violation (member : Derived R seed cut c)
    (initial : ∀ q, lt q cut → bit seed q → bit t q)
    (denied : ¬ bit t c) :
    ∃ a b q, lt q cut ∧ R (pair a b) q ∧
      bit t a ∧ bit t b ∧ ¬ bit t q := by
  apply Classical.byContradiction
  intro none
  have closed : Closed R seed cut t := by
    refine ⟨initial,?_⟩
    intro a b q low rule left right
    apply Classical.byContradiction
    exact fun no => none ⟨a,b,q,low,rule,left,right,no⟩
  exact denied (member.2 t closed)

#print axioms inhabited
#print axioms least
#print axioms invariant
#print axioms unpack
#print axioms violation
end LTF.RULES.InternalHorn
