import LTF.H6.Omega
import LTF.H6.Separator

/-!
The bottom domain can collect a finite family of names, but it cannot
collect an arbitrary definable subfamily of its internal omega.  Work in
every PA model, including nonstandard ones, and use the *internal* index
equal to a proposed set's code.
-/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6
open LTF.H6.Names (mem ord domain)
variable {M : Type} [Ops M] [IsPA M]

abbrev Base (M : Type) [Ops M] := Obj (num 0 : M)
def natName (k : M) : Base M := Omega.numeral (num 0) k
def naturals (M : Type) [Ops M] [IsPA M] : Base M := Omega.omegaObj (num 0)

theorem inNaturals (k : M) : rel (natName k) (naturals M) :=
  (Omega.omegaRow _).mpr ⟨k,rfl⟩

theorem ofNaturals {x : Base M} (hx : rel x (naturals M)) :
    ∃ k, x = natName k := by
  obtain ⟨k,ek⟩ := (Omega.omegaRow x).mp hx
  exact ⟨k,Subtype.ext ek⟩

theorem belowNatural {k : M} {x : Base M} (hx : rel x (natName k)) :
    rel x (naturals M) := by
  obtain ⟨i,j,e,b⟩ := Names.mem_ord.mp hx
  rcases b with b|⟨b,_⟩
  · exact (not_lt_zero _ b).elim
  · exact (Omega.omegaRow x).mpr ⟨j,b ▸ e⟩

theorem pairSet (x y : Base M) :
    ∃ p : Base M, ∀ z, rel z p ↔ z = x ∨ z = y := by
  obtain ⟨p,d,e⟩ := Names.doubleton x.property y.property
  refine ⟨⟨p,d⟩,fun z => ?_⟩
  have eq (u v : Base M) : u.val = v.val ↔ u = v :=
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  exact (e z.val).trans (or_congr (eq z x) (eq z y))

theorem singleSet (x : Base M) : ∃ p : Base M, ∀ z, rel z p ↔ z = x := by
  obtain ⟨p,e⟩ := pairSet x x
  exact ⟨p,fun z => (e z).trans ⟨fun h => h.elim id id,Or.inl⟩⟩

/-- Any bottom name containing every positive internal numeral is an
infinite ordinal. It contains zero and all its members are ordinals. -/
theorem forcedOrdinal {y : Base M} (hy : ∀ k, rel (natName (S k)) y) :
    rel (natName (num 0)) y ∧ ∀ z, rel z y → ∃ i k, z.val = ord i k := by
  rcases Separator.shape y.property with f|⟨i,k,eq,hi⟩
  · have low := Separator.member_lt y.property f (hy y.val)
    have high : lt y.val (natName (S y.val)).val :=
      lt_trans (lt_succ_self _) (snd_lt_pair _ _)
    exact (lt_asymm high low).elim
  constructor
  · change mem (ord (num 0) (num 0)) y.val
    rw [eq]
    exact Names.comparable.mpr (.inl hi)
  · intro z hz
    change mem z.val y.val at hz
    rw [eq] at hz
    obtain ⟨j,l,e,_⟩ := Names.mem_ord.mp hz
    exact ⟨j,l,e⟩

theorem oneNotZero : natName (num 1 : M) ≠ natName (num 0) :=
  fun e => (by decide : (1 : Nat) ≠ 0)
    (num_inj.mp (Names.ord_inj (congrArg Subtype.val e)).2)

/-- The singleton of the numeral one is a subset of omega but cannot be
a member of a bottom name containing arbitrarily large numerals. -/
theorem missingSingleton :
    ∃ p : Base M, (∀ z, rel z p ↔ z = natName (num 1)) ∧
      ∀ y, (∀ k, rel (natName (S k)) y) → ¬ rel p y := by
  obtain ⟨p,g⟩ := singleSet (natName (num 1 : M))
  refine ⟨p,g,fun y hy hp => ?_⟩
  obtain ⟨i,k,eq⟩ := (forcedOrdinal hy).2 p hp
  have one : mem (ord (num 0) (num 1)) (ord i k) := by
    rw [← eq]
    exact (g _).mpr rfl
  have zero : mem (ord (num 0) (num 0)) (ord i k) := by
    apply Names.comparable.mpr
    rcases Names.comparable.mp one with h|⟨e,h⟩
    · exact .inl h
    · exact .inr ⟨e,lt_trans zero_lt_one h⟩
  rw [← eq] at zero
  exact oneNotZero ((g (natName (num 0))).mp zero).symm

end LTF.DESCENT
