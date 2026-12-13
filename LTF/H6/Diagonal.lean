import LTF.Endpoint.Fixed
import LTF.B.HeadModel
import LTF.I.Consequence
import LTF.A.ArithmeticNum

/-! Equality and membership at a visited atom. The two masks used for
existence have exactly one bit. No external bound is placed on the name,
assignment, or challenge. -/
namespace LTF.H6.Diagonal
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint.Signs
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)

set_option maxRecDepth 4096

abbrev Domain := T → LaverReflection.F
abbrev Relation := T → T → LaverReflection.F

def world (d : Domain) (m : Relation) : World := ⟨d,LaverReflection.eqn,m⟩

def truth (d : Domain) (m : Relation) : Form 7 :=
  holds (world d m) (slot 6) 7

def diagonal (d : Domain) (m : Relation) : Form 7 :=
  (F.Internal.skip (truth d m)).inst (B.Internal.nodeT 0 [.var 0,.var 0])

variable {M : Type} [Ops M] [IsPA M]

/-- A missing coordinate denotes the specified default even in a
nonstandard model. No assertion of well-formedness is needed here. -/
def Lookup (v i x : M) : Prop :=
  ¬ Gets v i x → (¬ ∃ y, Gets v i y) ∧ x = num 1

theorem existsLookup (v i : M) : ∃ x, Lookup v i x := by
  by_cases h : ∃ y, Gets v i y
  · obtain ⟨x,g⟩ := h
    exact ⟨x,fun f => (f g).elim⟩
  · exact ⟨num 1,fun _ => ⟨h,rfl⟩⟩

theorem unique {v i x y : M} (h : Lookup v i x) (k : Lookup v i y) : x = y := by
  by_cases hx : Gets v i x
  · by_cases hy : Gets v i y
    · exact gets_unique hx hy
    · exact ((k hy).1 ⟨x,hx⟩).elim
  · by_cases hy : Gets v i y
    · exact ((h hx).1 ⟨y,hy⟩).elim
    · exact (h hx).2.trans (k hy).2.symm

theorem firstValue (ρ : Fin 17 → M) :
    sat ρ (value (slot 12) (slot 13) (slot 15) 17) ↔ Lookup (ρ 4) (ρ 3) (ρ 1) := by
  simp only [value,LaverReflection.eitherF,LaverReflection.arr,
    LaverReflection.no,LaverReflection.someF,LaverReflection.both,
    LaverReflection.eqn,Endpoint.Signs.get,sat,sat_ex,sat_and,sat_read]
  rfl

theorem secondValue (ρ : Fin 17 → M) :
    sat ρ (value (slot 12) (slot 14) (slot 16) 17) ↔ Lookup (ρ 4) (ρ 2) (ρ 0) := by
  simp only [value,LaverReflection.eitherF,LaverReflection.arr,
    LaverReflection.no,LaverReflection.someF,LaverReflection.both,
    LaverReflection.eqn,Endpoint.Signs.get,sat,sat_ex,sat_and,sat_read]
  rfl

/-- `mark` is tested without a bound by Signs.positive, so the
specification excludes spurious bits *everywhere*, also beyond c,v. -/
theorem singleton (c v : M) :
    ∃ s, ∀ d u, mark s d u ↔ d = c ∧ u = v := by
  let i := pair c v
  obtain ⟨s,hs,k⟩ := comprehension (P := fun j => j = i) (by definable) (S i)
  refine ⟨s, fun d u => ?_⟩
  constructor
  · intro h
    have b : lt (pair d u) (S i) := by
      apply Classical.byContradiction
      intro e
      have small := lt_of_lt_of_le hs (pow_le_pow_two (le_of_not_lt e))
      apply Comprehension.digit_zero (s := s) (i := pair d u) _ h
      refine ⟨num 0,s,small,?_⟩
      rw [mul_zero,zero_add,mul_zero,zero_add]
    exact pair_inj ((k _ b).mp h)
  · rintro ⟨rfl,rfl⟩
    exact (k _ (lt_succ_self _)).mpr rfl

def atom (tag : Nat) (i j : M) : M := pair (num tag) (pair i (pair j (num 0)))

private theorem separate {t u : Nat} {i j x y : M}
    (h : atom t i j = atom u x y) : t = u ∧ i = x ∧ j = y := by
  have k := pair_inj h
  have e := pair_inj k.2
  exact ⟨num_inj.mp k.1,e.1,(pair_inj e.2).1⟩

def args (ρ : Fin 13 → M) (i j x y : M) :=
  ext y (ext x (ext j (ext i ρ)))

/-- The exact membership test under the four additional binders.
The world can refer to the original trial and all ambient parameters. -/
def Test (m : Relation) (ρ : Fin 13 → M) (t : Nat) (i j : M) : Prop :=
  ∀ x y, Lookup (ρ 0) i x → Lookup (ρ 0) j y →
    (t = 0 → x = y) ∧ (t = 1 → sat (args ρ i j x y) (m (slot 15) (slot 16) 17))

theorem atomicAt (d : Domain) (m : Relation) (ρ : Fin 13 → M)
    {t : Nat} {i j : M} (hc : ρ 1 = atom t i j)
    (hs : mark (ρ 2) (ρ 1) (ρ 0)) :
    sat ρ (atomic (world d m) (slot 10) (slot 11) (slot 12) 13) ↔ Test m ρ t i j := by
  constructor
  · intro h x y hx hy
    let η := args ρ i j x y
    have rules := (sat_and ..).mp
      (h i j x y ((firstValue η).mpr hx) ((secondValue η).mpr hy))
    have hit := (signAt η (slot 10 17) (slot 11 17) (slot 12 17)).mpr hs
    constructor
    · intro ht
      subst t
      exact ((sat_iff ..).mp (rules.1 hc)).mp hit
    · intro ht
      subst t
      exact ((sat_iff ..).mp (rules.2 hc)).mp hit
  · intro h a b x y hx hy
    let η := args ρ a b x y
    have hit := (signAt η (slot 10 17) (slot 11 17) (slot 12 17)).mpr hs
    have ax : Lookup (ρ 0) a x := (firstValue η).mp hx
    have ay : Lookup (ρ 0) b y := (secondValue η).mp hy
    apply (sat_and ..).mpr
    constructor
    · intro eq
      change ρ 1 = atom 0 a b at eq
      obtain ⟨ht,rfl,rfl⟩ := separate (hc.symm.trans eq)
      exact (sat_iff ..).mpr ⟨fun _ => (h x y ax ay).1 ht,fun _ => hit⟩
    · intro eq
      change ρ 1 = atom 1 a b at eq
      obtain ⟨ht,rfl,rfl⟩ := separate (hc.symm.trans eq)
      exact (sat_iff ..).mpr ⟨fun _ => (h x y ax ay).2 ht,fun _ => hit⟩

private theorem propAt (ρ : Fin 13 → M) {t : Nat} {i j : M} (hc : ρ 1 = atom t i j)
    (ht : t < 2) :
    sat ρ (propositional (slot 9) (slot 10) (slot 11) (slot 12) 13) := by
  intro x
  apply (sat_and ..).mpr
  constructor
  · intro eq
    change ρ 1 = pair (num 2) (pair x (num 0)) at eq
    have e : t = 2 := num_inj.mp (pair_inj (hc.symm.trans eq)).1
    omega
  · intro y eq
    change ρ 1 = atom 3 x y at eq
    have e := (separate (hc.symm.trans eq)).1
    omega

private theorem binderAt (w : World) (ρ : Fin 13 → M) {t : Nat} {i j : M}
    (hc : ρ 1 = atom t i j) (ht : t < 2) :
    sat ρ (binder w (slot 8) (slot 9) (slot 10) (slot 11) (slot 12) 13) := by
  intro x y eq
  change ρ 1 = atom 4 x y at eq
  have e := (separate (hc.symm.trans eq)).1
  omega

def atRoot (ρ : Fin 8 → M) (b p s : M) :=
  ext (ρ 0) (ext (ρ 1) (ext s (ext p (ext b ρ))))

/-- Given the true atomic comparison, realize every challenge with
exactly the same pair of masks. -/
theorem realize (d : Domain) (m : Relation) (ρ : Fin 8 → M)
    {t : Nat} {i j : M} (hc : ρ 1 = atom t i j) (ht : t < 2)
    (h : ∀ b p s, Test m (atRoot ρ b p s) t i j) :
    sat ρ (positive (world d m) (slot 6) (slot 7) 8) := by
  obtain ⟨s,mask⟩ := singleton (ρ 1) (ρ 0)
  have yes := (mask (ρ 1) (ρ 0)).mpr ⟨rfl,rfl⟩
  simp only [positive,LaverReflection.each,LaverReflection.someF,
    LaverReflection.both,LaverReflection.arr,Endpoint.Signs.hit,sat_ex,sat_and,sat,signAt]
  intro b
  refine ⟨s,s,yes,yes,?_⟩
  intro c v seen
  obtain ⟨rfl,rfl⟩ := (mask c v).mp seen
  let η := atRoot ρ b s s
  exact ⟨(atomicAt d m η hc yes).mpr (h b s s),propAt η hc ht,binderAt _ η hc ht⟩

theorem recover (d : Domain) (m : Relation) (ρ : Fin 8 → M)
    {t : Nat} {i j : M} (hc : ρ 1 = atom t i j)
    (h : sat ρ (positive (world d m) (slot 6) (slot 7) 8)) (b : M) :
    ∃ p s, Test m (atRoot ρ b p s) t i j := by
  simp only [positive,LaverReflection.each,LaverReflection.someF,
    LaverReflection.both,LaverReflection.arr,Endpoint.Signs.hit,sat_ex,sat_and,sat,signAt] at h
  obtain ⟨p,s,seen,yes,check⟩ := h b
  exact ⟨p,s,(atomicAt d m (atRoot ρ b p s) hc yes).mp
    (check (ρ 1) (ρ 0) seen).1⟩

theorem equality (d : Domain) (m : Relation) (ρ : Fin 8 → M)
    {i j : M} (hc : ρ 1 = atom 0 i j) :
    sat ρ (positive (world d m) (slot 6) (slot 7) 8) ↔
      ∀ x y, Lookup (ρ 0) i x → Lookup (ρ 0) j y → x = y := by
  constructor
  · intro h x y hx hy
    obtain ⟨_,_,k⟩ := recover d m ρ hc h (num 0)
    exact (k x y hx hy).1 rfl
  · intro h
    apply realize d m ρ hc (by decide)
    intro b p s x y hx hy
    exact ⟨fun _ => h x y hx hy,fun f => (Nat.zero_ne_one f).elim⟩

/-- The only frame condition is that the indicated membership formula
reads the same relation under the challenge and mask binders. -/
theorem membership (d : Domain) (m : Relation) (ρ : Fin 8 → M)
    {i j : M} (hc : ρ 1 = atom 1 i j) (R : M → M → Prop)
    (frame : ∀ b p s x y, sat (args (atRoot ρ b p s) i j x y)
      (m (slot 15) (slot 16) 17) ↔ R x y) :
    sat ρ (positive (world d m) (slot 6) (slot 7) 8) ↔
      ∀ x y, Lookup (ρ 0) i x → Lookup (ρ 0) j y → R x y := by
  constructor
  · intro h x y hx hy
    obtain ⟨p,s,k⟩ := recover d m ρ hc h (num 0)
    exact (frame _ p s x y).mp ((k x y hx hy).2 rfl)
  · intro h
    apply realize d m ρ hc (by decide)
    intro b p s x y hx hy
    exact ⟨fun f => (Nat.zero_ne_one f.symm).elim,
      fun _ => (frame b p s x y).mpr (h x y hx hy)⟩

theorem reflAt (d : Domain) (m : Relation) (ρ : Fin 7 → M)
    {i : M} (hc : ρ 0 = atom 0 i i) : sat ρ (truth d m) := by
  intro v _
  exact (equality d m (ext v ρ) hc).mpr (fun _ _ hx hy => unique hx hy)

/-- All internal names, with the original assignment quantifier,
including positions beyond the end of the list. -/
theorem acceptsAll (d : Domain) (m : Relation) : Proof [] (diagonal d m) := by
  apply I.consequence
  intro A o a ρ _
  rw [diagonal,sat_inst]
  let σ := fun j : Fin 6 => ρ j.succ
  have e : ρ = ext (ρ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  change sat (ext (atom 0 (ρ 0) (ρ 0)) ρ) (F.Internal.skip (truth d m))
  have h := (I.sat_skip σ (ρ 0) (atom 0 (ρ 0) (ρ 0)) (truth d m)).mpr
    (reflAt d m _ (i := ρ 0) rfl)
  rw [← e] at h
  exact h

theorem codeZero : (num (B.Fm.eq 0 0).code : M) = atom 0 (num 0) (num 0) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  rfl

theorem acceptsRefl (d : Domain) (m : Relation) :
    Proof [] ((truth d m).inst (.num (B.Fm.eq 0 0).code)) := by
  apply I.consequence
  intro A o a ρ _
  rw [sat_inst]
  exact reflAt d m _ codeZero

#print axioms singleton
#print axioms equality
#print axioms membership
#print axioms acceptsAll
#print axioms acceptsRefl
end LTF.H6.Diagonal
