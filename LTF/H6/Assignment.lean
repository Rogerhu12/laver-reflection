import LTF.H6.Diagonal
import LTF.H6.Domain
import LTF.A.AssignmentAccess
import LTF.H.Length

/-! Finite-support assignment updates for canonical representatives.
The recursion extends an exhausted assignment with default entries.
Its induction variable ranges over the indices of the PA model. -/
namespace LTF.H6
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint.Signs
open Diagonal (world Domain Relation Lookup existsLookup unique)
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)

set_option maxRecDepth 4096

def worldAt (h : T) := Diagonal.world
  (fun x n => Names.Code.domF (x n) (h n))
  (fun x y n => Names.Code.memF (x n) (y n))

namespace Assignment
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

def Change (v i x u : M) : Prop :=
  Lookup u i x ∧ ∀ j, j ≠ i → ∀ y, Lookup v j y → Lookup u j y

def Admissible (D : M → Prop) (v : M) : Prop :=
  ∀ i x, Lookup v i x → D x

def Equivalent (v u : M) := ∀ i x, Lookup v i x ↔ Lookup u i x

theorem viaGet {v i x : M} (h : Gets v i x) : Lookup v i x :=
  fun f => (f h).elim

theorem nilValue (i : M) : Lookup (num 0) i (num 1) := by
  refine fun _ => ⟨?_,rfl⟩
  rintro ⟨y,z,h,_⟩
  exact not_lt_zero z h

theorem first (x v : M) : Lookup (pair x v) (num 0) x :=
  viaGet (gets_first x v)

private theorem tailGet (a : M) {v i x : M} :
    Gets (pair a v) (S i) x ↔ Gets v i x := by
  refine ⟨?_,gets_next a⟩
  rintro ⟨y,_,h⟩
  have k := drops_cons_iff.mp h
  exact ⟨y,lt_of_lt_of_le (snd_lt_pair x y) (lt_succ.mp k.2.1),k⟩

theorem tail (a v i x : M) : Lookup (pair a v) (S i) x ↔ Lookup v i x := by
  simp only [Lookup,tailGet]

/-- Even the empty list has the same values as a cons, so recursion
need never distinguish a variable above the current support. -/
theorem split (v : M) : ∃ a t, Equivalent v (pair a t) := by
  rcases H.zero_or_pair v with rfl | ⟨a,t,rfl⟩
  · refine ⟨num 1,num 0,?_⟩
    intro j x
    rcases zero_or_succ j with rfl | ⟨j,rfl⟩
    · have h := nilValue (M := M) (num 0)
      have k := first (M := M) (num 1) (num 0)
      constructor
      · intro a
        rw [unique a h]
        exact k
      · intro a
        rw [unique a k]
        exact h
    · rw [tail]
      constructor
      · intro a
        rw [unique a (nilValue _)]
        exact nilValue _
      · intro a
        rw [unique a (nilValue _)]
        exact nilValue _
  · exact ⟨a,t,fun _ _ => Iff.rfl⟩

private theorem dpGet {a i x : (Fin n → M) → M} (ha : DT a) (hi : DT i) (hx : DT x) :
    DP (fun e => Gets (a e) (i e) (x e)) := by
  obtain ⟨l,u⟩ := ha
  obtain ⟨r,v⟩ := hi
  obtain ⟨s,w⟩ := hx
  refine ⟨l ++ (r ++ s),fun ρ h => ?_⟩
  obtain ⟨a,ka⟩ := u ρ h.left
  obtain ⟨i,ki⟩ := v ρ h.right.left
  obtain ⟨x,kx⟩ := w ρ h.right.right
  refine ⟨I.Trial.read a i x,fun e => ?_⟩
  rw [sat_read,ka,ki,kx]

theorem dpLookup {a i x : (Fin n → M) → M} (ha : DT a) (hi : DT i) (hx : DT x) :
    DP (fun e => Lookup (a e) (i e) (x e)) := by
  unfold Lookup
  refine dp_imp (dp_not (dpGet ha hi hx)) (dp_and ?_ (dp_eq hx (dt_const _)))
  apply dp_not
  apply dp_ex
  apply dpGet
  · obtain ⟨l,h⟩ := ha
    refine ⟨l,fun ρ hn => ?_⟩
    obtain ⟨t,ht⟩ := h ρ hn
    exact ⟨t.lift,fun e => (val_lift (join ρ (fun j => e j.succ)) (e 0) t).trans (ht (fun j => e j.succ))⟩
  · obtain ⟨l,h⟩ := hi
    refine ⟨l,fun ρ hn => ?_⟩
    obtain ⟨t,ht⟩ := h ρ hn
    exact ⟨t.lift,fun e => (val_lift (join ρ (fun j => e j.succ)) (e 0) t).trans (ht (fun j => e j.succ))⟩
  · exact dt_var 0

private theorem changeDef (x : M) : Definable (fun i => ∀ v, ∃ u, Change v i x u) := by
  unfold Definable Change
  apply dp_all
  apply dp_ex
  apply dp_and
  · apply dpLookup <;> definable
  · apply dp_all
    apply dp_imp
    · apply dp_not
      apply dp_eq <;> definable
    · apply dp_all
      apply dp_imp <;> apply dpLookup <;> definable

/-- The new code is obtained by recursion on the internal name i.
For i=0 the tail is reused. In the successor step only the tail changes. -/
theorem replaceName (i x v : M) : ∃ u, Change v i x u := by
  suffices ∀ e, ∃ u, Change e i x u from this v
  apply induction_on i (changeDef x)
  · intro e
    obtain ⟨a,t,k⟩ := split e
    refine ⟨pair x t,first _ _,?_⟩
    intro j hj y hy
    obtain ⟨j,rfl⟩ := (zero_or_succ j).resolve_left hj
    exact (tail _ _ _ _).mpr ((tail a t j y).mp ((k _ _).mp hy))
  · intro i ih e
    obtain ⟨a,t,k⟩ := split e
    obtain ⟨u,r,s⟩ := ih t
    refine ⟨pair a u,(tail _ _ _ _).mpr r,?_⟩
    intro j hj y hy
    have p := (k _ _).mp hy
    rcases zero_or_succ j with rfl | ⟨j,rfl⟩
    · rw [unique p (first _ _)]
      exact first _ _
    · apply (tail _ _ _ _).mpr
      exact s j (fun h => hj (congrArg S h)) y ((tail _ _ _ _).mp p)

theorem admissibleNil {D : M → Prop} (h : D (num 1)) : Admissible D (num 0) := by
  intro i x g
  rw [unique g (nilValue i)]
  exact h

theorem preserves {D : M → Prop} {v i x u : M} (a : Admissible D v)
    (d : D x) (h : Change v i x u) : Admissible D u := by
  intro j y g
  by_cases w : j = i
  · subst j
    rw [unique g h.1]
    exact d
  · obtain ⟨z,hz⟩ := existsLookup v j
    rw [unique g (h.2 j w z hz)]
    exact a j z hz

theorem changeIn {D : M → Prop} {v x : M} (a : Admissible D v)
    (d : D x) (i : M) : ∃ u, Change v i x u ∧ Admissible D u := by
  obtain ⟨u,h⟩ := replaceName i x v
  exact ⟨u,h,preserves a d h⟩

/-- A single environment simultaneously supplies two independent
names. This includes arbitrary domain labels at nonstandard indices. -/
theorem two {D : M → Prop} {i j x y : M} (one : D (num 1)) (hne : i ≠ j)
    (dx : D x) (dy : D y) :
    ∃ v, Admissible D v ∧ Lookup v i x ∧ Lookup v j y := by
  obtain ⟨u,h,hu⟩ := changeIn (admissibleNil one) dx i
  obtain ⟨v,k,hv⟩ := changeIn hu dy j
  exact ⟨v,hv,k.2 i hne x h.1,k.1⟩

/-- Literal reads at two arities in the actual binder clause and
at the arity of the guarded initial assignment. -/
theorem updateAt (σ : Fin 17 → M) :
    sat σ (update (slot 12) (slot 13) (slot 15) (slot 16) 17) ↔
      Change (σ 4) (σ 3) (σ 1) (σ 0) := by
  simp only [update,value,LaverReflection.eitherF,LaverReflection.arr,
    LaverReflection.no,LaverReflection.someF,LaverReflection.both,
    LaverReflection.eqn,LaverReflection.each,Endpoint.Signs.get,sat,sat_ex,sat_and,sat_read]
  <;> rfl

theorem assignmentAt (σ : Fin 8 → M) (h : T) :
    sat σ (assignment (worldAt h) (slot 7) 8) ↔
      ∀ i x, Lookup (σ 0) i x →
        Names.domain x (val (ext x (ext i σ)) (h 10)) := by
  change sat σ (assignment
    (world (fun x n => Names.Code.domF (x n) (h n))
      (fun x y n => Names.Code.memF (x n) (y n))) (slot 7) 8) ↔ _
  simp only [assignment,world,value,LaverReflection.eitherF,
    LaverReflection.arr,LaverReflection.no,LaverReflection.someF,
    LaverReflection.both,LaverReflection.eqn,LaverReflection.each,
    Endpoint.Signs.get,sat,sat_ex,sat_and,sat_read,Names.Code.sat_dom]
  <;> rfl

theorem assigned (σ : Fin 8 → M) (h : T) (k : M)
    (fixed : ∀ i x, val (ext x (ext i σ)) (h 10) = k) :
    sat σ (assignment (worldAt h) (slot 7) 8) ↔
      Admissible (fun x => Names.domain x k) (σ 0) := by
  rw [assignmentAt]
  unfold Admissible
  simp only [fixed]

theorem betaDomain (h k : M) : Names.domain (pair (num 0) k) h := by
  rw [← Names.numeral_label]
  exact Names.ord_dom (zero_lt_succ _)

theorem defaultDomain (h : M) : Names.domain (num 1) h := by
  have e := betaDomain h (num 0)
  rw [pair,pow_zero,one_mul,S,mul_zero,zero_add] at e
  exact e

theorem memberAt (h : T) (σ : Fin 8 → M) {i j : M}
    (hc : σ 1 = Diagonal.atom 1 i j) :
    sat σ (positive (worldAt h) (slot 6) (slot 7) 8) ↔
      ∀ x y, Lookup (σ 0) i x → Lookup (σ 0) j y → Names.mem x y := by
  apply Diagonal.membership (fun x n => Names.Code.domF (x n) (h n))
    (fun x y n => Names.Code.memF (x n) (y n)) σ hc Names.mem
  intro b p s x y
  exact Names.Code.sat_mem (Diagonal.args (Diagonal.atRoot σ b p s) i j x y) (slot 15 17) (slot 16 17)

theorem equalAt (h : T) (σ : Fin 8 → M) {i j : M}
    (hc : σ 1 = Diagonal.atom 0 i j) :
    sat σ (positive (worldAt h) (slot 6) (slot 7) 8) ↔
      ∀ x y, Lookup (σ 0) i x → Lookup (σ 0) j y → x = y :=
  Diagonal.equality (fun x n => Names.Code.domF (x n) (h n))
    (fun x y n => Names.Code.memF (x n) (y n)) σ hc

def testAt (h : T) (t i j : Nat) : Form 7 :=
  (positive (worldAt h) (slot 6) (slot 7) 8).sub
    (Fin.cases (.var 0) (Fin.cases (B.Internal.nodeT t [.num i,.num j])
      (fun k : Fin 6 => .var k.succ)))

theorem testSpec (σ : Fin 6 → M) (v : M) (h : T) (t i j : Nat) :
    sat (ext v σ) (testAt h t i j) ↔
      sat (ext v (ext (Diagonal.atom t (num i) (num j)) σ))
        (positive (worldAt h) (slot 6) (slot 7) 8) := by
  rw [testAt,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun e => sat e (positive (worldAt h) (slot 6) (slot 7) 8))
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) l <;> rfl

/-- At every height a *single* admissible assignment signs x₀ ∈ x₁,
rejects x₁ ∈ x₀, and rejects x₀ = x₁. No assumption on the other five
ambient slots is needed. -/
def strictPair : Form 6 :=
  .ex (.and ((assignment (worldAt (slot 0)) (slot 7) 8).sub
    (Fin.cases (.var 0) (Fin.cases (.num 0) (fun k : Fin 6 => .var k.succ))))
    (.and (testAt (slot 0) 1 0 1)
      (.and (.neg (testAt (slot 0) 1 1 0)) (.neg (testAt (slot 0) 0 0 1)))))

theorem strictPairPA : Proof [] strictPair := by
  apply I.consequence
  intro A o a σ _
  let h := σ 5
  let x : A := Names.ord (num 0) (num 0)
  let y : A := Names.ord (num 0) (num 1)
  have ne : (num 0 : A) ≠ num 1 := fun e => Nat.zero_ne_one (num_inj.mp e)
  have dx : Names.domain x h := Names.ord_dom (zero_lt_succ _)
  have dy : Names.domain y h := Names.ord_dom (zero_lt_succ _)
  obtain ⟨v,av,hx,hy⟩ := two (D := fun z => Names.domain z h) (defaultDomain h) ne dx dy
  let η (t i j : Nat) := ext v (ext (Diagonal.atom t (num i) (num j)) σ)
  rw [strictPair,sat_ex]
  refine ⟨v,(sat_and ..).mpr ⟨?_,(sat_and ..).mpr ⟨?_,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩⟩
  · rw [sat_sub]
    let s : Laver.Arith.Sub 8 7 :=
      Fin.cases (.var 0) (Fin.cases (.num 0) (fun k : Fin 6 => .var k.succ))
    have e : (fun i => val (ext v σ) (s i)) = ext v (ext (num 0) σ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
    change sat (fun i => val (ext v σ) (s i))
      (assignment (worldAt (slot 0)) (slot 7) 8)
    rw [e]
    exact (assigned (ext v (ext (num 0) σ)) (slot 0) h (fun _ _ => rfl)).mpr av
  · rw [testSpec]
    apply (memberAt (slot 0) (η 1 0 1) (i := num 0) (j := num 1) rfl).mpr
    intro u w hu hw
    rw [unique hu hx, unique hw hy]
    exact Names.comparable.mpr (.inr ⟨rfl,zero_lt_one⟩)
  · rw [sat,testSpec]
    intro g
    have b := (memberAt (slot 0) (η 1 1 0) (i := num 1) (j := num 0) rfl).mp g y x hy hx
    rcases Names.comparable.mp b with l|⟨_,l⟩
    · exact lt_irrefl _ l
    · exact not_lt_zero _ l
  · rw [sat,testSpec]
    intro g
    have e := (equalAt (slot 0) (η 0 0 1) (i := num 0) (j := num 1) rfl).mp g x y hx hy
    exact ne (Names.ord_inj e).2

/-- Exercise the exact binder-update slots. The assignment at slot 4
may have arbitrary support, including no entries at all. -/
theorem updatePA :
    Proof [] (.ex (update (slot 12) (slot 13) (slot 15) (slot 16) 17)) := by
  apply I.consequence
  intro A o a ρ _
  rw [sat_ex]
  obtain ⟨u,h⟩ := replaceName (ρ 2) (ρ 0) (ρ 3)
  exact ⟨u,(updateAt (ext u ρ)).mpr h⟩

theorem allRefl (h : T) :
    Proof [] ((F.Internal.skip (holds (worldAt h) (slot 6) 7)).inst
      (B.Internal.nodeT 0 [.var 0,.var 0])) :=
  Diagonal.acceptsAll (fun x n => Names.Code.domF (x n) (h n))
    (fun x y n => Names.Code.memF (x n) (y n))

#print axioms allRefl
#print axioms changeIn
#print axioms updatePA
#print axioms strictPairPA
end Assignment
end LTF.H6
