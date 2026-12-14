import LTF.H6.Run

/-!
# An arithmetic selector for all four run slots

The selector specifies raw names and all entries of the internal
graph. It mentions none of the set-language run checks.
-/
namespace LTF.H6.Run
open Laver.Arith LTF.A.Model
open LTF.H6.Names (ord mem domain)
open LTF.H6.Names.Code (ordT memF sat_mem alt sat_alt domF sat_dom)
open LTF.L1.Rows (env atUn)
open LTF.D.Internal.Supply (hide)
variable {M : Type} [Ops M] {n : Nat}

namespace Code

def pointT (i : Term n) : Term n :=
  ordT (Laver.Arith.next (Laver.Arith.next i)) (.num 0)

def doubleF (x y w : Term n) : Form n :=
  .all (.iff (memF (.var 0) w.lift)
    (alt (.eq (.var 0) x.lift) (.eq (.var 0) y.lift)))

def pairF (x y w : Term n) : Form n :=
  .ex (.ex (.and (doubleF x.lift.lift x.lift.lift (.var 1))
    (.and (doubleF x.lift.lift y.lift.lift (.var 0))
      (doubleF (.var 1) (.var 0) w.lift.lift))))

def readsF (f x y : Term n) : Form n :=
  .ex (.and (memF (.var 0) f.lift) (pairF x.lift y.lift (.var 0)))

def trackF (f m : Term n) : Form n :=
  .and (.all (.imp (.lt (.var 0) (Laver.Arith.next m.lift))
    (readsF f.lift (ordT (.num 0) (.var 0)) (pointT (.var 0)))))
    (.all (.imp (memF (.var 0) f.lift) (.ex
      (.and (.lt (.var 0) (Laver.Arith.next m.lift.lift))
        (pairF (ordT (.num 0) (.var 0)) (pointT (.var 0)) (.var 1))))))

variable (ρ : Fin n → M)
theorem sat_double (x y w : Term n) :
    sat ρ (doubleF x y w) ↔ G.Double mem (val ρ x) (val ρ y) (val ρ w) := by
  simp only [doubleF,sat,sat_iff,sat_mem,sat_alt,val,val_lift]
  <;> rfl

theorem sat_pair (x y w : Term n) :
    sat ρ (pairF x y w) ↔ G.OP mem (val ρ x) (val ρ y) (val ρ w) := by
  simp only [pairF,sat_ex,sat_and,sat_double,val,val_lift]
  <;> rfl

theorem sat_reads (f x y : Term n) :
    sat ρ (readsF f x y) ↔ G.Reads mem (val ρ f) (val ρ x) (val ρ y) := by
  simp only [readsF,sat_ex,sat_and,sat_mem,sat_pair,val,val_lift]
  <;> rfl

theorem sat_track (f m : Term n) :
    sat ρ (trackF f m) ↔ Tracks (val ρ f) (val ρ m) := by
  simp only [trackF,sat,sat_and,sat_ex,sat_mem,sat_reads,sat_pair,val,val_lift,
    Laver.Arith.next]
  <;> rfl

end Code

open Code

def seed : Form 14 :=
  .and (L1.Top.domain a) (.and History.identifies
    (.eq (.var 4) (pointT (Laver.Arith.next (.var 6)))))

def selector : Form 18 :=
  .and seed.lift.lift.lift.lift
    (.and (.eq (.var 3) (ordT (.num 0) (Laver.Arith.next (.var 10))))
      (.and (L1.Rows.un 10 a.upper 2)
        (.and (trackF (.var 2) (.var 10))
          (.and (.eq (.var 1) (ordT (.num 0) (.num 0)))
            (.eq (.var 0) (pointT (.num 0)))))))

def height (j : Nat) (σ : Fin (8+j) → M) := S (val (env j σ) stage)
def AllIn (j : Nat) (σ : Fin (8+j) → M) :=
  ∀ i : Fin (8+j), i.val < j → domain (σ i) (height j σ)

theorem readSeed (σ : Fin 14 → M) (u : sat σ seed) :
    AllIn 6 σ ∧ σ 5 = History.beta (σ 6) ∧ σ 4 = left (σ 6) := by
  rw [seed,sat_and,sat_and] at u
  refine ⟨?_,u.2.1,u.2.2⟩
  have d := u.1
  simp only [L1.Top.domain,a,sat_and,atUn 6,Adjacent.high] at d
  intro i hi
  obtain ⟨n,_⟩ := i
  change n < 6 at hi
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact d.2.2.2.2.2
  · exact d.2.2.2.2.1
  · exact d.2.2.2.1
  · exact d.2.2.1
  · exact d.2.1
  · exact d.1

structure Data (σ : Fin 18 → M) : Prop where
  all : AllIn 10 σ
  numeral : σ 9 = History.beta (σ 10)
  limit : σ 8 = left (σ 10)
  endAt : σ 3 = History.beta (S (σ 10))
  trace : Tracks (σ 2) (σ 10)
  zero : σ 1 = History.beta (num 0)
  start : σ 0 = point (num 0)

def Data.obj {σ : Fin 18 → M} (d : Data σ) (i : Nat) : Obj (height 10 σ) :=
  ⟨σ (Semantics.index 10 i),d.all _ (by change 10-1-i < 10; omega)⟩

variable [IsPA M]

theorem put (σ : Fin 14 → M) (u : sat σ seed) : sat σ (hide 14 4 selector) := by
  obtain ⟨full,_,el⟩ := readSeed σ u
  let m := σ 6
  let l : Obj (height 6 σ) := ⟨σ 4,full 4 (by decide)⟩
  have eq : l.val = left m := el
  obtain ⟨f,tr⟩ := sequence eq
  simp only [hide,sat_ex]
  refine ⟨History.beta (S m),f.val,History.beta (num 0),point (num 0),?_⟩
  simp only [selector,a,sat_and,sat_lift,atUn 10,Adjacent.high,sat_track]
  exact ⟨u,rfl,f.property,tr,rfl,rfl⟩

theorem read (σ : Fin 18 → M) (u : sat σ selector) : Data σ := by
  let ρ : Fin 14 → M := fun i => σ i.succ.succ.succ.succ
  simp only [selector,a,sat_and,atUn 10,Adjacent.high,sat_track] at u
  have old := u.1
  simp only [Form.lift,sat_sub] at old
  obtain ⟨full,ek,el⟩ := readSeed ρ old
  have eD : σ 3 = History.beta (S (σ 10)) := u.2.1
  have dF : domain (σ 2) (height 10 σ) := u.2.2.1
  have ez : σ 1 = History.beta (num 0) := u.2.2.2.2.1
  have ea : σ 0 = point (num 0) := u.2.2.2.2.2
  have dD : domain (σ 3) (height 10 σ) := by rw [eD]; exact Names.finite_dom _ _
  have dz : domain (σ 1) (height 10 σ) := by rw [ez]; exact Names.finite_dom _ _
  let l : Obj (height 6 ρ) := ⟨ρ 4,full 4 (by decide)⟩
  have eq : l.val = left (σ 10) := el
  have da : domain (σ 0) (height 10 σ) := by
    rw [ea]
    exact (value eq (zero_lt_succ (σ 10))).property
  refine ⟨?_,ek,el,eD,u.2.2.2.1,ez,ea⟩
  intro i hi
  obtain ⟨n,_⟩ := i
  change n < 10 at hi
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
      n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact da
  · exact dz
  · exact dF
  · exact dD
  · exact full 0 (by decide)
  · exact full 1 (by decide)
  · exact full 2 (by decide)
  · exact full 3 (by decide)
  · exact full 4 (by decide)
  · exact full 5 (by decide)

theorem choose {Γ : Context 14} (u : Proof Γ seed) : Proof Γ (hide 14 4 selector) := by
  apply I.consequence
  intro N _ _ ρ ctx
  exact put ρ (soundCtx u ρ ctx)

#print axioms put
#print axioms choose
end LTF.H6.Run
