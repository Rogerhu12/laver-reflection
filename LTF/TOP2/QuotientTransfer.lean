import LTF.TOP2.Quotient
import LTF.G.RawSyntax

/-!
# Reflect a fixed quotient test along adjacent cuts

A fixed B formula is compiled using its strict bound on variable names.
The intermediate formula interprets membership, equality and all binders
on raw representatives. Only the tests have external syntax. Their
arguments include arbitrary objects of both cuts.
-/
namespace LTF.TOP2.Quotient
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (span)
open LTF.G.TwoLevels (Frm eval put)
variable {α τ : Type}

namespace Compile

def slot (d i : Nat) : Fin (d+1) := ⟨min i d,Nat.lt_succ_of_le (Nat.min_le_right i d)⟩

theorem atSlot {i d : Nat} (h : i ≤ d) : (slot d i).val = i :=
  Nat.min_eq_left h

theorem distinct {i j d : Nat} (hi : i ≤ d) (hj : j ≤ d) (ne : i ≠ j) :
    slot d i ≠ slot d j := by
  intro e
  exact ne ((atSlot hi).symm.trans ((congrArg Fin.val e).trans (atSlot hj)))

def finite (d : Nat) : B.Fm → Frm (d+1)
  | .eq i j => .eqv (slot d i) (slot d j)
  | .mem i j => .mem (slot d i) (slot d j)
  | .neg p => .neg (finite d p)
  | .imp p q => .imp (finite d p) (finite d q)
  | .all i p => .all (slot d i) (finite d p)

variable (A : G.Arena α τ) {k d : Nat}

theorem correct (p : B.Fm) (bound : span p ≤ d) (v : Fin (d+1) → α)
    (θ : Nat → A.Tag k) (agree : ∀ i, i ≤ d → v (slot d i) = (θ i).val) :
    eval A.edge (A.cut k) v (finite d p) ↔ Holds (A.rel k) θ p := by
  induction p generalizing v θ with
  | eq i j =>
    rw [finite,eval,Holds,agree i (by simp only [span] at bound; omega),
      agree j (by simp only [span] at bound; omega)]
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  | mem i j =>
    rw [finite,eval,Holds,agree i (by simp only [span] at bound; omega),
      agree j (by simp only [span] at bound; omega)]
    <;> rfl
  | neg p ih => exact not_congr (ih bound v θ agree)
  | imp p q ih jh =>
    simp only [span] at bound
    exact imp_congr (ih (by omega) v θ agree) (jh (by omega) v θ agree)
  | all i p ih =>
    rw [finite,eval,Holds]
    simp only [span] at bound
    have h (x : A.Tag k) (j : Nat) (hj : j ≤ d) :
        put v (slot d i) x.val (slot d j) = (setAt θ i x j).val := by
      by_cases e : j = i
      · subst j
        simp [put,setAt]
      · simp only [put,setAt,ite_eq_right (distinct hj (by omega : i ≤ d) e),ite_eq_right e]
        exact agree j hj
    constructor
    · intro f X
      exact (ih (by omega) _ _ (h X)).mp (f X.val X.property)
    · intro f x hx
      exact (ih (by omega) _ _ (h ⟨x,hx⟩)).mpr (f ⟨x,hx⟩)

theorem inclusion (k : Nat) (p : B.Fm) (θ : Nat → A.Tag k) :
    Holds (A.rel k) θ p ↔ Holds (A.rel (k+1)) (A.up k ∘ θ) p := by
  let d := span p
  let v : Fin (d+1) → α := fun j => (θ j.val).val
  have h (i : Nat) (hi : i ≤ d) : v (slot d i) = (θ i).val := by
    unfold v
    rw [atSlot hi]
  obtain ⟨a,_⟩ := A.truth
  exact (correct A p (Nat.le_refl d) v θ h).symm.trans
    ((G.TwoLevels.inclusion A.source a k v (fun i => (θ i.val).property) (finite d p)).trans
      (correct A p (Nat.le_refl d) v (A.up k ∘ θ) h))

end Compile

namespace Code
open LTF.B.ArithGraph
variable {r : α → α → Prop} {m : Nat} {θ : Nat → α}

theorem holds_neg (p : Scoped m) :
    Holds r θ (neg p).body ↔ ¬ Holds r θ p.body := Iff.rfl

def good (x : Fin m) : Scoped m :=
  let s := fresh m
  let v := fresh (m+1)
  let w := fresh (m+2)
  neg (existsF (conj (mem (u x) s)
    (univ (arr (mem v (u s)) (existsF (conj (mem w (u₂ s)) (mem w (u v))))))))

theorem holds_good (x : Fin m) :
    Holds r θ (good x).body ↔ G.W r (θ x) := by
  simp only [good,holds_neg,holds_ex,holds_conj,holds_mem,holds_univ,holds_arr,
    u₂,read_old,read_new,G.W,G.Falling]

def matching (q x y : Fin m) : Scoped m :=
  let a := fresh m
  let b := fresh (m+1)
  conj (univ (arr (mem a (u x))
          (existsF (conj (mem b (u₂ y)) (entry (u₂ q) (u a) b)))))
       (univ (arr (mem a (u y))
          (existsF (conj (mem b (u₂ x)) (entry (u₂ q) b (u a))))))

theorem holds_matching (q x y : Fin m) :
    Holds r θ (matching q x y).body ↔ G.MatchRow r (G.Reads r (θ q)) (θ x) (θ y) := by
  simp only [matching,holds_conj,holds_univ,holds_arr,holds_mem,holds_ex,holds_entry,
    u₂,read_old,read_new,G.MatchRow]
  <;> rfl

def bis (q : Fin m) : Scoped m :=
  let x := u (fresh m)
  let y := fresh (m+1)
  univ (univ (arr (entry (u₂ q) x y) (matching (u₂ q) x y)))

theorem holds_bis (q : Fin m) :
    Holds r θ (bis q).body ↔ G.Bis r (G.Reads r (θ q)) := by
  simp only [bis,holds_univ,holds_arr,holds_entry,holds_matching,
    u₂,read_old,read_new,G.Bis]
  <;> rfl

def similar (x y : Fin m) : Scoped m :=
  existsF (conj (bis (fresh m)) (entry (fresh m) (u x) (u y)))

theorem holds_similar (x y : Fin m) :
    Holds r θ (similar x y).body ↔ G.Sim r (θ x) (θ y) := by
  simp only [similar,holds_ex,holds_conj,holds_bis,holds_entry,
    read_old,read_new,G.Sim]
  <;> rfl

def member (x y : Fin m) : Scoped m :=
  existsF (conj (mem (fresh m) (u y)) (similar (fresh m) (u x)))

theorem holds_member (x y : Fin m) :
    Holds r θ (member x y).body ↔ G.RepresentsMem r (θ x) (θ y) := by
  simp only [member,holds_ex,holds_conj,holds_mem,holds_similar,
    read_old,read_new,G.RepresentsMem]

/-- Rebinding reuses the object name but allocates a fresh raw name.
No auxiliary quantifier captures any previously allocated name. -/
def formula : B.Fm → {m : Nat} → (Nat → Fin m) → Scoped m
  | .eq x y, _, v => similar (v x) (v y)
  | .mem x y, _, v => member (v x) (v y)
  | .neg p, _, v => neg (formula p v)
  | .imp p q, _, v => arr (formula p v) (formula q v)
  | .all x p, m, v => univ (arr (good (fresh m))
      (formula p (fun i => if i = x then fresh m else u (v i))))

theorem holds_formula (p : B.Fm) (v : Nat → Fin m) :
    Holds r θ (formula p v).body ↔ raw r (fun i => θ (v i)) p := by
  induction p generalizing m θ with
  | eq x y => exact holds_similar _ _
  | mem x y => exact holds_member _ _
  | neg p ih => exact not_congr (ih v)
  | imp p q ih jh => exact imp_congr (ih v) (jh v)
  | all x p ih =>
    rw [formula,holds_univ,raw]
    apply forall_congr'
    intro z
    rw [holds_arr,holds_good,read_new,ih]
    have same : (fun i => setAt θ m z (if i = x then fresh m else u (v i) : Fin (m+1))) =
        setAt (fun i => θ (v i)) x z := by
      funext i
      by_cases h : i = x
      · subst i
        simp [setAt,fresh]
      · simp only [ite_eq_right h,read_old]
        <;> simp [setAt,h]
    exact imp_congr Iff.rfl (Iff.of_eq (congrArg (fun env => raw r env p) same))

end Code

/-- The original free parameters are returned to their original slots.
No variable bound is imposed on a parameter's value. -/
theorem evaluate {r : α → α → Prop} (L : G.Level r) {θ : Nat → L.World}
    {σ : Nat → α} (h : Names L σ θ) (p : B.Fm) :
    Holds r σ (Code.formula p (Compile.slot (span p))).body ↔ Holds L.mem θ p := by
  rw [Code.holds_formula]
  let f := fun i => (Compile.slot (span p) i).val
  have names : Names L (fun i => σ (f i)) (fun i => θ (f i)) := fun i => h (f i)
  refine (raw_iff L p names).trans (B.Fm.holds_congr p ?_)
  intro i hi
  have small : i < span p := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [B.ZFHelpers.above ge] at hi
    contradiction
  exact congrArg θ (Compile.atSlot (Nat.le_of_lt small))

section Lift
variable {β : Type} {r : α → α → Prop} {s : β → β → Prop} {f : α → β}

def Preserves (r : α → α → Prop) (s : β → β → Prop) (f : α → β) :=
  ∀ p : B.Fm, ∀ θ : Nat → α, Holds r θ p ↔ Holds s (f ∘ θ) p

theorem liftPreserves {L : G.Level r} {M : G.Level s} (J : G.Lift L M f)
    (pres : Preserves r s f) : Preserves L.mem M.mem J.map := by
  intro p θ
  obtain ⟨σ,h⟩ := represent L θ
  have hn : Names M (f ∘ σ) (J.map ∘ θ) := by
    intro i
    obtain ⟨hi,e⟩ := h i
    exact ⟨(J.good _).mp hi,(J.map_cls _ hi).symm.trans (congrArg J.map e)⟩
  exact (evaluate L h p).symm.trans ((pres _ σ).trans (evaluate M hn p))

/-- In particular raw preservation supplies both quotient-lift tests
for a map that need not be the inclusion. -/
theorem makeLift (L : G.Level r) (M : G.Level s) (pres : Preserves r s f) :
    G.Lift L M f := by
  constructor
  · intro x
    have h := pres (Code.good (m := 1) 0).body (fun _ => x)
    rw [Code.holds_good,Code.holds_good] at h
    exact h
  · intro x y
    let θ := fun i : Nat => if i = 0 then x else y
    have h := pres (Code.similar (m := 2) 0 1).body θ
    rw [Code.holds_similar,Code.holds_similar] at h
    exact h
end Lift

theorem inclusion (A : G.Arena α τ) (k : Nat) {L : G.Level (A.rel k)}
    {M : G.Level (A.rel (k+1))} (adj : G.Adj L M (A.up k)) :
    Preserves L.mem M.mem adj.inc :=
  liftPreserves adj.toLift (Compile.inclusion A k)

#print axioms Compile.correct
#print axioms Code.holds_formula
#print axioms liftPreserves
#print axioms inclusion
end LTF.TOP2.Quotient
