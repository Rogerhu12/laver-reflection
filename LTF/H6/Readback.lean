import LTF.H6.Persistence
import LTF.H6.Semantics
import LTF.B.Codec

/-! Read both signs back into the actual membership interpretation.
The syntax induction here is only for a fixed set formula. Both
the challenge and the assignment range over arbitrary PA models. -/
namespace LTF.H6.Readback
open Laver.Arith LTF.A.Model
open Choice (Positive Negative negCode chart)
open Tower (names selector)
open Diagonal (Lookup atom)

variable {M : Type} [Ops M] [IsPA M] {h e x y : M}

theorem consNum (i j : Nat) : (num (B.cons i j) : M) = pair (num i) (num j) := by
  rw [B.cons,num_mul,num_pow,num_add,num_mul]
  <;> rfl

theorem binary (k i j : Nat) :
    (num (B.node k [i,j]) : M) = atom k (num i) (num j) := by
  change (num (B.cons k (B.cons i (B.cons j 0))) : M) = _
  rw [consNum,consNum,consNum]
  <;> rfl

theorem unary (i : Nat) :
    (num (B.node 2 [i]) : M) = negCode (num i) := by
  change (num (B.cons 2 (B.cons i 0)) : M) = _
  rw [consNum,consNum]
  <;> rfl

def Pos (h c e : M) := Positive (names h) (chart selector) c e
def Neg (h c e : M) := Negative (names h) (chart selector) c e

theorem flip (a : Neg h (negCode x) e) : Pos h x e := by
  intro b
  obtain ⟨p,s,u,n,f⟩ := a b
  obtain ⟨v,k⟩ := ((f _ _ u).2.2.1 x).1 rfl
  exact ⟨p,s,v,Classical.byContradiction fun d => n (k.mpr d),f⟩

/-- The chosen disjunct cannot depend on the challenge. -/
theorem split (a : Pos h (atom 3 x y) e) : Neg h x e ∨ Pos h y e := by
  obtain ⟨p,s,u,_,f⟩ := a (num 0)
  have left := (((f _ _ u).2.2.1 x).2 y rfl).1
  by_cases d : mark s x e
  · right
    intro b
    obtain ⟨t,r,v,m,g⟩ := a b
    obtain ⟨l,q,eq⟩ := ((g _ _ v).2.2.1 x).2 y rfl
    exact ⟨t,r,q,eq.mp m ((Choice.agree f g x e left l).mp d),g⟩
  · left
    intro b
    obtain ⟨t,r,v,_,g⟩ := a b
    have l := (((g _ _ v).2.2.1 x).2 y rfl).1
    exact ⟨t,r,l,fun k => d ((Choice.agree f g x e left l).mpr k),g⟩

theorem both (a : Neg h (atom 3 x y) e) : Pos h x e ∧ Neg h y e := by
  constructor <;> intro b <;> obtain ⟨p,s,u,n,f⟩ := a b <;>
    obtain ⟨l,r,g⟩ := ((f _ _ u).2.2.1 x).2 y rfl
  · exact ⟨p,s,l,Classical.byContradiction fun d => n (g.mpr fun k => (d k).elim),f⟩
  · exact ⟨p,s,r,fun k => n (g.mpr fun _ => k),f⟩

def Matches (e : M) (θ : Nat → Obj h) := ∀ i, Lookup e (num i) (θ i).val

theorem update {i : Nat} {v : M} {θ : Nat → Obj h} {z : Obj h}
    (a : Matches e θ) (t : Choice.Next e (num i) z.val v) :
    Matches v (B.Fm.setAt θ i z) := by
  intro j
  by_cases l : j = i
  · subst j
    simpa [B.Fm.setAt] using t.1.1
  simpa [B.Fm.setAt,l] using t.1.2 (num j) (fun eq => l (num_inj.mp eq)) _ (a j)

theorem soundBoth (p : B.Fm) {θ : Nat → Obj h} (a : Matches e θ) :
    (Pos h (num p.code) e → B.Fm.Holds rel θ p) ∧
    (Neg h (num p.code) e → ¬ B.Fm.Holds rel θ p) := by
  induction p generalizing e θ with
  | eq i j =>
    rw [B.Fm.code,binary,B.Fm.Holds]
    constructor
    · intro t
      exact Subtype.ext (Choice.positiveEq.mp t _ _ (a i) (a j))
    · intro t eq
      obtain ⟨p,s,r,n,f⟩ := t (num 0)
      exact n ((((f _ _ r).2.1 _ _ _ _ (a i) (a j)).1 rfl).mpr (congrArg Subtype.val eq))
  | mem i j =>
    rw [B.Fm.code,binary,B.Fm.Holds]
    constructor
    · intro t
      exact Choice.positiveMem.mp t _ _ (a i) (a j)
    · intro t m
      obtain ⟨p,s,r,n,f⟩ := t (num 0)
      exact n ((((f _ _ r).2.1 _ _ _ _ (a i) (a j)).2 rfl).mpr m)
  | neg p ih =>
    rw [B.Fm.code,unary,B.Fm.Holds]
    exact ⟨fun t => (ih a).2 (Choice.negIff.mp t),
      fun t no => no ((ih a).1 (flip t))⟩
  | imp p q ih jh =>
    rw [B.Fm.code,binary,B.Fm.Holds]
    constructor
    · intro t yes
      rcases split t with n|k
      · exact ((ih a).2 n yes).elim
      exact (jh a).1 k
    · intro t f
      obtain ⟨l,r⟩ := both t
      exact (jh a).2 r (f ((ih a).1 l))
  | all i p ih =>
    rw [B.Fm.code,binary,B.Fm.Holds]
    constructor
    · intro t z
      obtain ⟨v,d⟩ := Choice.nextExists e (num i) z.val
      exact (ih (update (z := z) a d)).1
        (Choice.positiveInstance t z.property d)
    · intro t every
      obtain ⟨x,dx,_,v,d,n⟩ := Choice.selectorCounter t
      let z : Obj h := ⟨x,dx⟩
      exact (ih (update (z := z) a d)).2 n (every z)

/-- The fixed B template has exactly the same membership and equality
interpretation as the masks. This direction requires no totality
hypothesis on satisfaction. -/
theorem interpret {j : Nat} (t : Term 8) (p : B.Fm) (ρ : Fin (8+j) → M)
    (f : Nat → Fin (8+j)) (θ : Nat → Obj h)
    (height : S (val (L1.Rows.env j ρ) t) = h)
    (labels : ∀ i, ρ (f i) = (θ i).val) (a : Matches e θ)
    (pos : Pos h (num p.code) e) :
    sat ρ (L1.Top.interpret (adjacent t) j f p) :=
  (Semantics.interpret t p ρ f θ height labels).mpr ((soundBoth p a).1 pos)

#print axioms soundBoth
#print axioms interpret
end LTF.H6.Readback
