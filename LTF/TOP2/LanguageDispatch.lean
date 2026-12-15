import LTF.TOP2.BranchSlots
import LTF.TOP2.BranchBound
import LTF.TOP2.LanguagePriceSigns

/-!
# From command signs to the decision addresses of a fixed catalogue

All assignments to a displayed formula are allowed. The decision at a
universal address uses the negative sign of its designated instance.
At every address absent from the catalogue the positive test holds and
the other two tests fail. The arithmetic code of a designated instance
is bounded even if its own decision address exceeds the cutoff.
-/
namespace LTF.TOP2.Branch.Raw
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
variable {M W : Type} [Ops M] {ps : List Fm} {a c b k : M}
    {p q : Fm} {θ : Nat → M} {x : Nat}

def Cmd (ps : List Fm) (a c : M) :=
  ∃ p ∈ ps, ∃ θ, address p θ = a ∧ run p θ = c

def Inst (ps : List Fm) (a c : M) :=
  ∃ x p θ, Fm.all x p ∈ ps ∧ address (.all x p) θ = a ∧
    run p (setAt θ x (counter a)) = c

def positive (ps : List Fm) (pos : M → W → Prop) (a : M) (w : W) :=
  ∀ c, Cmd ps a c → pos c w

def negative (ps : List Fm) (neg : M → W → Prop) (a : M) (w : W) :=
  ∃ c, Cmd ps a c ∧ neg c w

def request (ps : List Fm) (neg : M → W → Prop) (a : M) (w : W) :=
  ((¬ ∃ c, Inst ps a c) ∧ negative ps neg a w) ∨ ∃ c, Inst ps a c ∧ neg c w

def ClosedInputs (ps : List Fm) := ∀ {x p}, Fm.all x p ∈ ps → p ∈ ps

theorem cmd (hp : p ∈ ps) (θ : Nat → M) : Cmd ps (address p θ) (run p θ) :=
  ⟨p,hp,θ,rfl,rfl⟩

theorem inst (hp : Fm.all x p ∈ ps) (θ : Nat → M) :
    Inst ps (address (.all x p) θ)
      (run p (setAt θ x (counter (address (.all x p) θ)))) :=
  ⟨x,p,θ,hp,rfl,rfl⟩

theorem Inst.command (h : Inst ps a c) : ∃ b, Cmd ps a b := by
  obtain ⟨i,p,θ,hp,e,_⟩ := h
  exact ⟨run (.all i p) θ,.all i p,hp,θ,e,rfl⟩

theorem requestOfAbsent (neg : M → W → Prop) (h : ¬ ∃ c, Inst ps a c) :
    request ps neg a = negative ps neg a := by
  funext w
  apply propext
  exact ⟨fun g => g.elim And.right (fun ⟨c,ok,_⟩ => (h ⟨c,ok⟩).elim),
    fun g => .inl ⟨h,g⟩⟩

theorem containsTree (q : Fm) : ClosedInputs (tree q) := by
  induction q with
  | eq i j | mem i j =>
    intro x p h
    simp [tree] at h
  | neg q ih =>
    intro x p h
    rcases List.mem_cons.mp h with h|h
    · contradiction
    · exact .tail _ (ih h)
  | imp q r ih jh =>
    intro x p h
    rcases List.mem_cons.mp h with h|h
    · contradiction
    refine .tail _ ?_
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append.mpr (.inl (ih h))
    · exact List.mem_append.mpr (.inr (jh h))
  | all j q ih =>
    intro x p h
    rcases List.mem_cons.mp h with h|h
    · cases h
      exact .tail _ (root _)
    · exact .tail _ (ih h)

variable [IsPA M]

theorem Cmd.unique (h : Cmd ps a c) (g : Cmd ps a b) : c = b := by
  obtain ⟨p,_,θ,e,rfl⟩ := h
  obtain ⟨q,_,η,f,rfl⟩ := g
  exact determined (e.trans f.symm)

theorem Inst.unique (h : Inst ps a c) (g : Inst ps a b) : c = b := by
  obtain ⟨i,p,θ,_,e,rfl⟩ := h
  obtain ⟨j,q,η,_,f,rfl⟩ := g
  exact determined (sameInstance (e.trans f.symm) (counter a))

theorem positiveAt (pos : M → W → Prop) (h : Cmd ps a c) :
    positive ps pos a = pos c := by
  funext w
  apply propext
  exact ⟨fun t => t c h,fun t b g => by rw [g.unique h]; exact t⟩

theorem negativeAt (neg : M → W → Prop) (h : Cmd ps a c) :
    negative ps neg a = neg c := by
  funext w
  apply propext
  constructor
  · rintro ⟨b,g,t⟩
    rw [g.unique h] at t
    exact t
  · exact fun t => ⟨c,h,t⟩

theorem requestAt (neg : M → W → Prop) (h : Inst ps a c) :
    request ps neg a = neg c := by
  funext w
  apply propext
  constructor
  · rintro (⟨absent,_⟩|⟨b,g,t⟩)
    · exact (absent ⟨c,h⟩).elim
    · rw [g.unique h] at t
      exact t
  · exact fun t => .inr ⟨c,h,t⟩

theorem Cmd.low (h : Cmd ps a c) {n : Nat} (σ : Fin n → M) (t : Term n)
    (ha : lt a (val σ t)) : lt c (val σ (reserve t ps)) := by
  obtain ⟨p,hp,θ,e,rfl⟩ := h
  rw [← e] at ha
  exact commandAt σ t hp (θ := θ) ha

theorem Inst.low (h : Inst ps a c) (full : ClosedInputs ps)
    {n : Nat} (σ : Fin n → M) (t : Term n) (ha : lt a (val σ t)) :
    lt c (val σ (reserve t ps)) := by
  obtain ⟨i,p,θ,hp,e,rfl⟩ := h
  rw [← e] at ha ⊢
  exact witness σ t (full hp) (θ := θ) (x := i) ha

#print axioms containsTree
#print axioms requestAt
#print axioms Cmd.low
#print axioms Inst.low
end LTF.TOP2.Branch.Raw
