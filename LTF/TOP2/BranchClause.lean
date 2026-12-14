import LTF.TOP2.BranchCover

/-!
# Local signed clauses for the literal set formulas

An address for a composite formula records its syntax and the finitely
many slots it can inspect. The name used to challenge a universal is
fixed by the parent address. Thus a counterexample cannot escape when
the next certificate is chosen. A check at k only refers to signed
entries at addresses below k.

Only the finite external syntax of B.Fm is traversed here. In particular
the syntax set and assignments quantified over by the original tarski
formula are objects, with no external bound on their widths.
-/
namespace LTF.TOP2.Branch
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (span)
variable {M : Type} [Ops M] {α : Type}

def atom (tag : Nat) (x y : M) := pair (num tag) (pair x y)

def address (p : Fm) (θ : Nat → M) :=
  match p with
  | .eq i j => atom 0 (θ i) (θ j)
  | .mem i j => atom 1 (θ i) (θ j)
  | _ => atom 2 (num p.code) (SourcePA.block (fun i : Fin (span p) => θ i.val))

def counter (a : M) := pair (num 3) a

def Signed (k : M) (u : M → Prop) : Fm → Prop
  | .eq .. | .mem .. => True
  | .neg p => Signed k u p ∧ ∀ θ,
      let a := address (.neg p) θ
      let b := address p θ
      lt a k → lt b k → (u a ↔ ¬ u b)
  | .imp p q => Signed k u p ∧ Signed k u q ∧ ∀ θ,
      let a := address (.imp p q) θ
      let b := address p θ
      let c := address q θ
      lt a k → lt b k → lt c k → (u a ↔ (u b → u c))
  | .all i p => Signed k u p ∧ ∀ θ,
      let a := address (.all i p) θ
      let b := fun x => address p (setAt θ i x)
      lt a k →
        (∀ x, lt (b x) k → u a → u (b x)) ∧
        (lt (b (counter a)) k → ¬ u a → ¬ u (b (counter a)))

/-- An unbounded family of certificates, with all the requested signs
in one and the same certificate. -/
def Traced (v : M → Prop) (Q : M → (M → Prop) → Prop) :=
  ∀ n, ∃ k u, lt n k ∧ Q k u ∧ ∀ i, lt i n → (v i ↔ u i)

structure Atoms (v : M → Prop) (π : M → α) (r : α → α → Prop) : Prop where
  onto : ∀ a, ∃ x, π x = a
  eq : ∀ x y, v (atom 0 x y) ↔ π x = π y
  mem : ∀ x y, v (atom 1 x y) ↔ r (π x) (π y)

variable {v : M → Prop} {π : M → α} {r : α → α → Prop}
  {Q R : M → (M → Prop) → Prop}

theorem Traced.map (s : Traced v Q) (f : ∀ k u, Q k u → R k u) :
    Traced v R := by
  intro n
  obtain ⟨k,u,h,q,e⟩ := s n
  exact ⟨k,u,h,f k u q,e⟩

variable [IsPA M]

theorem Traced.one (s : Traced v Q) (a : M) :
    ∃ k u, Q k u ∧ lt a k ∧ (v a ↔ u a) := by
  obtain ⟨k,u,h,q,e⟩ := s (S a)
  exact ⟨k,u,q,lt_trans (lt_succ_self _) h,e _ (lt_succ_self _)⟩

theorem Traced.two (s : Traced v Q) (a b : M) :
    ∃ k u, Q k u ∧ lt a k ∧ lt b k ∧ (v a ↔ u a) ∧ (v b ↔ u b) := by
  obtain ⟨k,u,h,q,e⟩ := s (pair a b)
  exact ⟨k,u,q,lt_trans (fst_lt_pair ..) h,lt_trans (snd_lt_pair ..) h,
    e _ (fst_lt_pair ..),e _ (snd_lt_pair ..)⟩

theorem Traced.three (s : Traced v Q) (a b c : M) :
    ∃ k u, Q k u ∧ lt a k ∧ lt b k ∧ lt c k ∧
      (v a ↔ u a) ∧ (v b ↔ u b) ∧ (v c ↔ u c) := by
  obtain ⟨k,u,h,q,e⟩ := s (pair a (pair b c))
  have ha := fst_lt_pair a (pair b c)
  have hb := lt_trans (fst_lt_pair b c) (snd_lt_pair a _)
  have hc := lt_trans (snd_lt_pair b c) (snd_lt_pair a _)
  exact ⟨k,u,q,lt_trans ha h,lt_trans hb h,lt_trans hc h,e _ ha,e _ hb,e _ hc⟩

theorem Traced.neg {p : Fm} (s : Traced v (fun k u => Signed k u (.neg p))) (θ : Nat → M) :
    v (address (.neg p) θ) ↔ ¬ v (address p θ) := by
  obtain ⟨_,_,⟨_,test⟩,ha,hb,a,b⟩ := s.two (address (.neg p) θ) (address p θ)
  exact a.trans ((test θ ha hb).trans (not_congr b.symm))

theorem Traced.imp {p q : Fm} (s : Traced v (fun k u => Signed k u (.imp p q))) (θ : Nat → M) :
    v (address (.imp p q) θ) ↔ (v (address p θ) → v (address q θ)) := by
  obtain ⟨_,_,⟨_,_,test⟩,ha,hb,hc,a,b,c⟩ :=
    s.three (address (.imp p q) θ) (address p θ) (address q θ)
  exact a.trans ((test θ ha hb hc).trans
    ⟨fun h y => c.mpr (h (b.mp y)),fun h y => c.mp (h (b.mpr y))⟩)

theorem Traced.all {i : Nat} {p : Fm}
    (s : Traced v (fun k u => Signed k u (.all i p))) (θ : Nat → M) :
    v (address (.all i p) θ) ↔ ∀ x, v (address p (setAt θ i x)) := by
  let a := address (.all i p) θ
  let b := fun x => address p (setAt θ i x)
  constructor
  · intro h x
    obtain ⟨_,_,⟨_,test⟩,ha,hb,A,B⟩ := s.two a (b x)
    exact B.mpr ((test θ ha).1 x hb (A.mp h))
  · intro h
    obtain ⟨_,_,⟨_,test⟩,ha,hb,A,B⟩ := s.two a (b (counter a))
    exact A.mpr (Classical.byContradiction fun no =>
      (test θ ha).2 hb no (B.mp (h _)))

theorem Atoms.holds (A : Atoms v π r) (p : Fm)
    (s : Traced v (fun k u => Signed k u p)) (θ : Nat → M) :
    v (address p θ) ↔ LTF.B.Fm.Holds r (π ∘ θ) p := by
  induction p generalizing θ with
  | eq i j => exact A.eq _ _
  | mem i j => exact A.mem _ _
  | neg p ih =>
    have b : Traced v (fun k u => Signed k u p) := s.map (fun _ _ h => h.1)
    exact (s.neg θ).trans (not_congr (ih b θ))
  | imp p q ih jh =>
    have b : Traced v (fun k u => Signed k u p) := s.map (fun _ _ h => h.1)
    have c : Traced v (fun k u => Signed k u q) := s.map (fun _ _ h => h.2.1)
    rw [s.imp,LTF.B.Fm.Holds,ih b θ,jh c θ]
  | all i p ih =>
    have b : Traced v (fun k u => Signed k u p) := s.map (fun _ _ h => h.1)
    have atX (x : M) : v (address p (setAt θ i x)) ↔
        LTF.B.Fm.Holds r (setAt (π ∘ θ) i (π x)) p := by
      rw [ih b]
      have e : π ∘ setAt θ i x = setAt (π ∘ θ) i (π x) := by
        funext j
        by_cases eq : j = i <;> simp [setAt,eq]
      rw [e]
    rw [s.all,LTF.B.Fm.Holds]
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := A.onto y
      exact (atX x).mp (h x)
    · exact fun h x => (atX x).mpr (h _)

theorem Traced.ofLate {P : M → M → Prop} (l : Late P) (d : Definable₂ P)
    (f : ∀ k u, P k u → Q k (bit u)) : Traced (Read P) Q := by
  intro n
  obtain ⟨k,u,hk,hu,e⟩ := l.matchAt d n n
  exact ⟨k,bit u,hk,f k u hu,e⟩

#print axioms Traced.all
#print axioms Atoms.holds
#print axioms Traced.ofLate
end LTF.TOP2.Branch
