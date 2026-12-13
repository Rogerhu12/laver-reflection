import LTF.I.SignTransport

namespace LTF.I.Transport
open Laver.Arith
open LaverReflection (T F slot N plus inc both eitherF no arr eqn less iffF each someF)
open Endpoint Endpoint.Signs
open LTF.F.Internal

variable {n : Nat} {x y z a b c : T} {f g : Frame} {u v : World}

def FrameAt (n : Nat) (f g : Frame) := ∀ i, ST n (f i) (g i)

theorem FrameAt.more (h : FrameAt n f g) : FrameAt (n+1) f g := fun i => (h i).more

theorem oneAt (h : FrameAt n f g) (p : Form 9) (l : ST n x a) :
    SF n (unary f p x) (unary g p a) := by
  unfold SF unary
  rw [Trace.twice]
  apply congrArg (fun σ => p.sub σ)
  funext i
  refine Fin.cases (l n (Nat.le_refl _)) (fun j => ?_) i
  exact h j n (Nat.le_refl _)

theorem twoAt (h : FrameAt n f g) (p : Form 10) (l : ST n x a) (r : ST n y b) :
    SF n (binary f p x y) (binary g p a b) := by
  unfold SF binary
  rw [Trace.twice]
  apply congrArg (fun σ => p.sub σ)
  funext i
  refine Fin.cases (l n (Nat.le_refl _)) (fun j => ?_) i
  refine Fin.cases (r n (Nat.le_refl _)) (fun k => ?_) j
  exact h k n (Nat.le_refl _)

structure WorldAt (n : Nat) (u v : World) : Prop where
  dom : ∀ {m} {s t : T}, n ≤ m → ST m s t → SF m (u.dom s) (v.dom t)
  same : ∀ {m} {s t p q : T}, n ≤ m → ST m s t → ST m p q → SF m (u.same s p) (v.same t q)
  mem : ∀ {m} {s t p q : T}, n ≤ m → ST m s t → ST m p q → SF m (u.mem s p) (v.mem t q)

theorem WorldAt.more (h : WorldAt n u v) : WorldAt (n+1) u v :=
  ⟨fun e => h.dom (by omega),fun e => h.same (by omega),fun e => h.mem (by omega)⟩

theorem worlds (hn : 5 ≤ n) (h : FrameAt n f g) (p : Form 10) :
    WorldAt n (quotient f p) (quotient g p) := by
  have ext {m} (e : n ≤ m) : FrameAt m f g :=
    fun i k hk => h i k (by omega)
  constructor
  · intro m s t e l
    exact oneAt (ext e) (Raw.well p) l
  · intro m s t a b e l r
    exact twoAt (ext e) (Raw.sim p) l r
  · intro m s t a b e l r
    dsimp only [quotient]
    apply ex (by omega)
    have j := high (n := m+1) m (by omega) (by omega)
    have w := (ext e).more
    exact conj (twoAt w p j r.more)
      (conj (oneAt w (Raw.well p) j) (twoAt w (Raw.sim p) j l.more))

theorem bottomAt (hn : 5 ≤ n) (hu : ST n x a) (hi : ST n y b) :
    WorldAt n (bottom x y) (bottom a b) := by
  apply worlds hn
  intro j
  unfold frameAt
  generalize j.val = i
  match i with
  | 0 => exact numeral 0
  | 1 => exact numeral 0
  | 2 => exact numeral 0
  | 3 => exact hu
  | 4 => exact hi
  | i+5 => exact low (7 - (i+5)) (by omega) hn

theorem assignmentAt (hn : 5 ≤ n) (w : WorldAt n u v) (h : ST n x a) :
    SF n (assignment u x) (assignment v a) := by
  apply all hn
  apply all (by omega)
  have i := high (n := n+2) n hn (by omega)
  have j := high (n := n+2) (n+1) (by omega) (by omega)
  exact imp (valAt (by omega) h.more.more i j) (w.dom (by omega) j)

theorem code1 (i : Nat) (h : ST n x a) : ST n (code i [x]) (code i [a]) := by
  intro k hk
  change (B.Internal.nodeT i [x k]).sub (ins k) = B.Internal.nodeT i [a (k+1)]
  rw [← h k hk]
  rfl

theorem code2 (i : Nat) (h : ST n x a) (l : ST n y b) :
    ST n (code i [x,y]) (code i [a,b]) := by
  intro k hk
  change (B.Internal.nodeT i [x k,y k]).sub (ins k) = B.Internal.nodeT i [a (k+1),b (k+1)]
  rw [← h k hk,← l k hk]
  rfl

theorem atomicAt (hn : 5 ≤ n) (w : WorldAt n u v) (s : ST n x a)
    (t : ST n y b) (e : ST n z c) :
    SF n (atomic u x y z) (atomic v a b c) := by
  apply all hn
  apply all (by omega)
  apply all (by omega)
  apply all (by omega)
  have i := high (n := n+4) n hn (by omega)
  have j := high (n := n+4) (n+1) (by omega) (by omega)
  have l := high (n := n+4) (n+2) (by omega) (by omega)
  have r := high (n := n+4) (n+3) (by omega) (by omega)
  have E := e.more.more.more.more
  have C := t.more.more.more.more
  have pos := mark s.more.more.more.more C E
  exact imp (valAt (by omega) E i l) (imp (valAt (by omega) E j r)
    (conj (imp (eq C (code2 0 i j)) (equiv pos (w.same (by omega) l r)))
      (imp (eq C (code2 1 i j)) (equiv pos (w.mem (by omega) l r)))))

end LTF.I.Transport
