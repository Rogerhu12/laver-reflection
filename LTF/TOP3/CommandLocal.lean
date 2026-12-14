import LTF.TOP3.CommandBind
import LTF.LA2.Catalogue

/-! Local command rules for the actual input codes. Restrict every
constructor and name transport to the original numerical tape bound. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {D : Test F} {s : M → Sign F} {R : M → W → W → Prop}
  {n d a b c x y : M}

def Unchanged (D : Test F) (change : W → W → Prop) (A : Sign F) :=
  ∀ {w u}, D w → change w u → D u → A.pos w → A.pos u

structure Logic (d : M) (D : Test F) (s : M → Sign F) (R : M → W → W → Prop) : Prop where
  expressed : Definable₂ (Valid D s)
  imp : ∀ {a b}, lt (arrow a b) d → Arrow (s a) (s b) (s (arrow a b))
  flip : ∀ {a}, lt (opposite a) d → (s (opposite a)).pos = (s a).neg
  self : ∀ {x}, lt (equal x x) d → ∀ {w}, D w → (s (equal x x)).pos w
  change : ∀ {x}, lt x d → Changes D (R x)
  all : ∀ {x a}, lt (quant x a) d → ∃ K, Universal D (R x) (s a) (s (quant x a)) K

theorem argL (h : lt (arrow a b) d) : lt a d :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h

theorem argR (h : lt (arrow a b) d) : lt b d :=
  lt_trans (lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) (snd_lt_pair _ _)) h

theorem varLow (h : lt (quant x a) d) : lt x d :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h

theorem subLow (h : lt (quant x a) d) : lt a d :=
  lt_trans (lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) (snd_lt_pair _ _)) h

theorem Logic.calculus (g : Logic d D s R) : Calculus d D s where
  expressed := g.expressed
  arrow := fun a b h => g.imp (a := a) (b := b) h
  binder := by
    intro x a h
    obtain ⟨K,f⟩ := g.all (x := x) (a := a) h
    exact ⟨K,f.binder (g.change (varLow (x := x) (a := a) h))⟩

theorem pad {q : M} {i : Nat} (h : Valid D s (num i) q)
    (u : i ≤ 5) : Valid D s (num 5) q := by
  rcases Nat.lt_or_eq_of_le u with t|rfl
  · exact Closes.weaken h (le_of_lt (num_lt.mpr t))
  exact h

theorem Logic.weak (g : Logic d D s R)
    (l : lt (arrow a (arrow b a)) d) :
    Valid D s (num 5) (arrow a (arrow b a)) :=
  pad (k (g.imp l) (g.imp (argR l))) (by decide)

theorem Logic.applyRule (g : Logic d D s R)
    (l : lt (arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c))) d) :
    Valid D s (num 5) (arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c))) :=
  sRule (g.imp l) (g.imp (argR l)) (g.imp (argR (argR l)))
    (g.imp (argL (argR l))) (g.imp (argL l)) (g.imp (argR (argL l)))

theorem Logic.classical (g : Logic d D s R)
    (l : lt (arrow (arrow (opposite b) (opposite a)) (arrow a b)) d) :
    Valid D s (num 5) (arrow (arrow (opposite b) (opposite a)) (arrow a b)) :=
  pad (contra (g.imp l) (g.imp (argR l)) (g.imp (argL l))
    (g.flip (argR (argL l))) (g.flip (argL (argL l)))) (by decide)

theorem Logic.reflexive (g : Logic d D s R) (l : lt (equal x x) d) :
    Valid D s (num 5) (equal x x) :=
  fun _ p => (s (equal x x)).reject.clash (g.self l p.1) p.2

theorem Logic.selfInst (g : Logic d D s R) (l : lt (arrow (quant x a) a) d) :
    Valid D s (num 5) (arrow (quant x a) a) := by
  obtain ⟨_,h⟩ := g.all (argL l)
  exact pad (sameName (g.imp l) h (g.change (varLow (argL l)))) (by decide)

theorem Logic.dist (g : Logic d D s R)
    (l : lt (arrow (quant x (arrow a b)) (arrow a (quant x b))) d)
    (fresh : Unchanged D (R x) (s a)) :
    Valid D s (num 5) (arrow (quant x (arrow a b)) (arrow a (quant x b))) := by
  obtain ⟨_,h⟩ := g.all (argL l)
  obtain ⟨_,j⟩ := g.all (argR (argR l))
  exact pad (distribute (g.imp l) (g.imp (argR l)) (g.imp (subLow (argL l)))
    h j (g.change (varLow (argL l))) fresh) (by decide)

#print axioms Logic.calculus
#print axioms Logic.applyRule
#print axioms Logic.dist
end LTF.TOP3.Command
