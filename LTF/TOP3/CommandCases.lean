import LTF.TOP3.CommandLocal
import LTF.TOP3.RegisterSource

/-! Read the original logical origin. A fresh X-expression is a
separate case: the raw variable test is not inferred from the
occurrence check on an expression containing registers. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References LTF.LA2.Checker LTF.B.HeadCheck
open LTF.B LTF.B.Internal LTF.B.Internal.Replay
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {D : Test F} {s : M → Sign F} {R : M → W → W → Prop}
  {d a b c x y u q o : M}

def Substitutes (D : Test F) (R : M → W → W → Prop) (s : M → Sign F) (x y a u : M) :=
  ∀ {w}, D w → (s u).neg w →
    ∃ v, R x w v ∧ D v ∧ (s a).neg v ∧ ((s (equal x y)).pos w → (s a).neg w)

structure Transport (d : M) (D : Test F) (s : M → Sign F)
    (R : M → W → W → Prop) : Prop where
  raw : ∀ {x a}, lt x d → lt a d → WF a → Absent x a → Unchanged D (R x) (s a)
  compiled : ∀ (ρ : Fin 9 → M) (x : Nat) (a : X), lt (num x) d →
    lt (val ρ (expr Circuit.regs a)) d → a.occurs x = false →
    Register.Has (ρ 0) (ρ 1) (ρ 2) →
    Unchanged D (R (num x)) (s (val ρ (expr Circuit.regs a)))
  rename : ∀ {x y a u}, lt x d → lt y d → lt a d → lt u d →
    lt (equal x y) d → WF a → Safe x y a → Subst x y a u → Substitutes D R s x y a u

theorem Logic.instanceAt (g : Logic d D s R)
    (l : lt (arrow (quant x a) u) d) (sub : Substitutes D R s x y a u) :
    Valid D s (num 5) (arrow (quant x a) u) := by
  obtain ⟨_,h⟩ := g.all (argL l)
  refine pad (i := 1) ?_ (by decide)
  apply instantiate (g.imp l) h
  intro w dw no
  obtain ⟨v,k,t,ne,_⟩ := sub dw no
  exact ⟨v,k,t,ne⟩

theorem Logic.eqSubst (g : Logic d D s R)
    (l : lt (arrow (equal x y) (arrow a u)) d) (sub : Substitutes D R s x y a u) :
    Valid D s (num 5) (arrow (equal x y) (arrow a u)) := by
  refine pad (i := 2) ?_ (by decide)
  apply equalityRule (g.imp l) (g.imp (argR l))
  intro w dw matchXY no
  obtain ⟨_,_,_,_,same⟩ := sub dw no
  exact same matchXY

private theorem namesSmall {i : Nat} (h : lt (H.pack i [x,y]) d) : lt x d ∧ lt y d :=
  ⟨lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h,
   lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) h⟩

private theorem pairRight (x : M) {u v : M} (h : lt u v) : lt (pair x u) (pair x v) :=
  mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left h zero_lt_two) _) (two_pow_pos _)

private theorem instGuard (h : lt (H.pack 3 [x,y,a]) d) : lt (equal x y) d :=
  lt_trans (pair_lt_pair (num_lt.mpr (show 0 < 3 by decide))
    (pairRight x (pairRight y (pair_pos a (num 0))))) h

theorem direct (g : Logic d D s R) (t : Transport d D s R)
    (ok : Cases o q) (bound : lt q d) (origin : lt o d) : Valid D s (num 5) q := by
  cases ok with
  | k _ _ _ _ => exact g.weak bound
  | s _ _ _ _ _ _ => exact g.applyRule bound
  | contra _ _ _ _ => exact g.classical bound
  | inst x y a u wf safe sub =>
    have ly : lt y d := lt_trans (lt_trans (lt_trans (fst_lt_pair _ _)
      (snd_lt_pair _ _)) (snd_lt_pair _ _)) origin
    intro w v path bad
    exact g.instanceAt (y := y) bound (t.rename (varLow (argL bound)) ly
      (subLow (argL bound)) (argR bound) (instGuard origin) wf safe sub) path bad
  | dist _ _ _ wf _ fresh =>
    exact g.dist bound (t.raw (varLow (argL bound)) (argL (argR bound)) wf fresh)
  | refl _ => exact g.reflexive bound
  | repl _ _ _ _ wf safe sub =>
    have h := namesSmall (argL bound)
    intro w v path bad
    exact g.eqSubst bound (t.rename h.1 h.2 (argL (argR bound)) (argR (argR bound))
      (argL bound) wf safe sub) path bad

theorem compiled (g : Logic d D s R) (t : Transport d D s R)
    (ok : Register.Built o q) (bound : lt q d) : Valid D s (num 5) q := by
  cases ok with
  | k _ _ => exact g.weak bound
  | s _ _ _ => exact g.applyRule bound
  | contra _ _ => exact g.classical bound
  | selfInst _ _ => exact g.selfInst bound
  | dist ρ x a b fresh known =>
    let p := val ρ (expr Circuit.regs a)
    let r := val ρ (expr Circuit.regs b)
    let u := arrow (quant (num x) (arrow p r)) (arrow p (quant (num x) r))
    change lt u d at bound
    have l := varLow (argL bound)
    have m := argL (argR bound)
    intro w v path bad
    exact g.dist (x := num x) (a := p) (b := r) bound (t.compiled ρ x a l m fresh known) path bad

#print axioms direct
#print axioms compiled
end LTF.TOP3.Command
