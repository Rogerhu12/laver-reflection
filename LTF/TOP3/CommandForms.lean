import LTF.TOP3.CommandLocal

/-! Direct costs for producing a positive conjunction or refuting
a biconditional. These use only the two one-step rejection rules. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {D : Test F} {s : M → Sign F} {R : M → W → W → Prop}
  {d a b n : M} {w v : W}

def conj (a b : M) := opposite (arrow a (opposite b))
def disj (a b : M) := arrow (opposite a) b
def iffC (a b : M) := conj (arrow a b) (arrow b a)
def existsC (x a : M) := opposite (quant x (opposite a))

theorem insideNeg (h : lt (opposite a) d) : lt a d :=
  lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h

theorem Frame.last (h : F.Step (S n) w v) :
    ∃ u, F.Step n w u ∧ F.Step (num 1) u v := by
  apply F.split
  rw [numeral 0,add_succ,add_zero]
  exact h

theorem Frame.first (h : F.Step (S n) w v) :
    ∃ u, F.Step (num 1) w u ∧ F.Step n u v := by
  apply F.split
  rw [numeral 0,succ_add,zero_add]
  exact h

theorem Frame.numeral {k : Nat} (h : F.Step (num (k+1)) w v) :
    ∃ u, F.Step (num k) w u ∧ F.Step (num 1) u v :=
  Frame.last (by rw [← LTF.A.Model.numeral]; exact h)

variable {A B C : Sign F}

theorem Arrow.left (f : Arrow A B C) (e : F.Step (num 1) w v) (no : A.neg w) : C.pos v :=
  Reject.now (P := A.neg) f (fun b a => A.reject.clash a.1 b) e no

theorem Arrow.right (f : Arrow A B C) (e : F.Step (num 1) w v) (yes : B.pos w) : C.pos v :=
  Reject.now (P := B.pos) f (fun b a => B.reject.clash b a.2) e yes

namespace Logic
variable (g : Logic d D s R)
include g

theorem double (l : lt (opposite a) d) (e : F.Step (num 1) w v)
    (yes : (s a).pos w) : (s (opposite a)).neg v := by
  apply (s (opposite a)).reject.now (P := (s a).pos) _ e yes
  rw [g.flip l]
  exact (s a).reject.clash

theorem andYes (l : lt (conj a b) d) (e : F.Step (num 2) w v)
    (p : (s a).pos w) (q : (s b).pos w) : (s (conj a b)).pos v := by
  obtain ⟨u,f,k⟩ := Frame.numeral (k := 1) e
  have l' := insideNeg l
  unfold conj
  rw [g.flip l]
  exact (g.imp l').block k ((s a).pos.stable f p) (g.double (argR l') f q)

theorem andNo (l : lt (conj a b) d) (e : F.Step (num 2) w v)
    (bad : (s a).neg w ∨ (s b).neg w) : (s (conj a b)).neg v := by
  obtain ⟨u,f,k⟩ := Frame.numeral (k := 1) e
  have l' := insideNeg l
  apply g.double l k
  rcases bad with p|q
  · exact (g.imp l').left f p
  · apply (g.imp l').right f
    rw [g.flip (argR l')]
    exact q

theorem iffNo (l : lt (iffC a b) d) (e : F.Step (num 3) w v)
    (bad : ((s a).pos w ∧ (s b).neg w) ∨ ((s b).pos w ∧ (s a).neg w)) :
    (s (iffC a b)).neg v := by
  obtain ⟨u,f,k⟩ := Frame.first (F := F) (w := w) (v := v) (n := num 2) (by rw [← LTF.A.Model.numeral]; exact e)
  apply g.andNo l k
  have l' := insideNeg l
  rcases bad with ⟨p,q⟩|⟨q,p⟩
  · exact .inl ((g.imp (argL l')).block f p q)
  · exact .inr ((g.imp (insideNeg (argR l'))).block f q p)

theorem iffYes (l : lt (iffC a b) d) (e : F.Step (num 3) w v)
    (ok : ((s a).pos w ∧ (s b).pos w) ∨ ((s a).neg w ∧ (s b).neg w)) :
    (s (iffC a b)).pos v := by
  obtain ⟨u,f,k⟩ := Frame.first (F := F) (w := w) (v := v) (n := num 2) (by rw [← LTF.A.Model.numeral]; exact e)
  have l' := insideNeg l
  have p := g.imp (argL l')
  have q := g.imp (insideNeg (argR l'))
  rcases ok with ⟨r,t⟩|⟨r,t⟩
  · exact g.andYes l k (p.right f t) (q.right f r)
  · exact g.andYes l k (p.left f r) (q.left f t)

end Logic
#print axioms Logic.iffNo
#print axioms Logic.iffYes
end LTF.TOP3.Command
