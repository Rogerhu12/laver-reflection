import LTF.I.SignWorld

namespace LTF.I.Transport
open Laver.Arith
open LaverReflection (T F slot N plus inc both eitherF no arr eqn less iffF each someF)
open Endpoint Endpoint.Signs
open LTF.F.Internal

variable {n : Nat} {x y z a b c p q : T} {u v : World}

theorem propAt (hn : 5 ≤ n) (l : ST n p q) (s : ST n x a)
    (t : ST n y b) (e : ST n z c) :
    SF n (propositional p x y z) (propositional q a b c) := by
  apply all hn
  have i := high (n := n+1) n hn (by omega)
  apply conj
  · exact imp (eq t.more (code1 2 i)) (conj (mark l.more i e.more)
      (equiv (mark s.more t.more e.more) (neg (mark s.more i e.more))))
  · apply all (by omega)
    have j := high (n := n+2) (n+1) (by omega) (by omega)
    exact imp (eq t.more.more (code2 3 i.more j))
      (conj (mark l.more.more i.more e.more.more)
        (conj (mark l.more.more j e.more.more)
          (equiv (mark s.more.more t.more.more e.more.more)
            (imp (mark s.more.more i.more e.more.more) (mark s.more.more j e.more.more)))))

theorem binderAt {r f : T} (hn : 5 ≤ n) (w : WorldAt n u v) (lim : ST n r f)
    (l : ST n p q) (s : ST n x a) (t : ST n y b) (e : ST n z c) :
    SF n (binder u r p x y z) (binder v f q a b c) := by
  apply all hn
  apply all (by omega)
  have i := high (n := n+2) n hn (by omega)
  have j := high (n := n+2) (n+1) (by omega) (by omega)
  have m := high (n := n+3) (n+2) (by omega) (by omega)
  have d := high (n := n+4) (n+3) (by omega) (by omega)
  have g := mark s.more.more t.more.more e.more.more
  have h := updateAt (by omega) e.more.more.more.more i.more.more m.more d
  have hg := mark l.more.more.more.more j.more.more d
  have hs := mark s.more.more.more.more j.more.more d
  apply imp (eq t.more.more (code2 4 i j))
  apply conj
  · apply imp g
    apply all (by omega)
    apply imp (lt m lim.more.more.more)
    apply imp (w.dom (by omega) m)
    apply ex (by omega)
    exact conj h (conj hg hs)
  · apply imp (neg g)
    apply ex (by omega)
    apply conj (w.dom (by omega) m)
    apply ex (by omega)
    exact conj h (conj hg (neg hs))

theorem positiveAt (hn : 5 ≤ n) (w : WorldAt n u v) (h : ST n x a) (g : ST n y b) :
    SF n (positive u x y) (positive v a b) := by
  apply all hn
  apply ex (by omega)
  apply ex (by omega)
  have lim := high (n := n+5) n hn (by omega)
  have l := high (n := n+3) (n+1) (by omega) (by omega)
  have s := high (n := n+3) (n+2) (by omega) (by omega)
  apply conj (mark l h.more.more.more g.more.more.more)
  apply conj (mark s h.more.more.more g.more.more.more)
  apply all (by omega)
  apply all (by omega)
  have j := high (n := n+5) (n+3) (by omega) (by omega)
  have k := high (n := n+5) (n+4) (by omega) (by omega)
  have W := w.more.more.more.more.more
  exact imp (mark l.more.more j k)
    (conj (atomicAt (by omega) W s.more.more j k)
      (conj (propAt (by omega) l.more.more s.more.more j k)
        (binderAt (by omega) W lim l.more.more s.more.more j k)))

theorem bindsAt (hn : 5 ≤ n) (e : ST n x a) (d : ST n y b) (l : ST n z c) :
    SF n (binds x y z) (binds a b c) := by
  unfold binds
  apply conj
  · unfold SF A.Outer.suffix
    rw [A.Outer.tri_sub,e n (Nat.le_refl _),d n (Nat.le_refl _)]
    rfl
  · apply all hn
    apply all (by omega)
    have j := high (n := n+2) n hn (by omega)
    have k := high (n := n+2) (n+1) (by omega) (by omega)
    apply imp (eq d.more.more (add j (add k (numeral 1))))
    apply all (by omega)
    have t := high (n := n+3) (n+2) (by omega) (by omega)
    exact imp (read e.more.more.more j.more t)
      (valAt (by omega) l.more.more.more (add k.more (numeral 3)) t)

def lastSign (e d p : T) : F :=
  onNames fun w => someF fun v => both (binds e d v)
    (both (assignment w v) (positive w p v))

theorem lastAt (hn : 5 ≤ n) (e : ST n x a) (d : ST n y b) (l : ST n z c) :
    SF n (lastSign x y z) (lastSign a b c) := by
  unfold lastSign onNames
  apply all hn
  have i := add (add (low 0 (by decide) hn) (low 1 (by decide) hn)) (numeral 1)
  have j := high (n := n+1) n hn (by omega)
  apply imp
  · unfold SF
    rw [Trace.twice]
    apply congrArg (fun σ => datum.trial.sub σ)
    funext r
    refine Fin.cases (j _ (Nat.le_refl _)) (fun t => ?_) r
    refine Fin.cases (i.more _ (Nat.le_refl _)) (fun f => ?_) t
    exact low (2 - f.val) (by omega) (n := n+1) (by omega) _ (Nat.le_refl _)
  · apply ex (by omega)
    have k := high (n := n+2) (n+1) (by omega) (by omega)
    have W := (bottomAt (by omega) j i.more).more
    exact conj (bindsAt (by omega) e.more.more d.more.more k)
      (conj (assignmentAt (by omega) W k) (positiveAt (by omega) W l.more.more k))

end LTF.I.Transport
