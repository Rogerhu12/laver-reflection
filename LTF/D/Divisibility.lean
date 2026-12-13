import LTF.D.Products

namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (num var add mul)
variable {n : Nat} {Γ : Context n}

theorem divIntro {d z : Term n} (u : Term n) (h : Proof Γ (.eq z (mul d u))) :
    Proof Γ (dividesF d z) := by
  apply Proof.exI u
  simp only [Form.inst, Form.sub, Term.sub, unplug]
  exact h

theorem divLift (d z : Term n) :
    (dividesF d z).lift = dividesF d.lift z.lift := by
  simp only [dividesF, Form.lift, Form.ex, Form.sub, Term.sub, upTerm, shiftEq] <;> rfl

theorem zeroSummand (z y : Term n) :
    Proof Γ (.imp (.eq (add z y) (num 0)) (.eq z (num 0))) := by
  let p : Form (n+1) := .imp (.eq (add z.lift (var 0)) (num 0)) (.eq z.lift (num 0))
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, unplug]
      exact .intro (tr (sym (.base (.add0 z))) (.here _ _))
    · simp only [p, Form.sub, Term.sub, skeep]
      apply Proof.intro
      apply Proof.reductio (q := .eq (Laver.Arith.next (add z.lift (var 0))) (num 0))
      · exact tr (sym (.base (.addS z.lift (var 0)))) ((Proof.here _ _).more _)
      · exact .base (.nz _)
  have k := h.spec y
  simp only [p, Form.inst, Form.sub, Term.sub, unplug] at k
  exact k.closed

theorem pushMultiple (d z u : Term n) :
    Proof [] (.imp (dividesF d z) (dividesF d (add z (mul d u)))) := by
  apply Proof.intro
  refine Proof.exE (p := .eq z.lift (mul d.lift (var 0))) (.here _ _) ?_
  rw [divLift]
  exact divIntro (add (var 0) u.lift)
    (tr (addR (mul d.lift u.lift) (.here _ _)) (sym (mulAdd d.lift (var 0) u.lift)))

theorem splitForward (d z u v w : Term n)
    (e : Proof Γ (.eq (add z (mul d u)) (mul d v)))
    (h : Proof Γ (.eq v (add u w))) : Proof Γ (dividesF d z) := by
  have k := tr e (tr (mulL d h) (tr (mulAdd d u w) (addSwap (mul d u) (mul d w))))
  exact divIntro w ((cancelSum z (mul d w) (mul d u)).mp k)

theorem splitReverse (d z u v w : Term n)
    (e : Proof Γ (.eq (add z (mul d u)) (mul d v)))
    (h : Proof Γ (.eq u (add v w))) : Proof Γ (dividesF d z) := by
  have f := tr (mulL d h) (tr (mulAdd d v w) (addSwap (mul d v) (mul d w)))
  have k := tr (assoc z (mul d w) (mul d v))
    (tr (sym (addL z f)) (tr e (sym (zeroPlus (mul d v)))))
  have a := (cancelSum (add z (mul d w)) (num 0) (mul d v)).mp k
  exact divIntro (num 0) (tr ((zeroSummand z (mul d w)).mp a) (sym (.base (.mul0 d))))

theorem cancelMultiple (d z u v : Term n) :
    Proof [] (.imp (.eq (add z (mul d u)) (mul d v)) (dividesF d z)) := by
  let e := Form.eq (add z (mul d u)) (mul d v)
  let q := dividesF d z
  have f : Proof [e] (.imp (gapF u v) q) := by
    apply Proof.intro
    refine Proof.exE (p := .eq v.lift (add u.lift (var 0))) (.here _ _) ?_
    rw [show q.lift = dividesF d.lift z.lift from divLift d z]
    have he : Proof (raiseCtx [gapF u v,e]) e.lift :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [e, Form.lift, Form.sub, shiftEq, Term.lift] at he
    exact splitForward d.lift z.lift u.lift v.lift (var 0) (he.more _) (.here _ _)
  have g : Proof [e] (.imp (.lt v u) q) := by
    apply Proof.intro
    refine Proof.exE (.mp (.fst (.base (.ldef v u))) (.here _ _)) ?_
    rw [show q.lift = dividesF d.lift z.lift from divLift d z]
    have he : Proof (raiseCtx [.lt v u,e]) e.lift :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [e, Form.lift, Form.sub, shiftEq, Term.lift] at he
    exact splitReverse d.lift z.lift u.lift v.lift (Laver.Arith.next (var 0))
      (he.more _) (.here _ _)
  have no : Proof [.neg q,e] (.neg (.lt v u)) :=
    .negI (((g.more (.neg q)).more _).mp (.here _ _)) ((Proof.here (.neg q) [e]).more _)
  exact .intro (.reductio ((f.more _).mp ((gapOfNot u v).closed.mp no)) (.here _ _))

theorem pullMultiple (d z u : Term n) :
    Proof [] (.imp (dividesF d (add z (mul d u))) (dividesF d z)) := by
  apply Proof.intro
  refine Proof.exE (p := .eq (add z (mul d u)).lift (mul d.lift (var 0))) (.here _ _) ?_
  rw [divLift]
  exact (cancelMultiple d.lift z.lift u.lift (var 0)).closed.mp (.here _ _)

theorem divCongr {a b d : Term n} (h : Proof Γ (.eq a b)) (k : Proof Γ (dividesF d a)) :
    Proof Γ (dividesF d b) := by
  have rule := Proof.replace (dividesF d.lift (var 0)) h
  have e (t : Term n) : (dividesF d.lift (var 0)).inst t = dividesF d t := by
    simp only [dividesF, Form.inst, Form.ex, Form.sub, Term.sub, upTerm, unplug] <;> rfl
  rw [e, e] at rule
  exact rule k

theorem preserveDivisibility (d z u w : Term n) :
    Proof Γ (.iff (dividesF d z) (dividesF d (add z (mul (mul d w) u)))) := by
  have e : Proof Γ (.eq (add z (mul (mul d w) u)) (add z (mul d (mul w u)))) :=
    addL z (mulAssoc d w u)
  exact .pair (.intro (divCongr (sym (e.more _))
    ((pushMultiple d z (mul w u)).closed.mp (.here _ _))))
    (.intro ((pullMultiple d z (mul w u)).closed.mp (divCongr (e.more _) (.here _ _))))

end LTF.D.Internal
