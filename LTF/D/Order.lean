import LT.Reflection

/-! Derivations in the arithmetic calculus. No appeal to soundness. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num add)

variable {n m : Nat} {Γ : Context n} {a b c : Term n}

theorem unplug (t u : Term n) : t.lift.sub (Sub.plug u) = t := by
  induction t <;> simp_all [Term.lift, Term.sub, Sub.plug]

theorem shiftEq (t : Term n) : t.sub (Sub.shift n) = t.lift := by
  induction t <;> simp_all [Term.lift, Term.sub, Sub.shift]

theorem skeep (t : Term n) : t.lift.sub (succSub n) = t.lift := by
  induction t <;> simp_all [Term.lift, Term.sub, succSub]

theorem upTerm (t : Term n) (σ : Sub n m) : t.lift.sub σ.up = (t.sub σ).lift := by
  induction t <;> simp_all [Term.lift, Term.sub, Sub.up]

theorem sym (h : Proof Γ (.eq a b)) : Proof Γ (.eq b a) := by
  have k := Proof.replace (.eq (var 0) a.lift) h
  simp only [Form.inst, Form.sub, Term.sub, unplug] at k
  exact k (.refl a)

theorem tr (h : Proof Γ (.eq a b)) (g : Proof Γ (.eq b c)) : Proof Γ (.eq a c) := by
  have k := Proof.replace (.eq a.lift (var 0)) g
  simp only [Form.inst, Form.sub, Term.sub, unplug] at k
  exact k h

theorem addL (x : Term n) (h : Proof Γ (.eq a b)) : Proof Γ (.eq (add x a) (add x b)) := by
  have k := Proof.replace (.eq (add x.lift a.lift) (add x.lift (var 0))) h
  simp only [Form.inst, Form.sub, Term.sub, unplug] at k
  exact k (.refl _)

theorem addR (x : Term n) (h : Proof Γ (.eq a b)) : Proof Γ (.eq (add a x) (add b x)) := by
  have k := Proof.replace (.eq (add a.lift x.lift) (add (var 0) x.lift)) h
  simp only [Form.inst, Form.sub, Term.sub, unplug] at k
  exact k (.refl _)

def assocF (x y : Term n) : Form (n+1) :=
  .eq (add (add x.lift y.lift) (var 0)) (add x.lift (add y.lift (var 0)))

theorem assoc (x y z : Term n) : Proof Γ (.eq (add (add x y) z) (add x (add y z))) := by
  have h : Proof [] (.all (assocF x y)) := by
    refine .mp (.mp (.base (.induction (assocF x y))) ?_) (.gen (.intro ?_))
    · simp only [assocF, Form.inst, Form.sub, Term.sub, unplug]
      exact tr (.base (.add0 _)) (sym (addL x (.base (.add0 y))))
    · have ih := Proof.here (assocF x y) []
      simp only [assocF, Form.sub, Term.sub, skeep]
      exact tr (.base (.addS (add x.lift y.lift) (var 0))) (tr (addR (num 1) ih)
        (tr (sym (.base (.addS x.lift (add y.lift (var 0)))))
          (sym (addL x.lift (.base (.addS y.lift (var 0)))))))
  have k := h.spec z
  simp only [assocF, Form.inst, Form.sub, Term.sub, unplug] at k
  exact k.closed

theorem closeGap (x y z u v : Term n)
    (h : Proof Γ (.eq y (add x u)))
    (k : Proof Γ (.eq z (add y (Laver.Arith.next v)))) : Proof Γ (.lt x z) := by
  apply Proof.mp (Proof.snd (Proof.base (Peano.ldef x z)))
  apply Proof.exI (add u v)
  simp only [Form.inst, Form.sub, Term.sub, unplug, Laver.Arith.next]
  exact tr k (tr (addR (Laver.Arith.next v) h)
    (tr (assoc x u (Laver.Arith.next v)) (addL x (.base (.addS u v)))))

theorem ltImp (x y z : Term n) : Proof [] (.imp (.lt x y) (.imp (.lt y z) (.lt x z))) := by
  apply Proof.intro
  apply Proof.intro
  have h := (Proof.here (.lt x y) []).more (.lt y z)
  refine Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef x y))) h) ?_
  simp only [raiseCtx, List.map, Form.lift, Form.sub, shiftEq]
  have k := (Proof.here (.lt y.lift z.lift) [.lt x.lift y.lift]).more
    (.eq y.lift (add x.lift (Laver.Arith.next (var 0))))
  refine Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef y.lift z.lift))) k) ?_
  simp only [raiseCtx, List.map, Form.lift, Form.sub, shiftEq]
  exact closeGap x.lift.lift y.lift.lift z.lift.lift (Laver.Arith.next (var 1)) (var 0)
    (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (.here _ _)

theorem ltTrans (h : Proof Γ (.lt a b)) (k : Proof Γ (.lt b c)) : Proof Γ (.lt a c) :=
  .mp (.mp (ltImp a b c).closed h) k

theorem ltLast (x y z : Term n) :
    Proof [] (.imp (.lt x (Laver.Arith.next y)) (.imp (.lt y z) (.lt x z))) := by
  apply Proof.intro
  apply Proof.intro
  have h := (Proof.here (.lt x (Laver.Arith.next y)) []).more (.lt y z)
  refine Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef x (Laver.Arith.next y)))) h) ?_
  simp only [raiseCtx, List.map, Form.lift, Form.sub, shiftEq]
  have k := (Proof.here (.lt y.lift z.lift) [.lt x.lift (Laver.Arith.next y.lift)]).more
    (.eq (Laver.Arith.next y.lift) (add x.lift (Laver.Arith.next (var 0))))
  refine Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef y.lift z.lift))) k) ?_
  simp only [raiseCtx, List.map, Form.lift, Form.sub, shiftEq]
  refine closeGap x.lift.lift y.lift.lift z.lift.lift (var 1) (var 0) ?_ (.here _ _)
  apply Proof.mp (Proof.base (.inj y.lift.lift (add x.lift.lift (var 1))))
  exact tr (b := add x.lift.lift (Laver.Arith.next (var 1))) (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (.base (.addS x.lift.lift (var 1)))

def below (x : Term n) (R : Form (n+1)) : Form n :=
  .all (.imp (.lt (var 0) x.lift) R)

theorem restrictImp (x y : Term n) (R : Form (n+1)) : Proof []
    (.imp (.lt x y) (.imp (below y R) (below (Laver.Arith.next x) R))) := by
  apply Proof.intro
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  have b' : Proof (raiseCtx [below y R,.lt x y]) (.lt x.lift y.lift) := by
    have hh : Proof (raiseCtx [below y R,.lt x y]) (Form.lt x y).lift :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simpa only [Form.lift, Form.sub, shiftEq] using hh
  have k := Proof.fresh (Proof.here (below y R) [.lt x y])
  exact .mp (k.more _) (.mp (.mp (ltLast (var 0) x.lift y.lift).closed (.here _ _)) (b'.more _))

theorem specializeBelow {t : Term n} {R : Form (n+1)}
    (h : Proof Γ (below b R)) (ht : Proof Γ (.lt t b)) : Proof Γ (R.inst t) := by
  have k := h.spec t
  change Proof Γ (.imp (.lt t (b.lift.sub (Sub.plug t))) (R.inst t)) at k
  rw [unplug] at k
  exact k.mp ht

/-- For a zero-step walk, being an endpoint means equality with b.
Minimality is expressed by an additive gap to every endpoint. -/
def leastZeroF (b e : Term n) : Form n :=
  .and (.eq e b) (.all (.imp (.eq (var 0) b.lift)
    (.ex (.eq (var 1) (add e.lift.lift (var 0))))))

theorem zeroLeast (b : Term n) : Proof [] (leastZeroF b b) := by
  refine .pair (.refl b) (.gen (.intro ?_))
  apply Proof.exI (num 0)
  change Proof [Form.eq (var 0) b.lift]
    (.eq (var 0) (add (b.lift.lift.sub (Sub.plug (num 0))) (num 0)))
  rw [unplug]
  exact tr (.here _ _) (sym (.base (.add0 _)))

def fitsZeroF (b t : Term n) : Form n :=
  .ex (.and (leastZeroF b.lift (var 0)) (.lt (var 0) t.lift))

theorem fitsZero {top t : Term n} (hb : Proof Γ (.lt b top))
    (ht : Proof Γ (.lt top t)) : Proof Γ (fitsZeroF b t) := by
  unfold fitsZeroF
  apply Proof.exI b
  have h : (leastZeroF b.lift (var 0)).inst b = leastZeroF b b := by
    simp only [leastZeroF, Form.inst, Form.and, Form.ex, Form.sub, Term.sub, upTerm, unplug] <;> rfl
  change Proof Γ (.and ((leastZeroF b.lift (var 0)).inst b) (.lt b (t.lift.sub (Sub.plug b))))
  rw [h, unplug]
  exact .pair (zeroLeast b).closed (ltTrans hb ht)

def zeroSentence : Form 0 :=
  .all (.all (.all (.imp (.lt (var 2) (var 1))
    (.imp (.lt (var 1) (var 0)) (fitsZeroF (var 2) (var 0))))))

theorem zeroProof : PA zeroSentence :=
  .gen (.gen (.gen (.intro (.intro (fitsZero (top := var 1)
    (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (.here _ _))))))

end LTF.D.Internal
