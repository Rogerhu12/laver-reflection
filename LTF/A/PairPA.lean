import LTF.A.Length
import LTF.A.Numerals

/-! Decoding the two components of a nonempty code, in the shared PA calculus. -/
namespace LTF.A.Outer.PairPA
open Laver.Arith
variable {n : Nat} {Γ : Context n} {s t : Term n}

private theorem ind (p : Form (n+1)) (t : Term n) (b : Proof Γ (p.inst (.num 0)))
    (k : Proof (p :: raiseCtx Γ) (p.sub (succSub n))) : Proof Γ (p.inst t) :=
  .spec (.mp (.mp (.base (.induction p)) b) (.gen (.intro k))) t

def dbl (x : Term n) : Term n := .mul (.num 2) x

private theorem addNext (x y : Term n) : Proof Γ (.eq (.add (next x) y) (next (.add x y))) := by
  let p : Form (n+1) := .eq (.add (next x.lift) (.var 0)) (next (.add x.lift (.var 0)))
  have b : Proof Γ (p.inst (.num 0)) := by
    simp only [p, Form.inst, Form.sub, next, Term.sub, lift_plug]
    exact trans (.base (.add0 _)) (symm (Order.congrS (.base (.add0 _))))
  have k : Proof (p :: raiseCtx Γ) (p.sub (succSub n)) := by
    have e (z : Term n) : z.lift.sub (succSub n) = z.lift := by
      rw [← term_shift, term_comp]; rfl
    simp only [p, Form.sub, next, Term.sub, e]
    exact trans (.base (.addS _ _))
      (trans (Order.congrS (.here _ _)) (symm (Order.congrS (.base (.addS _ _)))))
  have h := ind p y b k
  simp only [p, Form.inst, Form.sub, next, Term.sub, lift_plug] at h
  exact h

private theorem addAssoc (x y z : Term n) :
    Proof Γ (.eq (.add (.add x y) z) (.add x (.add y z))) := by
  let p : Form (n+1) := .eq (.add (.add x.lift y.lift) (.var 0)) (.add x.lift (.add y.lift (.var 0)))
  have b : Proof Γ (p.inst (.num 0)) := by
    simp only [p, Form.inst, Form.sub, Term.sub, lift_plug]
    exact trans (.base (.add0 _)) (symm (Order.congrAdd _ (.base (.add0 _))))
  have k : Proof (p :: raiseCtx Γ) (p.sub (succSub n)) := by
    have e (a : Term n) : a.lift.sub (succSub n) = a.lift := by
      rw [← term_shift, term_comp]; rfl
    simp only [p, Form.sub, Term.sub, e]
    exact trans (.base (.addS _ _)) (trans (Order.congrS (.here _ _))
      (trans (symm (.base (.addS _ _))) (Order.congrAdd _ (symm (.base (.addS _ _))))))
  have h := ind p z b k
  simp only [p, Form.inst, Form.sub, Term.sub, lift_plug] at h
  exact h

theorem dbl0 : Proof Γ (.eq (dbl (.num 0)) (.num 0)) := .base (.mul0 _)

theorem dblS (x : Term n) : Proof Γ (.eq (dbl (next x)) (next (next (dbl x)))) :=
  trans (.base (.mulS _ _)) (trans (Order.congrAdd _ (.base (.numeral 1))) (.base (.addS _ _)))

theorem dblCong (h : Proof Γ (.eq s t)) : Proof Γ (.eq (dbl s) (dbl t)) :=
  mulCong (.refl _) h

theorem dblAdd (x y : Term n) :
    Proof Γ (.eq (dbl (.add x y)) (.add (dbl x) (dbl y))) := by
  let p : Form (n+1) := .eq (dbl (.add x.lift (.var 0))) (.add (dbl x.lift) (dbl (.var 0)))
  have b : Proof Γ (p.inst (.num 0)) := by
    simp only [p, Form.inst, Form.sub, Term.sub, dbl, lift_plug]
    exact trans (dblCong (.base (.add0 _)))
      (symm (trans (Order.congrAdd _ dbl0) (.base (.add0 _))))
  have k : Proof (p :: raiseCtx Γ) (p.sub (succSub n)) := by
    have e : x.lift.sub (succSub n) = x.lift := by rw [← term_shift, term_comp]; rfl
    simp only [p, Form.sub, Term.sub, dbl, e]
    exact trans (dblCong (.base (.addS _ _))) (trans (.base (.mulS _ _))
      (trans (addCong (.here _ _) (.refl _))
        (trans (addAssoc _ _ _) (Order.congrAdd _ (symm (.base (.mulS _ _)))))))
  have h := ind p y b k
  simp only [p, Form.inst, Form.sub, Term.sub, dbl, lift_plug] at h
  exact h

private theorem dblEq (x : Term n) : Proof Γ (.eq (dbl x) (.add x x)) := by
  let p : Form (n+1) := .eq (dbl (.var 0)) (.add (.var 0) (.var 0))
  exact ind p x (trans dbl0 (symm (.base (.add0 _))))
    (trans (dblS _) (trans (Order.congrS (Order.congrS (.here _ _)))
      (symm (trans (.base (.addS _ _)) (Order.congrS (addNext _ _))))))

private theorem oneMul (x : Term n) : Proof Γ (.eq (.mul (.num 1) x) x) := by
  let p : Form (n+1) := .eq (.mul (.num 1) (.var 0)) (.var 0)
  exact ind p x (.base (.mul0 _)) (trans (.base (.mulS _ _)) (Order.congrS (.here _ _)))

private theorem mulTwo (x : Term n) : Proof Γ (.eq (.mul x (.num 2)) (dbl x)) := by
  have e : Proof Γ (.eq (.mul x (.num 1)) x) :=
    trans (mulCong (.refl _) (.base (.numeral 0)))
      (trans (.base (.mulS _ _)) (trans (addCong (.base (.mul0 _)) (.refl _)) (Order.zeroAdd _)))
  exact trans (mulCong (.refl _) (.base (.numeral 1)))
    (trans (.base (.mulS _ _)) (trans (addCong e (.refl _)) (symm (dblEq _))))

private theorem mulDbl (x y : Term n) :
    Proof Γ (.eq (.mul (dbl x) y) (dbl (.mul x y))) := by
  let p : Form (n+1) := .eq (.mul (dbl x.lift) (.var 0)) (dbl (.mul x.lift (.var 0)))
  have b : Proof Γ (p.inst (.num 0)) := by
    simp only [p, Form.inst, Form.sub, Term.sub, dbl, lift_plug]
    exact trans (.base (.mul0 _)) (symm (trans (dblCong (.base (.mul0 _))) dbl0))
  have k : Proof (p :: raiseCtx Γ) (p.sub (succSub n)) := by
    have e : x.lift.sub (succSub n) = x.lift := by rw [← term_shift, term_comp]; rfl
    simp only [p, Form.sub, Term.sub, dbl, e]
    exact trans (.base (.mulS _ _)) (trans (addCong (.here _ _) (.refl _))
      (symm (trans (dblCong (.base (.mulS _ _))) (dblAdd _ _))))
  have h := ind p y b k
  simp only [p, Form.inst, Form.sub, Term.sub, dbl, lift_plug] at h
  exact h

theorem cons0 (y : Term n) : Proof Γ (.eq (consT (.num 0) y) (next (dbl y))) :=
  trans (mulCong (.base (.pow0 _)) (.refl _)) (oneMul _)

theorem consS (x y : Term n) : Proof Γ (.eq (consT (next x) y) (dbl (consT x y))) :=
  trans (mulCong (trans (.base (.powS _ _)) (mulTwo _)) (.refl _)) (mulDbl _ _)

private theorem indAll {p : Form (n+1)} (b : Proof Γ (p.inst (.num 0)))
    (k : Proof (p :: raiseCtx Γ) (p.sub (succSub n))) : Proof Γ (.all p) :=
  .mp (.mp (.base (.induction p)) b) (.gen (.intro k))

private theorem casesAll {p : Form (n+1)} (b : Proof Γ (p.inst (.num 0)))
    (k : Proof (raiseCtx Γ) (p.sub (succSub n))) : Proof Γ (.all p) :=
  indAll b (k.more p)

private theorem cancel (h : Proof Γ (.eq (next s) (next t))) : Proof Γ (.eq s t) :=
  .mp (.base (.inj _ _)) h

private def cmp (x y : Term n) : Form n :=
  .and (.imp (.eq (dbl x) (dbl y)) (.eq x y)) (.neg (.eq (next (dbl x)) (dbl y)))

private theorem cmp00 : Proof Γ (cmp (.num 0) (.num 0)) :=
  .pair (.intro (.refl _)) (.negI (trans (.here _ _) dbl0) (.base (.nz _)))

private theorem cmpS0 (x : Term n) : Proof Γ (cmp (next x) (.num 0)) :=
  .pair (.intro (Order.absurd (trans (symm (dblS x)) (trans (.here _ _) dbl0)) (.base (.nz _))))
    (.negI (trans (.here _ _) dbl0) (.base (.nz _)))

private theorem cmp0S (y : Term n) : Proof Γ (cmp (.num 0) (next y)) :=
  .pair (.intro (Order.absurd (trans (symm (dblS y)) (trans (symm (.here _ _)) dbl0)) (.base (.nz _))))
    (.negI (trans (cancel (trans (symm (dblS y)) (symm (.here _ _)))) dbl0) (.base (.nz _)))

private theorem cmpSS {x y : Term n} (h : Proof Γ (cmp x y)) :
    Proof Γ (cmp (next x) (next y)) := by
  apply Proof.pair
  · exact .intro (Order.congrS (.mp ((Proof.fst h).more _) (cancel (cancel
      (trans (symm (dblS x)) (trans (.here _ _) (dblS y)))))))
  · exact .negI (cancel (cancel
      (trans (symm (Order.congrS (dblS x))) (trans (.here _ _) (dblS y))))) ((Proof.snd h).more _)

private theorem cmpAll : PA (.all (.all (cmp (.var 1) (.var 0)))) := by
  apply indAll
  · change PA (.all (cmp (.num 0) (.var 0)))
    exact casesAll cmp00 (cmp0S (.var 0))
  · change Proof [.all (cmp (.var 1) (.var 0))] (.all (cmp (next (.var 1)) (.var 0)))
    apply casesAll
    · exact cmpS0 (.var 0)
    · exact cmpSS (x := .var 1) (y := .var 0) (.fresh (Proof.here _ []))

private theorem compare (x y : Term n) : Proof Γ (cmp x y) := by
  have k : Proof [] (cmp (.var 1) (.var (0 : Fin 2))) := cmpAll.fresh.fresh
  have e := proof_sub k (show Laver.Arith.Sub 2 n from Fin.cases y (fun _ => x))
  exact e.closed

theorem dblInjective (h : Proof Γ (.eq (dbl s) (dbl t))) : Proof Γ (.eq s t) :=
  .mp (.fst (compare s t)) h

theorem oddEven (x y : Term n) : Proof Γ (.neg (.eq (next (dbl x)) (dbl y))) :=
  .snd (compare x y)

private def recover (x y z w : Term n) : Form n :=
  .imp (.eq (consT x y) (consT z w)) (.and (.eq x z) (.eq y w))

private theorem recover00 (y w : Term n) : Proof Γ (recover (.num 0) y (.num 0) w) :=
  .intro (.pair (.refl _) (dblInjective (cancel
     (trans (symm (cons0 y)) (trans (.here _ _) (cons0 w))))))

private theorem recover0S (y z w : Term n) : Proof Γ (recover (.num 0) y (next z) w) :=
  .intro (Order.absurd (trans (symm (cons0 y)) (trans (.here _ _) (consS z w)))
    (oddEven _ _))

private theorem recoverS0 (x y w : Term n) : Proof Γ (recover (next x) y (.num 0) w) :=
  .intro (Order.absurd (trans (symm (cons0 w)) (trans (symm (.here _ _)) (consS x y)))
    (oddEven _ _))

private theorem recoverSS {x y z w : Term n} (ih : Proof Γ (recover x y z w)) :
    Proof Γ (recover (next x) y (next z) w) := by
  apply Proof.intro
  have e := Proof.here (.eq (consT (next x) y) (consT (next z) w)) Γ
  have k := Proof.mp (ih.more _) (dblInjective (trans (symm (consS x y)) (trans e (consS z w))))
  exact .pair (Order.congrS (.fst k)) (.snd k)

/-- Quantifier order is y, w, x, z so the induction hypothesis on x
still quantifies over z. -/
theorem recoverAll :
    PA (.all (.all (.all (.all
      (.imp (.eq (consT (.var 1) (.var 3)) (consT (.var 0) (.var 2)))
        (.and (.eq (.var 1) (.var 0)) (.eq (.var 3) (.var 2)))))))) := by
  apply Proof.gen
  apply Proof.gen
  apply indAll
  · change Proof ([] : Context 2) (.all (recover (.num 0) (.var 2) (.var 0) (.var 1)))
    apply casesAll
    · exact recover00 (.var 1) (.var 0)
    · exact recover0S (.var 2) (.var 0) (.var 1)
  · change Proof ([.all (recover (.var 1) (.var 3) (.var 0) (.var 2))] : Context 3)
      (.all (recover (next (.var 1)) (.var 3) (.var 0) (.var 2)))
    apply casesAll
    · exact recoverS0 (.var 0) (.var 2) (.var 1)
    · exact recoverSS (x := .var 1) (y := .var 3) (z := .var 0) (w := .var 2)
        (.fresh (Proof.here _ []))

/-- Simultaneous recovery of head and tail, uniformly for open terms. -/
theorem injective (x y z w : Term n) (h : Proof Γ (.eq (consT x y) (consT z w))) :
    Proof Γ (.and (.eq x z) (.eq y w)) := by
  have k : Proof ([] : Context 4) (recover (.var 1) (.var 3) (.var 0) (.var 2)) :=
    recoverAll.fresh.fresh.fresh.fresh
  let σ : Laver.Arith.Sub 4 n := Fin.cases z (fun i => Fin.cases x
    (fun j => Fin.cases w (fun _ => y) j) i)
  exact .mp (proof_sub k σ).closed h

private theorem nz0 (y : Term n) : Proof Γ (.neg (.eq (consT (.num 0) y) (.num 0))) :=
  .negI (trans (symm (cons0 y)) (.here _ _)) (.base (.nz _))

private theorem nzS {x y : Term n} (ih : Proof Γ (.neg (.eq (consT x y) (.num 0)))) :
    Proof Γ (.neg (.eq (consT (next x) y) (.num 0))) :=
  .negI (dblInjective (trans (symm (consS x y)) (trans (.here _ _) (symm dbl0)))) (ih.more _)

theorem nzAll : PA (.all (.all (.neg (.eq (consT (.var 0) (.var 1)) (.num 0))))) := by
  apply Proof.gen
  apply indAll
  · exact nz0 (.var 0)
  · exact nzS (x := .var 0) (y := .var 1) (.here _ _)

/-- A coded cons is disjoint from the empty list. -/
theorem nonzero (x y : Term n) : Proof Γ (.neg (.eq (consT x y) (.num 0))) := by
  have k : Proof ([] : Context 2) (.neg (.eq (consT (.var 0) (.var 1)) (.num 0))) :=
    nzAll.fresh.fresh
  exact (proof_sub k (show Laver.Arith.Sub 2 n from Fin.cases x (fun _ => y))).closed

end LTF.A.Outer.PairPA
