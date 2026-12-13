import LTF.I.ArithmeticCopy

namespace LTF.I.Translate.Copy
open B.Fm
universe u
variable {U : Type u} (C : Copy U)

def raw (k a b : Nat) := A.Code.cons k (A.Code.cons a b)

/-- j is the *first* unused level. The output must be high and below
that frontier. No freshness is required of the initial set assignment. -/
def Value (a d j z p : Nat) :=
  ∃ (t : A.Tm d) (P : B.Fm), t.code = a ∧ P.code = p ∧
    ∀ (η : A.Env d) (s : Nat → U), C.Align η s → d ≤ j → 3 ≤ z → z < j+3 →
      (Holds C.mem s P ↔ s z = C.ν (t.eval η))

def Matrix (a d p : Nat) :=
  ∃ (t : A.Bd d) (P : B.Fm), t.code = a ∧ P.code = p ∧
    ∀ (η : A.Env d) (s : Nat → U), C.Align η s → (Holds C.mem s P ↔ t.eval η)

def Block (k a d p : Nat) :=
  ∃ P : B.Fm, P.code = p ∧ ∀ (η : A.Env d) (s : Nat → U),
    C.Align η s → (Holds C.mem s P ↔ Prefix k a η)

def Answer (a p : Nat) :=
  ∃ P : B.Fm, P.code = p ∧ ∀ s, Holds C.mem s P ↔ A.trSigma1 a 0

theorem variableAt (i l j z : Nat) :
    C.Value (raw 0 i 0) (l+(i+1)) j z (B.Fm.eq (l+3) z).code := by
  let v : Fin (l+(i+1)) := ⟨i,by omega⟩
  refine ⟨.var v, .eq (l+3) z,rfl,rfl,?_⟩
  intro η s h _ _ _
  change s (l+3) = s z ↔ s z = C.ν (η v)
  rw [h v l rfl, eq_comm]

theorem zeroAt (d j z : Nat) :
    C.Value (raw 1 0 0) d j z (bindName 0 z (B.nm 0 0)).code := by
  refine ⟨.zero,bindName 0 z (B.nm 0 0),rfl,rfl,?_⟩
  intro η s _ _ hz _
  rw [C.bindSat s (x := z) (i := 0) (by omega), B.holds_nm, C.zero]
  simp only [setAt, ↓reduceIte, A.Tm.eval]

variable {C} {a b d j z p q : Nat}

theorem successor (h : C.Value a d (j+1) (j+3) p) (z : Nat) :
    C.Value (raw 2 a 0) d j z (B.node 2 [B.node 4 [j+3,B.node 2 [
      B.node 2 [B.node 3 [p,B.node 2 [(bindName 0 (j+3)
        (bindName 1 z (B.succAt 0 1))).code]]]]]]) := by
  obtain ⟨t,P,rfl,rfl,hp⟩ := h
  refine ⟨t.succ, someAt (j+3) (both P (bindName 0 (j+3)
    (bindName 1 z (B.succAt 0 1)))),rfl,rfl,?_⟩
  intro η s hs hd hz hj
  rw [C.exSat]
  have step (x : U) :
      Holds C.mem (setAt s (j+3) x) (both P (bindName 0 (j+3)
        (bindName 1 z (B.succAt 0 1)))) ↔
      x = C.ν (t.eval η) ∧ B.IsSucc C.mem x (s z) := by
    rw [C.andSat, hp η _ (C.keep hs hd x) (by omega) (by omega) (by omega),
      C.bindSat _ (x := j+3) (i := 0) (by omega),
      C.bindSat _ (x := z) (i := 1) (by omega), B.holds_succAt]
    simp [setAt, show z ≠ 0 by omega, show z ≠ j+3 by omega]
  simp only [step, exists_eq_left, C.succ, A.Tm.eval]

def twoCode (j p q r : Nat) :=
  let neg (x : Nat) := B.node 2 [x]
  let bothC (x y : Nat) := neg (B.node 3 [x,neg y])
  let exC (i x : Nat) := neg (B.node 4 [i,neg x])
  exC (j+3) (exC (j+1+3) (bothC p (bothC q r)))

def twoFm (j : Nat) (P Q R : B.Fm) :=
  someAt (j+3) (someAt (j+1+3) (both P (both Q R)))

def puts (s : Nat → U) (j : Nat) (x y : U) :=
  setAt (setAt s (j+3) x) (j+1+3) y

theorem twoSat {t u : A.Tm d} {P Q : B.Fm}
    (hp : ∀ (η : A.Env d) (s : Nat → U), C.Align η s → d ≤ j+2 → 3 ≤ j+3 → j+3 < j+2+3 →
      (Holds C.mem s P ↔ s (j+3) = C.ν (t.eval η)))
    (hq : ∀ (η : A.Env d) (s : Nat → U), C.Align η s → d ≤ j+2 → 3 ≤ j+1+3 → j+1+3 < j+2+3 →
      (Holds C.mem s Q ↔ s (j+1+3) = C.ν (u.eval η)))
    (R : B.Fm) (η : A.Env d) (s : Nat → U) (hs : C.Align η s) (hd : d ≤ j) :
    Holds C.mem s (twoFm j P Q R) ↔
      Holds C.mem (puts s j (C.ν (t.eval η)) (C.ν (u.eval η))) R := by
  have step (x y : U) :
      Holds C.mem (puts s j x y) (both P (both Q R)) ↔
        x = C.ν (t.eval η) ∧ y = C.ν (u.eval η) ∧ Holds C.mem (puts s j x y) R := by
    have h : C.Align η (puts s j x y) :=
      C.keep (C.keep hs hd x) (j := j+1) (by omega) y
    rw [C.andSat,C.andSat,hp η _ h (by omega) (by omega) (by omega),
      hq η _ h (by omega) (by omega) (by omega)]
    simp [puts,setAt,show j+3 ≠ j+1+3 by omega]
  rw [twoFm, C.exSat]
  simp only [C.exSat]
  change (∃ x y, Holds C.mem (puts s j x y) (both P (both Q R))) ↔ _
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨rfl,rfl,hR⟩ := (step x y).mp h
    exact hR
  · exact fun h => ⟨_,_,(step _ _).mpr ⟨rfl,rfl,h⟩⟩

theorem operation {op : B.ArithGraph.Ternary} {f : Nat → Nat → Nat}
    (hf : Computes C.mem C.ν op f) (k : Nat)
    (mk : A.Tm d → A.Tm d → A.Tm d)
    (code : ∀ t u, (mk t u).code = raw k t.code u.code)
    (ev : ∀ t u η, (mk t u).eval η = f (t.eval η) (u.eval η))
    (left : C.Value a d (j+2) (j+3) p) (right : C.Value b d (j+2) (j+1+3) q)
    (z : Nat) :
    C.Value (raw k a b) d j z (twoCode j p q (bindName 0 (j+3)
      (bindName 1 (j+1+3) (bindName 2 z (graph op)))).code) := by
  obtain ⟨t,P,rfl,rfl,hp⟩ := left
  obtain ⟨u,Q,rfl,rfl,hq⟩ := right
  let R := bindName 0 (j+3) (bindName 1 (j+1+3) (bindName 2 z (graph op)))
  refine ⟨mk t u,twoFm j P Q R,code t u,rfl,?_⟩
  intro η s hs hd hz hj
  rw [twoSat hp hq R η s hs hd,ev]
  have hx : puts s j (C.ν (t.eval η)) (C.ν (u.eval η)) (j+3) = C.ν (t.eval η) := by
    simp [puts,setAt,show j+3 ≠ j+1+3 by omega]
  have hy : puts s j (C.ν (t.eval η)) (C.ν (u.eval η)) (j+1+3) = C.ν (u.eval η) :=
    if_pos rfl
  unfold R
  rw [C.opSat hf _ j z _ _ hz hx hy]
  simp [puts,setAt,show z ≠ j+1+3 by omega,show z ≠ j+3 by omega]

end LTF.I.Translate.Copy
