import LTF.RULES.RawValues

/-! Free-name tests for arbitrary internal codes. The propagation and
absence lemmas refer to the original Raw.free program. -/
namespace LTF.RULES.RawTree
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRun RawAccess
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (Absent)

variable {M : Type} [Ops M] [IsPA M]
variable {a b c d : B.Raw.A} {e u v z : M}

private theorem runYes (ha : Runs a e u) (hb : Runs b e v)
    (eq : u = v) (hc : Runs c e z) : Runs (.ite a b c d) e z :=
  ifIff.mpr ⟨u,ha,v,hb,.inl ⟨eq,hc⟩⟩

private theorem runNo (ha : Runs a e u) (hb : Runs b e v)
    (ne : u ≠ v) (hd : Runs d e z) : Runs (.ite a b c d) e z :=
  ifIff.mpr ⟨u,ha,v,hb,.inr ⟨ne,hd⟩⟩

private theorem tagYes (k : Nat) (hk : Runs a e (num k))
    (hc : Runs c e z) : Runs (.ite a (.lit k) c d) e z :=
  runYes hk (show Runs (.lit k) e (num k) from rfl) rfl hc

private theorem tagNo (k j : Nat) (ne : k ≠ j) (hk : Runs a e (num k))
    (hd : Runs d e z) : Runs (.ite a (.lit j) c d) e z :=
  runNo hk (show Runs (.lit j) e (num j) from rfl)
    (fun h => ne (num_inj.mp h)) hd

private theorem muxIn0 {t0 t1 t2 t3 t4 : B.Raw.A}
    (hk : Runs a e (num 0)) (h : Runs t0 e z) :
    Runs (mux a t0 t1 t2 t3 t4) e z := tagYes 0 hk h
private theorem muxIn1 {t0 t1 t2 t3 t4 : B.Raw.A}
    (hk : Runs a e (num 1)) (h : Runs t1 e z) :
    Runs (mux a t0 t1 t2 t3 t4) e z :=
  tagNo 1 0 (by decide) hk (tagYes 1 hk h)
private theorem muxIn2 {t0 t1 t2 t3 t4 : B.Raw.A}
    (hk : Runs a e (num 2)) (h : Runs t2 e z) :
    Runs (mux a t0 t1 t2 t3 t4) e z :=
  tagNo 2 0 (by decide) hk (tagNo 2 1 (by decide) hk (tagYes 2 hk h))
private theorem muxIn3 {t0 t1 t2 t3 t4 : B.Raw.A}
    (hk : Runs a e (num 3)) (h : Runs t3 e z) :
    Runs (mux a t0 t1 t2 t3 t4) e z :=
  tagNo 3 0 (by decide) hk (tagNo 3 1 (by decide) hk
    (tagNo 3 2 (by decide) hk (tagYes 3 hk h)))
private theorem muxIn4 {t0 t1 t2 t3 t4 : B.Raw.A}
    (hk : Runs a e (num 4)) (h : Runs t4 e z) :
    Runs (mux a t0 t1 t2 t3 t4) e z :=
  tagNo 4 0 (by decide) hk (tagNo 4 1 (by decide) hk
    (tagNo 4 2 (by decide) hk (tagNo 4 3 (by decide) hk h)))

private theorem sameIn (ha : Runs a e u) (hb : Runs b e v) (eq : u = v) :
    Runs (same a b) e (num 1) :=
  runYes ha hb eq (show Runs (.lit 1) e (num 1) from rfl)
private theorem diffIn (ha : Runs a e u) (hb : Runs b e v) (ne : u ≠ v) :
    Runs (diff a b) e (num 1) :=
  runNo ha hb ne (show Runs (.lit 1) e (num 1) from rfl)
private theorem eitherInLeft (ha : Runs a e (num 1)) :
    Runs (either a b) e (num 1) :=
  tagYes 1 ha (show Runs (.lit 1) e (num 1) from rfl)
private theorem eitherInRight (hb : Runs b e (num 1)) :
    Runs (either a b) e (num 1) := by
  obtain ⟨u,hu⟩ := RawRun.total a e
  by_cases eq : u = num 1
  · exact runYes hu (show Runs (.lit 1) e (num 1) from rfl) eq rfl
  · exact runNo hu (show Runs (.lit 1) e (num 1) from rfl) eq hb
private theorem bothIn (ha : Runs a e (num 1)) (hb : Runs b e (num 1)) :
    Runs (both a b) e (num 1) := tagYes 1 ha hb

private theorem freeAtomic (k : Nat) (kind : k = 0 ∨ k = 1)
    (x i j : M) (occurs : x = i ∨ x = j) :
    Runs B.Raw.free (pair x (atom k i j)) (num 1) := by
  obtain ⟨u,hu⟩ := RawRun.total B.Raw.free (pair x i)
  obtain ⟨v,hv⟩ := RawRun.total B.Raw.free (pair x j)
  apply freeRun
  refine RawFold.Graph.step (nonzero _ _) (atomLeft k i j) (atomRight k i j)
    (freeGraph hu) (freeGraph hv) ?_
  have hx := frameParameter x (atom k i j) u v
  have hn := frameNode x (atom k i j) u v
  have hi := RawFold.leftFrom hn (atomLeft k i j)
  have hj := RawFold.rightFrom hn (atomRight k i j)
  have hit : Runs (either (same B.Raw.A.id.hd (left nodeP))
      (same B.Raw.A.id.hd (right nodeP))) (frame x (atom k i j) u v) (num 1) := by
    rcases occurs with eq | eq
    · exact eitherInLeft (sameIn hx hi eq)
    · exact eitherInRight (sameIn hx hj eq)
  change Runs (mux nodeP.hd _ _ _ _ _) (frame x (atom k i j) u v) (num 1)
  rcases kind with rfl | rfl
  · exact muxIn0 (head hn) hit
  · exact muxIn1 (head hn) hit

theorem freeEqLeft (x j : M) :
    Runs B.Raw.free (pair x (atom 0 x j)) (num 1) :=
  freeAtomic 0 (.inl rfl) x x j (.inl rfl)
theorem freeEqRight (x i : M) :
    Runs B.Raw.free (pair x (atom 0 i x)) (num 1) :=
  freeAtomic 0 (.inl rfl) x i x (.inr rfl)
theorem freeMemLeft (x j : M) :
    Runs B.Raw.free (pair x (atom 1 x j)) (num 1) :=
  freeAtomic 1 (.inr rfl) x x j (.inl rfl)
theorem freeMemRight (x i : M) :
    Runs B.Raw.free (pair x (atom 1 i x)) (num 1) :=
  freeAtomic 1 (.inr rfl) x i x (.inr rfl)

variable {x i n m : M}

theorem freeNeg (h : Runs B.Raw.free (pair x n) (num 1)) :
    Runs B.Raw.free (pair x (negCode n)) (num 1) := by
  apply freeRun
  refine RawFold.Graph.step (nonzero _ _) (negLeft n) (negRight n)
    (freeGraph h) (RawFold.Graph.zero freeStep x) ?_
  exact muxIn2 (head (frameNode x (negCode n) (num 1) (num 0)))
    (frameFirst x (negCode n) (num 1) (num 0))

theorem freeImpLeft (h : Runs B.Raw.free (pair x n) (num 1)) :
    Runs B.Raw.free (pair x (atom 3 n m)) (num 1) := by
  obtain ⟨v,hv⟩ := RawRun.total B.Raw.free (pair x m)
  apply freeRun
  refine RawFold.Graph.step (nonzero _ _) (atomLeft 3 n m) (atomRight 3 n m)
    (freeGraph h) (freeGraph hv) ?_
  exact muxIn3 (head (frameNode x (atom 3 n m) (num 1) v))
    (eitherInLeft (frameFirst x (atom 3 n m) (num 1) v))

theorem freeImpRight (h : Runs B.Raw.free (pair x m) (num 1)) :
    Runs B.Raw.free (pair x (atom 3 n m)) (num 1) := by
  obtain ⟨u,hu⟩ := RawRun.total B.Raw.free (pair x n)
  apply freeRun
  refine RawFold.Graph.step (nonzero _ _) (atomLeft 3 n m) (atomRight 3 n m)
    (freeGraph hu) (freeGraph h) ?_
  exact muxIn3 (head (frameNode x (atom 3 n m) u (num 1)))
    (eitherInRight (frameSecond x (atom 3 n m) u (num 1)))

theorem freeAll (ne : i ≠ x) (h : Runs B.Raw.free (pair x n) (num 1)) :
    Runs B.Raw.free (pair x (atom 4 i n)) (num 1) := by
  obtain ⟨u,hu⟩ := RawRun.total B.Raw.free (pair x i)
  apply freeRun
  refine RawFold.Graph.step (nonzero _ _) (atomLeft 4 i n) (atomRight 4 i n)
    (freeGraph hu) (freeGraph h) ?_
  exact muxIn4 (head (frameNode x (atom 4 i n) u (num 1)))
    (bothIn (diffIn (frameParameter x (atom 4 i n) u (num 1))
      (RawFold.leftFrom (frameNode x (atom 4 i n) u (num 1)) (atomLeft 4 i n))
      (Ne.symm ne)) (frameSecond x (atom 4 i n) u (num 1)))

private theorem iteBoolean {a b c d : B.Raw.A} {e : M}
    (hc : ∀ y, Runs c e y → y = num 0 ∨ y = num 1)
    (hd : ∀ y, Runs d e y → y = num 0 ∨ y = num 1) :
    ∀ y, Runs (.ite a b c d) e y → y = num 0 ∨ y = num 1 := by
  intro y h
  obtain ⟨u,_,v,_,h⟩ := ifIff.mp h
  exact h.elim (fun q => hc y q.2) (fun q => hd y q.2)

private theorem freeStepBoolean (x n u v y : M)
    (hu : u = num 0 ∨ u = num 1) (hv : v = num 0 ∨ v = num 1)
    (h : Runs freeStep (frame x n u v) y) : y = num 0 ∨ y = num 1 := by
  have zero : ∀ y, Runs (.lit 0) (frame x n u v) y →
      y = num 0 ∨ y = num 1 := fun _ q => .inl (runLit q)
  have one : ∀ y, Runs (.lit 1) (frame x n u v) y →
      y = num 0 ∨ y = num 1 := fun _ q => .inr (runLit q)
  have first : ∀ y, Runs firstP (frame x n u v) y →
      y = num 0 ∨ y = num 1 := by
    intro y q
    rw [RawRun.unique q (frameFirst x n u v)]
    exact hu
  have second : ∀ y, Runs secondP (frame x n u v) y →
      y = num 0 ∨ y = num 1 := by
    intro y q
    rw [RawRun.unique q (frameSecond x n u v)]
    exact hv
  exact iteBoolean (iteBoolean one (iteBoolean one zero))
    (iteBoolean (iteBoolean one (iteBoolean one zero))
      (iteBoolean first (iteBoolean (iteBoolean one second)
        (iteBoolean second zero)))) y h

theorem freeBoolean {x n y : M} (h : Runs B.Raw.free (pair x n) y) :
    y = num 0 ∨ y = num 1 := by
  have dp : Definable₂ (fun (_ z : M) => z = num 0 ∨ z = num 1) := by
    unfold Definable₂
    definable
  rw [freeLayout] at h
  exact RawFold.invariant B.Raw.A.id.hd B.Raw.A.id.tl freeStep
    (fun _ z => z = num 0 ∨ z = num 1) dp x (.inl rfl)
    (fun n _ _ u v y _ _ _ hu hv run => freeStepBoolean x n u v y hu hv run)
    (head (show Runs B.Raw.A.id (pair x n) (pair x n) from rfl))
    (tail (show Runs B.Raw.A.id (pair x n) (pair x n) from rfl)) h

theorem absentNotFree (h : Absent x n) :
    ¬ Runs B.Raw.free (pair x n) (num 1) := by
  intro f
  have bad : (0 : Nat) = 1 := num_inj.mp (RawRun.unique h f)
  omega

theorem absentOfNotFree (h : ¬ Runs B.Raw.free (pair x n) (num 1)) : Absent x n := by
  obtain ⟨u,hu⟩ := RawRun.total B.Raw.free (pair x n)
  rcases freeBoolean hu with eq | eq
  · rwa [eq] at hu
  · exact (h (eq ▸ hu)).elim

theorem absentEq (h : Absent x (atom 0 i n)) : x ≠ i ∧ x ≠ n := by
  constructor
  · intro eq
    subst i
    exact absentNotFree h (freeEqLeft x n)
  · intro eq
    subst n
    exact absentNotFree h (freeEqRight x i)

theorem absentMem (h : Absent x (atom 1 i n)) : x ≠ i ∧ x ≠ n := by
  constructor
  · intro eq
    subst i
    exact absentNotFree h (freeMemLeft x n)
  · intro eq
    subst n
    exact absentNotFree h (freeMemRight x i)

theorem absentNeg (h : Absent x (negCode n)) : Absent x n :=
  absentOfNotFree (fun f => absentNotFree h (freeNeg f))

theorem absentImp (h : Absent x (atom 3 n m)) : Absent x n ∧ Absent x m :=
  ⟨absentOfNotFree (fun f => absentNotFree h (freeImpLeft f)),
    absentOfNotFree (fun f => absentNotFree h (freeImpRight f))⟩

theorem absentAll (ne : i ≠ x) (h : Absent x (atom 4 i n)) : Absent x n :=
  absentOfNotFree (fun f => absentNotFree h (freeAll ne f))

#print axioms freeNeg
#print axioms freeAll
#print axioms freeBoolean
#print axioms absentImp
end LTF.RULES.RawTree
