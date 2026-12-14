import LTF.B.FromTape.Logical

/-! Simultaneous generation of the two implementation numerals, with
a matching induction on the source tape. The source writes a double
negation inside the binder, and uses 2 for a local name where the
implementation uses 7. Rules below keep these differences explicit. -/
namespace LTF.B.FromTape.Numerals
open LTF.A.Model HeadCheck Scan
open Source (negS impS allS)
open Raw.ZACode (packA nextPair pairAt)

variable {M : Type} [Ops M]

def bind (i : Nat) (a b : M) := negS (allS (num i) (impS a (negS b)))

def goal (b : M) := bind 0 b (num embedding.body.code)

def advance (i j : Nat) (b : M) := bind i b (num (succAt i j).code)

def sourceStep (i j a : M) := Source.exS i (Source.andS a (Source.succAt i j))

/-- Local conditions on a definable relation between the implementation
numeral in the first argument and the source numeral in the second. -/
structure Rules (P : M → M → Prop) : Prop where
  zero0 : P (num (emptyAt 0).code) (Source.emptyAt (num 0))
  zero1 : P (num (emptyAt 1).code) (Source.emptyAt (num 1))
  step0 : ∀ b a, P b a → P (advance 1 0 b) (sourceStep (num 1) (num 0) a)
  step1 : ∀ b a, P b a → P (advance 0 1 b) (sourceStep (num 0) (num 1) a)

private def start : M := pair (num (emptyAt 0).code) (num (emptyAt 1).code)
private def update := nextPair.comp Raw.A.id.tl.tl

private theorem bindRun {p q : Raw.A} {x a b : M} (i : Nat)
    (ha : Runs p x a) (hb : Runs q x b) : Runs (packA i p q) x (bind i a b) :=
  Logical.one 2 (Logical.two 4 (litRun i _) (Logical.two 3 ha (Logical.one 2 hb)))

private theorem updateRun (x k a b : M) :
    Runs update (pair x (pair k (pair a b))) (pair (advance 1 0 b) (advance 0 1 a)) := by
  have d := idRun (pair a b)
  have arg := tlRun (tlRun (idRun (pair x (pair k (pair a b)))))
  exact compRun arg (pairRun
    (bindRun 1 (tlRun d) (litRun (succAt 1 0).code _))
    (bindRun 0 (hdRun d) (litRun (succAt 0 1).code _)))

variable {B c l n a x y : M} {P : M → M → Prop}

private def Slot (P : M → M → Prop) (B c l x n b : M) : Prop :=
  ∀ a, H.Seen B c l 4 [n,x,a] → P b a

private theorem slot_def (dp : Definable₂ P) (B c l x : M) :
    Definable₂ (Slot P B c l x) := by
  have dd := H.digit_def B c
  unfold Definable₂ Slot H.Seen H.pack
  simp only [List.foldr]
  unfold pair S
  definable

private def State (P : M → M → Prop) (B c l m n : M) : Prop :=
  ∃ u v, Reach update m start n (pair u v) ∧
    Slot P B c l (num 0) n u ∧ Slot P B c l (num 1) n v

private theorem state_def (dp : Definable₂ P) (B c l m : M) :
    Definable (State P B c l m) := by
  change DP (fun e : Fin 1 → M =>
    ∃ u v, Reach update m start (e 0) (pair u v) ∧
      Slot P B c l (num 0) (e 0) u ∧ Slot P B c l (num 1) (e 0) v)
  apply dp_ex
  apply dp_ex
  exact dp_and
    (app₂ (reach_def update m start) (dt_var 2) (dPair (dt_var 1) (dt_var 0)))
    (dp_and
      (app₂ (slot_def dp B c l (num 0)) (dt_var 2) (dt_var 1))
      (app₂ (slot_def dp B c l (num 1)) (dt_var 2) (dt_var 0)))

variable [IsPA M]

theorem readZero (ok : Source.Checked B c l) (s : H.Seen B c l 4 [num 0,x,a]) :
    a = Source.emptyAt x := by
  obtain ⟨_,_,st⟩ := ok.atSeen s
  rcases st.numeral.2 with ⟨_,ha⟩ | ⟨k,_,_,e,_⟩
  · exact ha
  · exact (succ_ne_zero k e.symm).elim

theorem readSucc (ok : Source.Checked B c l) (xy : add x y = num 1)
    (s : H.Seen B c l 4 [S n,x,a]) :
    ∃ p, H.Seen B c l 4 [n,y,p] ∧ a = sourceStep y x p := by
  obtain ⟨i,hi,st⟩ := ok.atSeen s
  rcases st.numeral.2 with ⟨e,_⟩ | ⟨k,z,p,e,f,r,g⟩
  · exact (succ_ne_zero n e).elim
  · have hk : n = k := succ_inj e
    have hz : z = y := add_left_cancel (f.trans xy.symm)
    subst k z
    exact ⟨p,Source.earlier hi r,g⟩

private theorem matched (dp : Definable₂ P) (rules : Rules P)
    (ok : Source.Checked B c l) (m : M) : State P B c l m m := by
  apply induction_on m (state_def dp B c l m)
  · refine ⟨num (emptyAt 0).code,num (emptyAt 1).code,fun _ hs => hs.1,?_,?_⟩
    · intro t s
      rw [readZero ok s]
      exact rules.zero0
    · intro t s
      rw [readZero ok s]
      exact rules.zero1
  · rintro k ⟨u,v,h,hu,hv⟩
    refine ⟨advance 1 0 v,advance 0 1 u,h.step (updateRun m k u v),?_,?_⟩
    · intro t s
      obtain ⟨p,r,e⟩ := readSucc ok (zero_add (num 1)) s
      rw [e]
      exact rules.step0 v p (hv p r)
    · intro t s
      obtain ⟨p,r,e⟩ := readSucc ok (add_zero (num 1)) s
      rw [e]
      exact rules.step1 u p (hu p r)

/-- The same internal index m drives the actual implementation program.
No equation between the two numeral encodings is assumed. -/
theorem emit {m : M} (dp : Definable₂ P) (rules : Rules P)
    (ok : Source.Checked B c l) (s : H.Seen B c l 4 [m,num 0,a]) :
    ∃ b, Runs (Raw.instanceCode embedding) m (goal b) ∧ P b a := by
  obtain ⟨u,v,h,hu,_⟩ := matched dp rules ok m
  have init : Runs (.lit (pairAt 0)) m start := by
    have d := litRun (pairAt 0) m
    rw [pairAt,numCons] at d
    exact d
  have it : Runs (.iter nextPair (.lit (pairAt 0)) .id) m (pair u v) :=
    primRun init (idRun m) h
  exact ⟨u,bindRun 0 (hdRun it) (litRun embedding.body.code m),hu a s⟩

end LTF.B.FromTape.Numerals
