import LTF.H.Rows
import LTF.Integration.Compare

/-! The six row types in the independent proof predicate, interpreted in
an arbitrary model of PA. The references in a row use the same base and
contents as the row and an upper bound given by its address. -/
namespace LTF.B.FromTape.Source
open LTF.A.Model

variable {M : Type} [Ops M]

def equal (x y : M) := H.pack 0 [x,y]
def member (x y : M) := H.pack 1 [x,y]
def negS (p : M) := H.pack 2 [p]
def impS (p q : M) := H.pack 3 [p,q]
def allS (x p : M) := H.pack 4 [x,p]
def andS (p q : M) := negS (impS p (negS q))
def orS (p q : M) := impS (negS p) q
def iffS (p q : M) := andS (impS p q) (impS q p)
def exS (x p : M) := negS (allS x (negS p))

def IsAtom (p x y : M) := p = equal x y ∨ p = member x y

def WF (R : H.Prior M) (p h : M) : Prop :=
  (∃ x y, IsAtom p x y ∧ lt x h ∧ lt y h) ∨
  (∃ a, p = negS a ∧ R 0 [a,h]) ∨
  (∃ a b, p = impS a b ∧ R 0 [a,h] ∧ R 0 [b,h]) ∨
  (∃ x a, p = allS x a ∧ lt x h ∧ R 0 [a,h])

def Absent (R : H.Prior M) (p x : M) : Prop :=
  (∃ i j, IsAtom p i j ∧ i ≠ x ∧ j ≠ x) ∨
  (∃ a, p = negS a ∧ R 1 [a,x]) ∨
  (∃ a b, p = impS a b ∧ R 1 [a,x] ∧ R 1 [b,x]) ∨
  (∃ i a, p = allS i a ∧ (i = x ∨ R 1 [a,x]))

def Change (x y i u : M) := (i = x ∧ u = y) ∨ (i ≠ x ∧ u = i)

def Replace (R : H.Prior M) (p x y q : M) : Prop :=
  (R 1 [p,x] ∧ q = p) ∨
  (∃ i j u v, Change x y i u ∧ Change x y j v ∧
    ((p = equal i j ∧ q = equal u v) ∨ (p = member i j ∧ q = member u v))) ∨
  (∃ a b, p = negS a ∧ q = negS b ∧ R 2 [a,x,y,b]) ∨
  (∃ a b c d, p = impS a b ∧ q = impS c d ∧ R 2 [a,x,y,c] ∧ R 2 [b,x,y,d]) ∨
  (∃ i a b, p = allS i a ∧ q = allS i b ∧ i ≠ x ∧ i ≠ y ∧ R 2 [a,x,y,b])

def Closure (R : H.Prior M) (p h q : M) : Prop :=
  (h = num 0 ∧ q = p) ∨ (∃ j a, h = S j ∧ R 3 [p,j,a] ∧ q = allS j a)

def emptyAt (x : M) := allS (num 2) (negS (member (num 2) x))

def succAt (y x : M) :=
  allS (num 2) (iffS (member (num 2) x)
    (orS (member (num 2) y) (equal (num 2) y)))

def Numeral (R : H.Prior M) (m x p : M) : Prop :=
  lt x (num 2) ∧ ((m = num 0 ∧ p = emptyAt x) ∨
    (∃ k y a, m = S k ∧ add x y = num 1 ∧ R 4 [k,y,a] ∧ p = exS y (andS a (succAt y x))))

def Logical (R : H.Prior M) (q : M) : Prop :=
  (∃ a b, q = impS a (impS b a)) ∨
  (∃ a b c, q = impS (impS a (impS b c)) (impS (impS a b) (impS a c))) ∨
  (∃ a b, q = impS (impS (negS b) (negS a)) (impS a b)) ∨
  (∃ x a b, R 1 [a,x] ∧ q = impS (allS x (impS a b)) (impS a (allS x b))) ∨
  (∃ x, q = equal x x) ∨
  (∃ a x y b, R 2 [a,x,y,b] ∧
    (q = impS (allS x a) b ∨ q = impS (equal x y) (impS a b)))

def separation (h p : M) :=
  let a := add h (num 2)
  let b := S a
  allS a (exS b (allS (num 0)
    (iffS (member (num 0) b) (andS (member (num 0) a) p))))

def replacement (h p : M) :=
  let x : M := num 0
  let y : M := num 1
  let a := add h (num 2)
  let b := S a
  let t := S b
  let unique := exS y (andS p (exS t (andS (equal t y) (allS y (impS p (equal y t))))))
  let image := iffS (member y b) (exS x (andS (member x a) p))
  allS a (impS (allS x (impS (member x a) unique)) (exS b (allS y image)))

def closedCode (t : LaverReflection.T) : M :=
  val (Fin.elim0 : Fin 0 → M) (t 0)

def Fixed (q : M) : Prop :=
  ∃ a ∈ LaverReflection.fixedZF, q = closedCode (a (LaverReflection.N 0))

def ZF (R : H.Prior M) (q : M) : Prop :=
  Fixed q ∨ ∃ p h, R 0 [p,h] ∧ (R 3 [separation h p,h,q] ∨ R 3 [replacement h p,h,q])

def embeddingCode : M :=
  closedCode (LaverReflection.embedding (LaverReflection.N 0) (LaverReflection.N 1))

def Scheme (R : H.Prior M) (q : M) : Prop :=
  ∃ m a, R 4 [m,num 0,a] ∧ q = exS (num 0) (andS a embeddingCode)

def TheoremRow (R : H.Prior M) (q : M) : Prop :=
  (∃ h, R 0 [q,h]) ∧
    (Logical R q ∨ ZF R q ∨ Scheme R q ∨
      (∃ a, R 5 [a] ∧ R 5 [impS a q]) ∨
      (∃ x a, R 5 [a] ∧ q = allS x a))

def Step (R : H.Prior M) (r : M) : Prop :=
  (∃ p h, r = H.pack 0 [p,h] ∧ WF R p h) ∨
  (∃ p x, r = H.pack 1 [p,x] ∧ Absent R p x) ∨
  (∃ p x y q, r = H.pack 2 [p,x,y,q] ∧ Replace R p x y q) ∨
  (∃ p h q, r = H.pack 3 [p,h,q] ∧ Closure R p h q) ∨
  (∃ m x p, r = H.pack 4 [m,x,p] ∧ Numeral R m x p) ∨
  (∃ q, r = H.pack 5 [q] ∧ TheoremRow R q)

def Checked (B c l : M) : Prop :=
  ∀ i, lt i l → ∃ r, H.Digit B c i r ∧ Step (H.Seen B c i) r

variable [IsPA M] {R : H.Prior M} {p h x y q m : M}

private theorem pair_eq {a b c d : M} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_inj, by rintro ⟨rfl,rfl⟩; rfl⟩

theorem Step.wf (e : Step R (H.pack 0 [p,h])) : WF R p h := by
  simp [Step, H.pack, pair_eq, num_inj] at e
  obtain ⟨_,_,⟨rfl,rfl⟩,st⟩ := e
  exact st

theorem Step.absent (e : Step R (H.pack 1 [p,x])) : Absent R p x := by
  simp [Step, H.pack, pair_eq, num_inj] at e
  obtain ⟨_,_,⟨rfl,rfl⟩,st⟩ := e
  exact st

theorem Step.replace (e : Step R (H.pack 2 [p,x,y,q])) : Replace R p x y q := by
  simp [Step, H.pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,st⟩ := e
  exact st

theorem Step.closure (e : Step R (H.pack 3 [p,h,q])) : Closure R p h q := by
  simp [Step, H.pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,st⟩ := e
  exact st

theorem Step.numeral (e : Step R (H.pack 4 [m,x,p])) : Numeral R m x p := by
  simp [Step, H.pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,st⟩ := e
  exact st

theorem Step.proved (e : Step R (H.pack 5 [q])) : TheoremRow R q := by
  simpa [Step, H.pack, pair_eq, num_inj] using e

theorem earlier {B c i l : M} {k : Nat} {xs : List M}
    (hi : lt i l) (e : H.Seen B c i k xs) : H.Seen B c l k xs := by
  obtain ⟨j,hj,d⟩ := e
  exact ⟨j,lt_trans hj hi,d⟩

theorem Checked.atSeen {B c l : M} {k : Nat} {xs : List M}
    (ok : Checked B c l) (hh : H.Seen B c l k xs) :
    ∃ i, lt i l ∧ Step (H.Seen B c i) (H.pack k xs) := by
  obtain ⟨i,hi,d⟩ := hh
  obtain ⟨r,dr,st⟩ := ok i hi
  exact ⟨i,hi,(H.digit_unique dr d) ▸ st⟩

theorem Checked.absent {B c l n : M}
    (ok : Checked B c l) (hh : H.Seen B c l 1 [n,x]) :
    ∃ i, lt i l ∧ Absent (H.Seen B c i) n x := by
  obtain ⟨i,hi,st⟩ := ok.atSeen hh
  exact ⟨i,hi,st.absent⟩

theorem Checked.replace {B c l n : M}
    (ok : Checked B c l) (hh : H.Seen B c l 2 [n,x,y,q]) :
    ∃ i, lt i l ∧ Replace (H.Seen B c i) n x y q := by
  obtain ⟨i,hi,st⟩ := ok.atSeen hh
  exact ⟨i,hi,st.replace⟩

/-- Induction on an internal address uses a definable predicate of
the encoded row. The heights and lengths need not be standard. -/
theorem Checked.induct {B c l : M} (tape : Checked B c l)
    {P : M → Prop} (dp : Definable P)
    (step : ∀ (R : H.Prior M) (r : M), Step R r →
      (∀ k xs, R k xs → P (H.pack k xs)) → P r)
    {k : Nat} {xs : List M} (seen : H.Seen B c l k xs) : P (H.pack k xs) := by
  let Q := fun j => lt j l → ∀ r, H.Digit B c j r → P r
  have dq : Definable Q := by
    have dd := H.digit_def B c
    unfold Q
    definable
  obtain ⟨i,hi,hd⟩ := seen
  suffices q : Q i from q hi _ hd
  apply strong_induction_on i dq
  intro j ih hj r dr
  obtain ⟨r',dr',st⟩ := tape j hj
  have eq := H.digit_unique dr dr'
  subst r'
  apply step _ _ st
  rintro k' ys ⟨m,hm,dm⟩
  exact ih m hm (lt_trans hm hj) _ dm

end LTF.B.FromTape.Source
