import LTF.UD1.Digits

/-! D09. Separate the two quotient and remainder witnesses of two
successful queries. Their code, d, row and column remain unchanged.
The arithmetic comparison no longer has to handle bounded quantifiers. -/
namespace LTF.UD1.Comparison
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Laver.Arith.Term (var num add mul pow)
open OpenB (read)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def row (x : Fin 160) : Fin 5 → Fin 160 :=
  if x = 122 then env else fun i => if i = 4 then x else env i

private def quotientEnv (x : Fin 160) (q : Fin 161) : Fin 6 → Fin 161 :=
  Fin.cases q (B.ArithGraph.u ∘ row x)

private def remainderEnv (x : Fin 160) (q : Fin 161) (r : Fin 162) : Fin 7 → Fin 162 :=
  Fin.cases r (B.ArithGraph.u ∘ quotientEnv x q)

def smallDigit (x : Fin 160) := read (B.ArithGraph.formula
  (.lt (var 4) (add (var 0) (num 1))) (row x))

def smallQuotient (x : Fin 160) := read (B.ArithGraph.formula
  (.lt (var 0) (add (var 2) (num 1))) (quotientEnv x 160))

private def radix : Laver.Arith.Term 7 := add (var 2) (num 1)
private def scale := pow radix (add (var 5) (mul (var 2) (var 4)))

def smallRemainder (x : Fin 160) (q : Fin 161) (r : Fin 162) :=
  read (B.ArithGraph.formula (.lt (var 0) scale) (remainderEnv x q r))

def equation (x : Fin 160) (q : Fin 161) (r : Fin 162) :=
  read (B.ArithGraph.formula (.eq (var 3)
    (add (var 0) (mul scale (add (var 6) (mul radix (var 1)))))) (remainderEnv x q r))

private def nq (q : Fin 161) := read (B.ArithGraph.natural q)
private def nr (r : Fin 162) := read (B.ArithGraph.natural r)
private def guarded (i : Nat) (a b : Formula) := neg (all i (imp a (neg b)))
private def tailAt (x : Fin 160) := conj (smallRemainder x 160 161) (equation x 160 161)
private def secondAt (x : Fin 160) := conj (smallQuotient x) (guarded 161 (nr 161) (tailAt x))
def shape (x : Fin 160) := conj (smallDigit x) (guarded 160 (nq 160) (secondAt x))

/-- The comparison needs no upper bound on the quotient. Both remainder
tests and both strict radix bounds are retained. -/
def facts (x : Fin 160) (q : Fin 161) (r : Fin 162) := conj (smallDigit x)
  (conj (nq q) (conj (nr r) (conj (smallRemainder x q r) (equation x q r))))

private def expose (i : Nat) (p q : Formula) : Rule (guarded i p q) (ex i (conj p q)) := by
  let H := guarded i p q
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex i (conj p q)) := by
    apply Seq.deny _ h.weak
    apply Seq.gen i _ (by simp [Fresh,H,guarded,occurs])
    apply Seq.intro
    let Γ := [p,all i (neg (conj p q)),H]
    have u : Seq Γ (all i (neg (conj p q))) := Seq.top.weak
    exact Seq.deny (Seq.pair Seq.top.weak Seq.top) u.spec.weak
  exact d.intro.proof

private def readCell (x : Fin 160)
    (a : (smallDigit x).occurs 160 = false)
    (b : (smallDigit x).occurs 161 = false)
    (c : (smallQuotient x).occurs 161 = false) :
    Rule (shape x) (ex 160 (ex 161 (facts x 160 161))) := by
  let s := conj (nq 160) (secondAt x)
  let t := conj (nr 161) (tailAt x)
  have h : Seq [shape x] (shape x) := Seq.top
  have e := (Seq.mp.liftTree (expose 160 (nq 160) (secondAt x))).mp h.second
  have d : Seq [shape x] (ex 160 (ex 161 (facts x 160 161))) := by
    apply Seq.obtainEx e _ (by simp [Fresh,shape,conj,guarded,occurs,a]) (by simp [ex,occurs])
    have v : Seq [s,shape x] s := Seq.top
    have k := (Seq.mp.liftTree (expose 161 (nr 161) (tailAt x))).mp v.second.second
    have f : Fresh 161 [s,shape x] := by
      simp [Fresh,s,shape,secondAt,conj,guarded,occurs,b,c,
        show (nq 160).occurs 161 = false by decide]
    apply Seq.obtainEx k _ f (by simp [ex,occurs])
    have y : Seq [t,s,shape x] t := Seq.top
    exact Seq.witness 160 (Seq.witness 161 (Seq.pair h.first.weak.weak (Seq.pair v.first.weak y)))
  exact d.intro.proof

private def raw : Laver.Arith.Form 5 :=
  .and (.lt (var 4) (add (var 0) (num 1)))
    (.ex (.and (.lt (var 0) (add (var 2) (num 1)))
      (.ex (.and (.lt (var 0) scale)
        (.eq (var 3) (add (var 0) (mul scale (add (var 6) (mul radix (var 1))))))))))

private theorem standardForm : (Laver.Arith.cellF (var 0) (var 1)
    (var 2) (var 3) (var 4)).toForm = raw := by rfl

theorem digitShape : digit = shape 122 := by
  unfold digit
  rw [standardForm]
  rfl

def firstQuery : Rule digit (ex 160 (ex 161 (facts 122 160 161))) := by
  rw [digitShape]
  exact readCell 122 (by decide) (by decide) (by decide)

private theorem unchanged (p : Formula) (i j : Nat)
    (h : p.occurs i = false) : p.change i j = p := by
  induction p with
  | eq a b | mem a b =>
    simp [occurs] at h
    simp [change, Ne.symm h.1, Ne.symm h.2]
  | neg a ih => simp [change, ih h]
  | imp a b ih jh =>
    simp [occurs] at h
    simp [change, ih h.1, jh h.2]
  | all a b ih =>
    by_cases e : i = a
    · simp [change,e]
    have v : b.occurs i = false := by simpa [occurs,e] using h
    simp [change, Ne.symm e, ih v]

section
variable (A B : Nat)
private structure Slots (p : Formula) : Prop where
  free : p.occurs B = false
  safe : p.allowed A B = true

private theorem safeIfFree (p : Formula) (h : p.occurs B = false) :
    p.allowed B A = true := by
  induction p with
  | eq _ _ | mem _ _ => rfl
  | neg p hp => exact hp h
  | imp p q hp hq =>
    simp [occurs] at h
    simp [allowed,hp h.1,hq h.2]
  | all i p hp =>
    by_cases u : i = B
    · simp [allowed,u]
    have m : p.occurs B = false := by simpa [occurs,Ne.symm u] using h
    simp [allowed,m,hp m]

private theorem reverseName (p : Formula) (ne : A ≠ B) (s : Slots A B p) :
    (p.change A B).allowed B A = true ∧ (p.change A B).change B A = p := by
  induction p with
  | eq a b | mem a b =>
    have f := s.free
    simp [occurs] at f
    by_cases u : a = A <;> by_cases v : b = A <;>
      simp [change,allowed,u,v,Ne.symm f.1,Ne.symm f.2,ne,Ne.symm ne]
  | neg a ih =>
    obtain ⟨h,k⟩ := ih ⟨s.free,s.safe⟩
    exact ⟨h,congrArg neg k⟩
  | imp a b ih jh =>
    have f := s.free
    have g := s.safe
    simp [occurs] at f
    simp [allowed] at g
    obtain ⟨h,k⟩ := ih ⟨f.1,g.1⟩
    obtain ⟨u,v⟩ := jh ⟨f.2,g.2⟩
    simp [change,allowed,h,k,u,v]
  | all i p ih =>
    have f := s.free
    have g := s.safe
    by_cases e : i = A
    · subst i
      have a : p.occurs B = false := by simpa [occurs,Ne.symm ne] using f
      have b := safeIfFree A B p a
      simp [change,allowed,a,b,ne,unchanged p B A a]
    by_cases t : i = B
    · subst i
      have a : p.occurs A = false := by
        simp [allowed,Ne.symm ne] at g
        exact g.1
      simp [change,allowed,Ne.symm ne,unchanged p A B a]
    have a : p.occurs B = false := by simpa [occurs,Ne.symm t] using f
    have b : p.allowed A B = true := by simpa [allowed,e,t] using g
    obtain ⟨h,k⟩ := ih ⟨a,b⟩
    simp [change,allowed,e,t,h,k]

end

private def prim := Digits.other (facts 122 160 161)
private def remap := prim.change 161 147
def alternate := remap.change 160 146

def secondQuery : Rule (Digits.other digit) (ex 160 (ex 161 prim)) := by
  have t : Seq [] (all 122 (imp digit (ex 160 (ex 161 (facts 122 160 161))))) :=
    ⟨Tree.generalize 122 firstQuery⟩
  exact (t.inst 123 (by decide)).proof

private theorem changeFirst : alternate.change 146 160 = remap :=
  (reverseName 160 146 remap (by decide) ⟨by decide,by decide⟩).2

private theorem changeSecond : remap.change 147 161 = prim :=
  (reverseName 161 147 prim (by decide) ⟨by decide,by decide⟩).2

def contrast := all 146 (all 147 (imp alternate (eq 122 123)))
def pointwise := onTable (all 123 (imp (mem 123 70) (all 160 (all 161
  (imp (facts 122 160 161) contrast)))))

private def inputs := [Digits.other digit,mem 123 70,digit,inside,pointwise]

private def compareFirst : Seq inputs contrast := by
  have x : Seq inputs digit := Seq.top.weak.weak
  have h : Seq inputs pointwise := Seq.top.weak.weak.weak.weak
  have r : Seq inputs inside := Seq.top.weak.weak.weak
  have y : Seq inputs (mem 123 70) := Seq.top.weak
  have w := ((h.spec.spec.spec.mp r).spec.mp y).spec.spec
  have u := (Seq.mp.liftTree firstQuery).mp x
  apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  exact w.weak.weak.mp Seq.top

def compareQuery : Rule pointwise Digits.uniqueAt := by
  have w : Seq inputs (all 147 (imp remap (eq 122 123))) := by
    have v := compareFirst.inst 160 (by decide)
    simp [change,changeFirst] at v
    exact v
  have t : Seq inputs (imp prim (eq 122 123)) := by
    have v := w.inst 161 (by decide)
    simp [change,changeSecond] at v
    exact v
  have d : Seq inputs (eq 122 123) := by
    have y : Seq inputs (Digits.other digit) := Seq.top
    apply Seq.obtainEx ((Seq.mp.liftTree secondQuery).mp y) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact t.weak.weak.mp Seq.top
  have k := Seq.gen 123 d.intro.intro (fresh (by decide))
  have u := Seq.gen 122 k.intro.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 u (fresh (by decide))) (fresh (by decide))).intro.proof

def uniqueDigit (c : Rule packed pointwise) : Rule packed decode :=
  Digits.uniqueDigit (cut c compareQuery)

#print axioms firstQuery
#print axioms secondQuery
#print axioms compareQuery
#print axioms uniqueDigit

end LTF.UD1.Comparison
