import LTF.Transfer.Finite
import LTF.B.FromTape.SourceRows
import LTF.HUGE.Theory

/-! The interpretations of the two row checkers differ only in the
admissible numerals and body of a single axiom scheme. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.B.FromTape.Source
open LTF.Transfer.Tapes
open LTF.A.Model.Sequence (Prov)
variable {M : Type} [Ops M]

structure SchemeData (M : Type) where
  allowed : M → Prop
  body : M

def embeddings : SchemeData M := ⟨fun _ => True, embeddingCode⟩
def measures : SchemeData M := ⟨lt (num 0),
  closedCode (huge (LaverReflection.N 0) (LaverReflection.N 1))⟩

def ac : M := closedCode (Transfer.choiceZ (LaverReflection.N 0))

def refs (P : M → Prop) : H.Prior M := fun k xs => P (H.pack k xs)

def asserts (I : SchemeData M) (a : M) := exS (num 0) (andS a I.body)

def ax (I : SchemeData M) (R : H.Prior M) (q : M) :=
  ∃ m a, I.allowed m ∧ R 4 [m,num 0,a] ∧ q = asserts I a

def initial (R : H.Prior M) (r : M) :=
  (∃ p h, r = H.pack 0 [p,h] ∧ WF R p h) ∨
  (∃ p x, r = H.pack 1 [p,x] ∧ Absent R p x) ∨
  (∃ p x y q, r = H.pack 2 [p,x,y,q] ∧ Replace R p x y q) ∨
  (∃ p h q, r = H.pack 3 [p,h,q] ∧ Closure R p h q) ∨
  (∃ m x p, r = H.pack 4 [m,x,p] ∧ Numeral R m x p)

def inference (I : SchemeData M) (R : H.Prior M) (q : M) :=
  (∃ h, R 0 [q,h]) ∧
    (Logical R q ∨ ZF R q ∨ ax I R q ∨
      (∃ a, R 5 [a] ∧ R 5 [impS a q]) ∨
      (∃ x a, R 5 [a] ∧ q = allS x a))

def row (I : SchemeData M) (P : M → Prop) (r : M) :=
  initial (refs P) r ∨
  (∃ q, r = H.pack 5 [q] ∧ inference I (refs P) q) ∨
  (r = H.pack 5 [ac] ∧ ∃ h, refs P 0 [ac,h])

/-- All the tests are positive in the cited earlier rows. -/
private theorem wf (p h : M) :
    Supported (fun P => WF (refs P) p h) := by
  unfold WF refs
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

private theorem absent (p x : M) :
    Supported (fun P => Absent (refs P) p x) := by
  unfold Absent refs
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

private theorem replacementRow (p x y q : M) :
    Supported (fun P => Replace (refs P) p x y q) := by
  unfold Replace refs
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

private theorem closeRow (p h q : M) :
    Supported (fun P => Closure (refs P) p h q) := by
  unfold Closure refs
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

private theorem numeral (m x p : M) :
    Supported (fun P => Numeral (refs P) m x p) := by
  unfold Numeral refs
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

private theorem logic (q : M) :
    Supported (fun P => Logical (refs P) q) := by
  unfold Logical refs
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

private theorem zf (q : M) :
    Supported (fun P => ZF (refs P) q) := by
  unfold ZF refs
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

private theorem firstFive (r : M) : Supported (fun P => initial (refs P) r) := by
  unfold initial
  repeat' first
    | apply fixed | apply either | apply both | (apply witness; intro)
    | apply wf | apply absent | apply replacementRow | apply closeRow | apply numeral | apply atom

private theorem last (I : SchemeData M) (q : M) :
    Supported (fun P => inference I (refs P) q) := by
  unfold inference ax
  repeat' first
    | apply fixed | apply either | apply both | (apply witness; intro)
    | apply logic | apply zf | apply atom

theorem finite (I : SchemeData M) : Finitary (row I) := by
  intro r
  unfold row
  repeat' first
    | apply fixed | apply either | apply both | (apply witness; intro)
    | apply firstFive | apply last | apply atom

/-- Only copies of the source scheme need new proof tapes. In particular
the abstract premise includes a trace of the *actual* numeral row. -/
def Replaces (I J : SchemeData M) :=
  ∀ m a, I.allowed m → Prov (row J) (H.pack 4 [m,num 0,a]) →
    (∃ h, Prov (row J) (H.pack 0 [asserts I a,h])) →
    Prov (row J) (H.pack 5 [asserts I a])

variable [IsPA M] {I J : SchemeData M}

theorem convertOne (h : Replaces I J) (r : M) (step : row I (Prov (row J)) r) :
    Prov (row J) r := by
  rcases step with syntaxRows | ⟨q,rfl,formed,choices⟩ | choice
  · exact close (finite J) (.inl syntaxRows)
  · rcases choices with logicRow | zfRow | ⟨m,a,positive,numeralRow,rfl⟩ | rest
    · exact close (finite J) (.inr (.inl ⟨q,rfl,formed,.inl logicRow⟩))
    · exact close (finite J) (.inr (.inl ⟨q,rfl,formed,.inr (.inl zfRow)⟩))
    · exact h m a positive numeralRow formed
    · exact close (finite J) (.inr (.inl ⟨q,rfl,formed,.inr (.inr (.inr rest))⟩))
  · exact close (finite J) (.inr (.inr choice))

theorem convert (d : Definable (Prov (row J))) (h : Replaces I J)
    {r : M} (p : Prov (row I) r) : Prov (row J) r :=
  replaceRows d (monotone (finite I)) (convertOne h) p

#print axioms convert
end LTF.HUGE.Rows
