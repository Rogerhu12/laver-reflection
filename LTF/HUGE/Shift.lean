import LTF.HUGE.Rows

/-! The reverse direction consumes the correctly encoded axiom two
levels higher. The distinguished name returns to zero after the two
successor instructions, even for an internal nonstandard input order. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.A.Model.Sequence (Prov)
open LTF.B.FromTape.Source
open LTF.Transfer.Tapes (close)
variable {M : Type} [Ops M]

def NumeralAt (I : SchemeData M) (m x a : M) :=
  Prov (row I) (H.pack 4 [m,x,a])

def Formed (I : SchemeData M) (q : M) :=
  ∃ h, Prov (row I) (H.pack 0 [q,h])

def TheoremAt (I : SchemeData M) (q : M) := Prov (row I) (H.pack 5 [q])

def advance (y x a : M) := exS y (andS a (succAt y x))

def twoMore (a : M) :=
  advance (num 1) (num 0) (advance (num 0) (num 1) a)

variable [IsPA M] {I : SchemeData M} {m a x y p q : M}

theorem nextNumeral (input : NumeralAt I m y a) (small : lt x (num 2))
    (flip : add x y = num 1) : NumeralAt I (S m) x (advance y x a) := by
  apply close (finite I)
  exact .inl (.inr (.inr (.inr (.inr
    ⟨S m,x,advance y x a,rfl,small,.inr ⟨m,y,a,rfl,flip,input,rfl⟩⟩))))

theorem twoNumerals (input : NumeralAt I m (num 0) a) :
    NumeralAt I (S (S m)) (num 0) (twoMore a) := by
  have small : lt (num 1 : M) (num 2) := by
    rw [numeral 1]
    exact lt_succ_self _
  exact nextNumeral (nextNumeral input small (add_zero _)) zero_lt_two (zero_add _)

theorem instanceOf (input : NumeralAt I m (num 0) a) (positive : I.allowed m)
    (hf : Formed I (asserts I a)) : TheoremAt I (asserts I a) := by
  apply close (finite I)
  exact .inr (.inl ⟨_,rfl,hf,.inr (.inr (.inl ⟨m,a,positive,input,rfl⟩))⟩)

theorem mp (hf : Formed I q) (lhs : TheoremAt I p) (imp : TheoremAt I (impS p q)) :
    TheoremAt I q := by
  apply close (finite I)
  exact .inr (.inl ⟨_,rfl,hf,.inr (.inr (.inr (.inl ⟨p,lhs,imp⟩)))⟩)

/-- Uniform theorem instances in the two respective target theories. -/
def FromEmbedding (M : Type) [Ops M] :=
  ∀ m a : M, lt (num 0) m → NumeralAt embeddings m (num 0) a →
    Formed embeddings (asserts embeddings a) ∧
      TheoremAt embeddings (impS (asserts embeddings a) (asserts measures a))

def FromMeasure (M : Type) [Ops M] :=
  ∀ m a : M, NumeralAt measures m (num 0) a →
    Formed measures (asserts measures (twoMore a)) ∧
      TheoremAt measures (impS (asserts measures (twoMore a)) (asserts embeddings a))

theorem replaceHuge (h : FromEmbedding M) :
    Replaces (measures : SchemeData M) embeddings := by
  intro m a positive input formed
  obtain ⟨wf,imp⟩ := h m a positive input
  exact mp formed (instanceOf (I := embeddings) (m := m) (a := a) input trivial wf) imp

theorem replaceEmbedding (h : FromMeasure M) :
    Replaces (embeddings : SchemeData M) measures := by
  intro m a _ input formed
  obtain ⟨wf,imp⟩ := h m a input
  have high := twoNumerals (I := measures) (m := m) (a := a) input
  exact mp formed (instanceOf high (zero_lt_succ _) wf) imp

#print axioms twoNumerals
#print axioms replaceHuge
#print axioms replaceEmbedding
end LTF.HUGE.Rows
