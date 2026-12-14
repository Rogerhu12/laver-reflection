import LTF.EXPORT.SharedSyntax

/-! Structural quotation of the fixed set templates. No large formula
code is normalized as an integer during these proofs. -/
namespace LTF.EXPORT.Translation.Quote
open LTF.A.Model
open LTF.B (Fm)
open LTF.B.FromTape
open LTF.B.FromTape.Translate
open LTF.EXPORT.Logical
variable {M : Type} [Ops M] [IsPA M]

private theorem binaryCongr (f : M → M → M) {a b c d : M}
    (left : a = b) (right : c = d) : f a c = f b d := by
  cases left
  cases right
  rfl

theorem conjunction (p q : Fm) :
    (num (B.ZFHelpers.andF p q).code : M) =
      Source.andS (num p.code) (num q.code) := by
  rw [B.ZFHelpers.andF,codeNot,codeArrow,codeNot]
  rfl

theorem disjunction (p q : Fm) :
    (num (B.ZFHelpers.orF p q).code : M) =
      Source.orS (num p.code) (num q.code) := by
  rw [B.ZFHelpers.orF,codeArrow,codeNot]
  rfl

theorem biconditional (p q : Fm) :
    (num (B.ZFHelpers.iffF p q).code : M) =
      Source.iffS (num p.code) (num q.code) := by
  rw [B.ZFHelpers.iffF,conjunction,codeArrow,codeArrow]
  rfl

theorem existential (x : Nat) (p : Fm) :
    (num (B.ZFHelpers.exF x p).code : M) = Source.exS (num x) (num p.code) := by
  rw [B.ZFHelpers.exF,codeNot,codeAll,codeNot]
  rfl

private def Template (p : GraphTemplate.Z) (q : Graph.Z M) :=
  ∀ i, num (p i).code = q (num i)

private theorem eqT (x y : Nat) :
    Template (GraphTemplate.eqZ x y) (Graph.eqZ (num x) (num y) : Graph.Z M) :=
  fun _ => codeEqual x y

private theorem memT (x y : Nat) :
    Template (GraphTemplate.memZ x y) (Graph.memZ (num x) (num y) : Graph.Z M) :=
  fun _ => codeMember x y

private theorem negT {p : GraphTemplate.Z} {P : Graph.Z M} (h : Template p P) :
    Template (GraphTemplate.notZ p) (Graph.notZ P) := by
  intro i
  change num (Fm.neg (p i)).code = Source.negS (P (num i))
  rw [codeNot,h i]
  rfl

private theorem impT {p q : GraphTemplate.Z} {P Q : Graph.Z M}
    (h : Template p P) (j : Template q Q) :
    Template (GraphTemplate.joinZ Fm.imp p q) (Graph.joinZ Source.impS P Q) := by
  intro i
  change num (Fm.imp (p i) (q i)).code = Source.impS (P (num i)) (Q (num i))
  rw [codeArrow,h i,j i]
  rfl

private theorem andT {p q : GraphTemplate.Z} {P Q : Graph.Z M}
    (h : Template p P) (j : Template q Q) :
    Template (GraphTemplate.joinZ B.ZFHelpers.andF p q) (Graph.joinZ Source.andS P Q) := by
  intro i
  exact (conjunction (p i) (q i)).trans (binaryCongr Source.andS (h i) (j i))

private theorem orT {p q : GraphTemplate.Z} {P Q : Graph.Z M}
    (h : Template p P) (j : Template q Q) :
    Template (GraphTemplate.joinZ B.ZFHelpers.orF p q) (Graph.joinZ Source.orS P Q) := by
  intro i
  exact (disjunction (p i) (q i)).trans (binaryCongr Source.orS (h i) (j i))

private theorem iffT {p q : GraphTemplate.Z} {P Q : Graph.Z M}
    (h : Template p P) (j : Template q Q) :
    Template (GraphTemplate.joinZ B.ZFHelpers.iffF p q) (Graph.joinZ Source.iffS P Q) := by
  intro i
  exact (biconditional (p i) (q i)).trans (binaryCongr Source.iffS (h i) (j i))

private theorem allT {p : Nat → GraphTemplate.Z} {P : M → Graph.Z M}
    (h : ∀ x, Template (p x) (P (num x))) :
    Template (GraphTemplate.allZ p) (Graph.allZ P) := by
  intro i
  change num (Fm.all i (p i (i+1))).code = Source.allS (num i) (P (num i) (S (num i)))
  rw [codeAll,h i (i+1),numeral]
  rfl

private theorem exT {p : Nat → GraphTemplate.Z} {P : M → Graph.Z M}
    (h : ∀ x, Template (p x) (P (num x))) :
    Template (GraphTemplate.exZ p) (Graph.exZ P) := by
  intro i
  change num (B.ZFHelpers.exF i (p i (i+1))).code =
    Source.exS (num i) (P (num i) (S (num i)))
  rw [existential,h i (i+1),numeral]

private theorem e2T {p : Nat → Nat → GraphTemplate.Z} {P : M → M → Graph.Z M}
    (h : ∀ x y, Template (p x y) (P (num x) (num y))) :
    Template (GraphTemplate.ex₂ p) (Graph.ex₂ P) :=
  exT fun x => exT (h x)

private theorem e3T {p : Nat → Nat → Nat → GraphTemplate.Z}
    {P : M → M → M → Graph.Z M}
    (h : ∀ x y z, Template (p x y z) (P (num x) (num y) (num z))) :
    Template (GraphTemplate.ex₃ p) (Graph.ex₃ P) :=
  exT fun x => e2T (h x)

private theorem onT (a : Nat) {p : Nat → GraphTemplate.Z} {P : M → Graph.Z M}
    (h : ∀ x, Template (p x) (P (num x))) :
    Template (GraphTemplate.onSet a p) (Graph.onSet (num a) P) :=
  allT fun x => impT (memT x a) (h x)

private theorem inT (a : Nat) {p : Nat → GraphTemplate.Z} {P : M → Graph.Z M}
    (h : ∀ x, Template (p x) (P (num x))) :
    Template (GraphTemplate.inSet a p) (Graph.inSet (num a) P) :=
  exT fun x => andT (memT x a) (h x)

private theorem emptyT (x : Nat) :
    Template (GraphTemplate.emptyZ x) (Graph.emptyZ (num x) : Graph.Z M) :=
  allT fun y => negT (memT y x)

private theorem succT (x y : Nat) :
    Template (GraphTemplate.succZ x y) (Graph.succZ (num x) (num y) : Graph.Z M) :=
  allT fun z => iffT (memT z y) (orT (memT z x) (eqT z x))

private theorem pairT (x y z : Nat) :
    Template (GraphTemplate.pairZ x y z)
      (Graph.pairZ (num x) (num y) (num z) : Graph.Z M) :=
  allT fun a => iffT (memT a x) (orT (eqT a y) (eqT a z))

private theorem orderedT (x y z : Nat) :
    Template (GraphTemplate.ordered x y z)
      (Graph.ordered (num x) (num y) (num z) : Graph.Z M) :=
  e2T fun a b => andT (pairT a y y) (andT (pairT b y z) (pairT x a b))

private theorem atT (x y z : Nat) :
    Template (GraphTemplate.atZ x y z) (Graph.atZ (num x) (num y) (num z) : Graph.Z M) :=
  inT x fun a => orderedT a y z

private theorem functionT (x y : Nat) :
    Template (GraphTemplate.functionOn x y) (Graph.functionOn (num x) (num y) : Graph.Z M) :=
  andT
    (onT x fun a => inT y fun b => exT fun c => orderedT a b c)
    (onT y fun a => exT fun b => andT (atT x a b)
      (allT fun c => impT (atT x a c) (eqT b c)))

private theorem inductiveT (x : Nat) :
    Template (GraphTemplate.inductiveSet x) (Graph.inductiveSet (num x) : Graph.Z M) :=
  andT (inT x emptyT) (onT x fun a => inT x (succT a))

private theorem natT (x : Nat) :
    Template (GraphTemplate.natZ x) (Graph.natZ (num x) : Graph.Z M) :=
  allT fun a => impT (inductiveT a) (memT x a)

private theorem iterateT {base : Nat → GraphTemplate.Z}
    {step : Nat → Nat → GraphTemplate.Z}
    {B : M → Graph.Z M} {D : M → M → Graph.Z M}
    (hb : ∀ a, Template (base a) (B (num a)))
    (hs : ∀ a b, Template (step a b) (D (num a) (num b))) (y z : Nat) :
    Template (GraphTemplate.iterateZ base step y z)
      (Graph.iterateZ B D (num y) (num z)) :=
  e3T fun d f o =>
    andT (succT y d) (andT (functionT f d)
    (andT (emptyT o)
    (andT (exT fun b => andT (hb b) (atT f o b))
    (andT (atT f y z)
      (onT y fun a => e3T fun j u v =>
        andT (succT a j) (andT (atT f a u)
          (andT (atT f j v) (hs u v))))))))

private theorem addT (x y z : Nat) :
    Template (GraphTemplate.addZ x y z)
      (Graph.addZ (num x) (num y) (num z) : Graph.Z M) :=
  iterateT (fun a => eqT x a) succT y z

private theorem mulT (x y z : Nat) :
    Template (GraphTemplate.mulZ x y z)
      (Graph.mulZ (num x) (num y) (num z) : Graph.Z M) :=
  iterateT emptyT (fun a b => addT a x b) y z

private theorem powT (x y z : Nat) :
    Template (GraphTemplate.powZ x y z)
      (Graph.powZ (num x) (num y) (num z) : Graph.Z M) :=
  iterateT (fun b => exT fun o => andT (emptyT o) (succT o b))
    (fun a b => mulT a x b) y z

theorem empty (x i : Nat) :
    (num (GraphTemplate.emptyZ x i).code : M) = Graph.emptyZ (num x) (num i) :=
  emptyT x i

theorem successor (x y i : Nat) :
    (num (GraphTemplate.succZ x y i).code : M) = Graph.succZ (num x) (num y) (num i) :=
  succT x y i

theorem natural (x i : Nat) :
    (num (GraphTemplate.natZ x i).code : M) = Graph.natZ (num x) (num i) :=
  natT x i

theorem addition (x y z i : Nat) :
    (num (GraphTemplate.addZ x y z i).code : M) =
      Graph.addZ (num x) (num y) (num z) (num i) :=
  addT x y z i

theorem multiplication (x y z i : Nat) :
    (num (GraphTemplate.mulZ x y z i).code : M) =
      Graph.mulZ (num x) (num y) (num z) (num i) :=
  mulT x y z i

theorem exponentiation (x y z i : Nat) :
    (num (GraphTemplate.powZ x y z i).code : M) =
      Graph.powZ (num x) (num y) (num z) (num i) :=
  powT x y z i

theorem nextValue (z : Nat) (p : Fm) :
    (num (Shared.nextValue z p).code : M) =
      Graph.nextValue (num z) (num p.code) := by
  rw [Shared.nextValue,existential,conjunction,successor]
  simp only [numeral]
  rfl

private theorem binaryValue
    (op : Nat → Nat → Nat → GraphTemplate.Z)
    (OP : M → M → M → Graph.Z M)
    (code : ∀ x y z i, num (op x y z i).code =
      OP (num x) (num y) (num z) (num i))
    (z : Nat) (p q : Fm) :
    num (Shared.binaryValue op z p q).code =
      Graph.binaryValue OP (num z) (num p.code) (num q.code) := by
  rw [Shared.binaryValue,existential,existential,conjunction,conjunction,code]
  simp only [numeral]
  rfl

theorem addValue (z : Nat) (p q : Fm) :
    (num (Shared.binaryValue GraphTemplate.addZ z p q).code : M) =
      Graph.binaryValue Graph.addZ (num z) (num p.code) (num q.code) :=
  binaryValue _ _ addition z p q

theorem mulValue (z : Nat) (p q : Fm) :
    (num (Shared.binaryValue GraphTemplate.mulZ z p q).code : M) =
      Graph.binaryValue Graph.mulZ (num z) (num p.code) (num q.code) :=
  binaryValue _ _ multiplication z p q

theorem powValue (z : Nat) (p q : Fm) :
    (num (Shared.binaryValue GraphTemplate.powZ z p q).code : M) =
      Graph.binaryValue Graph.powZ (num z) (num p.code) (num q.code) :=
  binaryValue _ _ exponentiation z p q

private theorem atom
    (rel : Nat → Nat → Fm) (REL : M → M → M)
    (code : ∀ x y, num (rel x y).code = REL (num x) (num y))
    (d : Nat) (p q : Fm) :
    num (Shared.atom rel d p q).code =
      Translate.atom (num d) (num p.code) (num q.code) REL := by
  rw [Shared.atom,existential,existential,conjunction,conjunction,code]
  simp only [numeral]
  rfl

theorem equal (d : Nat) (p q : Fm) :
    (num (Shared.atom Fm.eq d p q).code : M) =
      Translate.atom (num d) (num p.code) (num q.code) Source.equal :=
  atom _ _ codeEqual d p q

theorem member (d : Nat) (p q : Fm) :
    (num (Shared.atom Fm.mem d p q).code : M) =
      Translate.atom (num d) (num p.code) (num q.code) Source.member :=
  atom _ _ codeMember d p q

theorem restrict (d : Nat) :
    (num (Shared.restrict d).code : M) = Graph.restrict (num d) := by
  rw [Shared.restrict,conjunction,natural,codeMember]
  simp only [numeral]
  rfl

theorem univ (d : Nat) (p q : Fm) :
    (num (Shared.univ d p q).code : M) =
      Graph.univ (num d) (num p.code) (num q.code) := by
  rw [Shared.univ,existential,conjunction,codeAll,codeArrow,restrict]
  simp only [numeral]
  rfl

theorem exist (d : Nat) (p q : Fm) :
    (num (Shared.exist d p q).code : M) =
      Graph.exist (num d) (num p.code) (num q.code) := by
  rw [Shared.exist,existential,conjunction,existential,conjunction,restrict]
  simp only [numeral]
  rfl

theorem binder (d : Nat) (p : Fm) :
    (num (Shared.binder d p).code : M) = Graph.binder (num d) (num p.code) := by
  rw [Shared.binder,existential,conjunction,natural]
  simp only [numeral]
  rfl

theorem term {n : Nat} (r d : Nat) (t : A.Tm n) (z : Nat) :
    (num (Shared.term r d t z).code : M) = Shared.termCode (num r) d t (num z) := by
  induction t generalizing z with
  | var i =>
    by_cases h : i.val < d
    · simp only [Shared.term,Shared.termCode,if_pos h,codeEqual]
      rfl
    · simp only [Shared.term,Shared.termCode,if_neg h,codeEqual]
      rfl
  | zero =>
    rw [Shared.term,Shared.termCode,empty,numeral]
    rfl
  | succ t ih =>
    rw [Shared.term,Shared.termCode,nextValue,ih,numeral]
  | add t u ih jh =>
    rw [Shared.term,Shared.termCode,addValue,ih,jh]
    simp only [numeral]
  | mul t u ih jh =>
    rw [Shared.term,Shared.termCode,mulValue,ih,jh]
    simp only [numeral]
  | pow t u ih jh =>
    rw [Shared.term,Shared.termCode,powValue,ih,jh]
    simp only [numeral]

theorem matrix {n : Nat} (r d : Nat) (p : A.Bd n) :
    (num (Shared.matrix r d p).code : M) = Shared.matrixCode (num r) d p := by
  induction p generalizing d with
  | bot =>
    rw [Shared.matrix,Shared.matrixCode,codeNot,codeAll,codeEqual]
    rfl
  | eq t u =>
    rw [Shared.matrix,Shared.matrixCode,equal,term,term,numeral]
  | lt t u =>
    rw [Shared.matrix,Shared.matrixCode,member,term,term,numeral]
  | imp p q ih jh =>
    rw [Shared.matrix,Shared.matrixCode,codeArrow,ih,jh]
    rfl
  | conj p q ih jh =>
    rw [Shared.matrix,Shared.matrixCode,conjunction,ih,jh]
  | all t p ih =>
    rw [Shared.matrix,Shared.matrixCode,univ,term,ih,numeral]
  | ex t p ih =>
    rw [Shared.matrix,Shared.matrixCode,exist,term,ih,numeral]

theorem blocks {n : Nat} (r d k : Nat) (p : A.Bd n) :
    (num (Shared.blocks r d k p).code : M) = Shared.prefixCode (num r) d k p := by
  induction k generalizing d with
  | zero => exact matrix r d p
  | succ k ih => rw [Shared.blocks,Shared.prefixCode,binder,ih]

theorem body (r : Nat) :
    (num (Shared.body r).code : M) = Shared.bodyCode (num r) :=
  blocks r 0 A.sigmaBlock.arity A.sigmaBlock.body

#print axioms body
#print axioms exponentiation
end LTF.EXPORT.Translation.Quote
