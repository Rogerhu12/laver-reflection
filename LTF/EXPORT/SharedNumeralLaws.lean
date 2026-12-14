import LTF.EXPORT.SharedNumeralSyntax
import LTF.EXPORT.SharedAtoms
import LTF.C.Induction
import LTF.B.FromTape.IndexRename

/-! Existence, naturalness and uniqueness for the actual finite numeral
trees. Relocation hypotheses below are only equalities of the computable
bound-name index forms; they contain no object-language theorem. -/
namespace LTF.EXPORT.Shared.Numerals
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index
open LTF.EXPORT.SchemeBody

private theorem binaryCongr (f : Formula → Formula → Formula) {a b c d : Formula}
    (left : a = b) (right : c = d) : f a c = f b d := by
  cases left
  cases right
  rfl

private def emptyCanonical :
    Arrow (formal 0 0) (imp (formal 0 1) (eq 0 1)) := by
  have source := Tree.generalize 8 (Tree.generalize 4 LTF.C.Hilbert.emptyUnique)
  have names : indices id (all 8 (all 4 (imp (vacuous 8) (imp (vacuous 4) (eq 8 4))))) =
      indices id (all 0 (all 1 (imp (formal 0 0) (imp (formal 0 1) (eq 0 1))))) := by decide
  have target : Tree (all 0 (all 1 (imp (formal 0 0) (imp (formal 0 1) (eq 0 1))))) :=
    Tree.mp (sound names) source
  exact target.specSelf.specSelf

private def successorCanonical :
    Arrow (fromB (LTF.B.succAt 3 0)) (imp (fromB (LTF.B.succAt 3 1)) (eq 0 1)) := by
  have source := Tree.generalize 4
    (Tree.generalize 8 (Tree.generalize 5 LTF.C.Hilbert.succUnique))
  have names : indices id (all 4 (all 8 (all 5
      (imp (Formula.succAt 4 8) (imp (Formula.succAt 4 5) (eq 8 5)))))) =
      indices id (all 3 (all 0 (all 1
        (imp (fromB (LTF.B.succAt 3 0)) (imp (fromB (LTF.B.succAt 3 1)) (eq 0 1)))))) := by decide
  have target : Tree (all 3 (all 0 (all 1
      (imp (fromB (LTF.B.succAt 3 0)) (imp (fromB (LTF.B.succAt 3 1)) (eq 0 1)))))) :=
    Tree.mp (sound names) source
  exact target.specSelf.specSelf.specSelf

private def relocateUnique (k x y : Nat)
    (canonical : Arrow (formal k 0) (imp (formal k 1) (eq 0 1))) :
    Arrow (formal k x) (imp (formal k y) (eq x y)) := by
  by_cases same : x = y
  · subst y
    have out : Seq [formal k x,formal k x] (eq x x) := Seq.ax (.refl x)
    exact out.intro.intro.proof
  · have source := Tree.generalize 0 (Tree.generalize 1 canonical)
    exact (Tree.mp (sound (uniqueIndices k x y same)) source).specSelf.specSelf

private def successorUnique (k : Nat)
    (child : Arrow (formal k 2) (imp (formal k 3) (eq 2 3))) :
    Arrow (formal (k+1) 0) (imp (formal (k+1) 1) (eq 0 1)) := by
  let A := formal (k+1) 0
  let B := formal (k+1) 1
  let L := conj (formal k 2) (fromB (LTF.B.succAt 2 0))
  let R := conj (formal k 3) (fromB (LTF.B.succAt 3 1))
  have a : Seq [B,A] A := Seq.top.weak
  have b : Seq [B,A] B := Seq.top
  have left : Seq [B,A] (ex 2 L) :=
    (Seq.mp.liftTree (stepConversion k 0 2 (by decide)).toTarget).mp a
  have right : Seq [B,A] (ex 3 R) :=
    (Seq.mp.liftTree (stepConversion k 1 3 (by decide)).toTarget).mp b
  have l : Seq [R,L,B,A] L := Seq.top.weak
  have r : Seq [R,L,B,A] R := Seq.top
  have same : Seq [R,L,B,A] (eq 2 3) :=
    ((Seq.mp.liftTree child).mp l.first).mp r.first
  have moved : Seq [R,L,B,A] (fromB (LTF.B.succAt 3 0)) := by
    have move := eqMove (x := 2) (y := 3) (p := fromB (LTF.B.succAt 2 0))
      same l.second (by decide)
    exact move
  have out : Seq [R,L,B,A] (eq 0 1) :=
    ((Seq.mp.liftTree successorCanonical).mp moved).mp r.second
  have a3 : A.occurs 3 = false := outside (k+1) 0 3 (by decide)
  have b3 : B.occurs 3 = false := outside (k+1) 1 3 (by decide)
  have l3 : L.occurs 3 = false := by
    have n := outside k 2 3 (by decide)
    have s : (fromB (LTF.B.succAt 2 0)).occurs 3 = false := by decide
    simp only [L,conj,occurs,n,s,Bool.false_or]
  have mid : Seq [L,B,A] (eq 0 1) :=
    right.weak.obtainEx out (by simp [Fresh,a3,b3,l3]) (by decide)
  have a2 : A.occurs 2 = false := outside (k+1) 0 2 (by decide)
  have b2 : B.occurs 2 = false := outside (k+1) 1 2 (by decide)
  exact (left.obtainEx mid (by simp [Fresh,a2,b2]) (by decide)).intro.intro.proof

/-- Two arbitrary set-variable outputs of the same finite numeral are
equal, by empty-set and successor extensionality. -/
def twoOutputs (k x y : Nat) :
    Arrow (formal k x) (imp (formal k y) (eq x y)) := by
  induction k generalizing x y with
  | zero => exact relocateUnique 0 x y emptyCanonical
  | succ k ih =>
    exact relocateUnique (k+1) x y (successorUnique k (ih 2 3))

/-- A syntactic certificate for the actual copied graph in the consumer. -/
def CopyNames (k x w : Nat) : Prop :=
  indices id ((formal k x).change x w) = indices id (formal k w)

def unique (k x w : Nat) (names : CopyNames k x w) :
    Arrow (conj (formal k x) ((formal k x).change x w)) (eq w x) := by
  have h : Seq [conj (formal k x) ((formal k x).change x w)]
      (conj (formal k x) ((formal k x).change x w)) := Seq.top
  have copy : Seq [conj (formal k x) ((formal k x).change x w)] (formal k w) :=
    (Seq.mp.liftTree (sound names)).mp h.second
  exact (((Seq.mp.liftTree (twoOutputs k w x)).mp copy).mp h.first).intro.proof

private def oldNatural (x : Nat) : Formula := fromB (LTF.B.X.natFm x)

private def zero0 : Arrow (formal 0 0) (oldNatural 0) :=
  (show Seq [] (imp (formal 0 0) (oldNatural 0)) from
    (Seq.mp.liftTree Induction.natBase).inst 0 (by decide)).proof

private def zero1 : Arrow (formal 0 1) (oldNatural 1) :=
  (show Seq [] (imp (formal 0 1) (oldNatural 1)) from
    (Seq.mp.liftTree Induction.natBase).inst 1 (by decide)).proof

private def next01 : Arrow (conj (oldNatural 0) (fromB (LTF.B.succAt 0 1))) (oldNatural 1) := by
  let premise := conj (oldNatural 0) (fromB (LTF.B.succAt 0 1))
  have h : Seq [premise] premise := Seq.top
  have rule : Seq [premise] (imp (oldNatural 0)
      (all 5 (imp (Formula.succAt 0 5) (oldNatural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 0 (by decide)
  have last : Seq [premise] (imp (fromB (LTF.B.succAt 0 1)) (oldNatural 1)) :=
    (rule.mp h.first).inst 1 (by decide)
  exact (last.mp h.second).intro.proof

private def next10 : Arrow (conj (oldNatural 1) (fromB (LTF.B.succAt 1 0))) (oldNatural 0) := by
  let premise := conj (oldNatural 1) (fromB (LTF.B.succAt 1 0))
  have h : Seq [premise] premise := Seq.top
  have rule : Seq [premise] (imp (oldNatural 1)
      (all 5 (imp (Formula.succAt 1 5) (oldNatural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 1 (by decide)
  have last : Seq [premise] (imp (fromB (LTF.B.succAt 1 0)) (oldNatural 0)) :=
    (rule.mp h.first).inst 0 (by decide)
  exact (last.mp h.second).intro.proof

private def eliminate (i : Nat) {p q : Formula} (body : Arrow p q)
    (fresh : q.occurs i = false) : Arrow (ex i p) q := by
  have h : Seq [ex i p] (ex i p) := Seq.top
  have result : Seq [p,ex i p] q := (Seq.mp.liftTree body).mp Seq.top
  exact (h.obtainEx result (by simp [Fresh,ex,occurs]) fresh).intro.proof

private def naturalStep (k x y : Nat) (different : y ≠ x)
    (previous : Arrow (formal k y) (oldNatural y))
    (step : Arrow (conj (oldNatural y) (fromB (LTF.B.succAt y x))) (oldNatural x))
    (fresh : (oldNatural x).occurs y = false) :
    Arrow (formal (k+1) x) (oldNatural x) :=
  follow (stepConversion k x y different).toTarget
    (eliminate y (follow (SchemeBody.both previous (SchemeBody.same _)) step) fresh)

private def canonicalNatural (k : Nat) :
    Arrow (formal k 0) (oldNatural 0) × Arrow (formal k 1) (oldNatural 1) := by
  induction k with
  | zero => exact ⟨zero0,zero1⟩
  | succ k ih =>
    exact ⟨naturalStep k 0 1 (by decide) ih.2 next10 (by decide),
      naturalStep k 1 0 (by decide) ih.1 next01 (by decide)⟩

/-- The capture-avoiding guard at x has the same bound-name index form
as the guard with its free argument at zero. This is a finite syntax check. -/
def NaturalNames (x : Nat) : Prop :=
  indices (atBinder 0 id) (fromB (LTF.B.X.natFm 0)) =
    indices (atBinder x id) (Environment.natural x)

private instance (k x w : Nat) : Decidable (CopyNames k x w) := by
  unfold CopyNames
  infer_instance

private instance (x : Nat) : Decidable (NaturalNames x) := by
  unfold NaturalNames
  infer_instance

/-- A single executable syntax check for a numeral leaf. -/
def check (k x w : Nat) : Bool := decide (CopyNames k x w ∧ NaturalNames x)

theorem copyNamesOfCheck {k x w : Nat} (h : check k x w = true) : CopyNames k x w := by
  unfold check at h
  exact (of_decide_eq_true h).1

theorem naturalNamesOfCheck {k x w : Nat} (h : check k x w = true) : NaturalNames x := by
  unfold check at h
  exact (of_decide_eq_true h).2

/-- Compare only the free argument of the natural-number template.
Capture-avoiding substitution already supplies all binder freshness. -/
theorem naturalNames (x : Nat) : NaturalNames x := by
  have same :
      indices (atBinder 0 id) (fromB (LTF.B.X.natFm 0)) =
        indices (LTF.B.Fm.setAt (atBinder x id) 0 (atBinder x id x))
          (fromB (LTF.B.X.natFm 0)) := by
    apply congrOnFree
    intro i hi
    by_cases zero : i = 0
    · subst i
      simp [LTF.B.Fm.setAt,atBinder]
    · have closed : (LTF.B.X.natFm 0).free i = false :=
        LTF.B.ArithGraph.nat0_closed zero
      have bad : false = true := closed.symm.trans hi
      cases bad
  exact same.trans (subCAIndices (LTF.B.X.natFm 0) 0 x (atBinder x id)).symm

/-- The ordinary copy needs exactly its actual free-for certificate. -/
theorem copyNamesOfAllowed (k x w : Nat)
    (safe : (formal k x).allowed x w = true) : CopyNames k x w := by
  have moved := changeSafe (formal k x) x w id safe
  have names := sameIndices k x w (LTF.B.Fm.setAt id x (id w)) id
    (by simp [LTF.B.Fm.setAt])
  exact moved.trans names

/-- Prove the existing executable check without evaluating the large
natural-number guard. Only the actual numeral substitution remains. -/
theorem checkOfAllowed (k x w : Nat)
    (safe : (formal k x).allowed x w = true) : check k x w = true := by
  have certificates : CopyNames k x w ∧ NaturalNames x :=
    ⟨copyNamesOfAllowed k x w safe,naturalNames x⟩
  unfold check
  exact decide_eq_true certificates

def natural (k x : Nat) (names : NaturalNames x) :
    Arrow (formal k x) (Environment.natural x) := by
  have f := sameIndices k 0 x (atBinder 0 id) (atBinder x id)
    (by simp [atBinder])
  have e : indices id (all 0 (imp (formal k 0) (oldNatural 0))) =
      indices id (all x (imp (formal k x) (Environment.natural x))) := by
    change all 0 (imp (indices (atBinder 0 id) (formal k 0))
      (indices (atBinder 0 id) (oldNatural 0))) =
      all 0 (imp (indices (atBinder x id) (formal k x))
        (indices (atBinder x id) (Environment.natural x)))
    exact congrArg (all 0) (binaryCongr imp f names)
  exact (Tree.mp (sound e) (Tree.generalize 0 (canonicalNatural k).1)).specSelf

def strongExistence (k x : Nat) (names : NaturalNames x) :
    Tree (ex x (conj (Environment.natural x) (formal k x))) := by
  have h : Seq [formal k x,ex x (formal k x)] (formal k x) := Seq.top
  have n : Seq [formal k x,ex x (formal k x)] (Environment.natural x) :=
    (Seq.mp.liftTree (natural k x names)).mp h
  have d : Seq [ex x (formal k x)] (ex x (conj (Environment.natural x) (formal k x))) :=
    (show Seq [ex x (formal k x)] (ex x (formal k x)) from Seq.top).obtainEx
      (Seq.witness x (n.pair h)) (by simp [Fresh,ex,occurs]) (by simp [ex,occurs])
  exact Tree.mp d.intro.proof (existence k x)

def strongTotal (c : Formula) (k x : Nat) (names : NaturalNames x) :
    Tree (imp c (ex x (conj (Environment.natural x) (formal k x)))) :=
  (show Seq [c] (ex x (conj (Environment.natural x) (formal k x))) from
    Seq.mp.liftTree (strongExistence k x names)).intro.proof

#print axioms naturalNames
#print axioms copyNamesOfAllowed
#print axioms checkOfAllowed
#print axioms twoOutputs
#print axioms unique
#print axioms natural
#print axioms strongExistence
#print axioms strongTotal
end LTF.EXPORT.Shared.Numerals
