import LTF.EXPORT.SharedFormulaSyntax
import LTF.EXPORT.SharedAtoms
import LTF.EXPORT.SchemeBodyAlpha
import LTF.EXPORT.SharedFixedSyntax
import LTF.EXPORT.TranslationFixedNames
import LTF.EXPORT.SharedValueIndices
import LTF.EXPORT.SharedBoundIndices
import LTF.EXPORT.SharedIndexRename

/-! Normalize the actual fixed source formula by finite, checked
syntax. Logical conversion of existential and variable graphs is
separate from equality of bound-name index forms. -/
namespace LTF.EXPORT.Shared.Origin
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term BForm)
open LTF.EXPORT.SchemeBody (Arrow Convert)
open LTF.EXPORT.SchemeBody.Index (indices)

def rawBound {n : Nat} (r d : Nat) (t : Term n) : Formula :=
  Atoms.variableSource .membership d (d+1) (d+2) (formalValue r d t (d+2))

def rawMatrix {n : Nat} (r d : Nat) : BForm n → Formula
  | .eq t u => ex d (ex (d+1)
      (conj (formalValue r d t d) (conj (formalValue r d u (d+1)) (eq d (d+1)))))
  | .lt t u => ex d (ex (d+1)
      (conj (formalValue r d t d) (conj (formalValue r d u (d+1)) (mem d (d+1)))))
  | .neg p => neg (rawMatrix r d p)
  | .imp p q => imp (rawMatrix r d p) (rawMatrix r d q)
  | .and p q => conj (rawMatrix r d p) (rawMatrix r d q)
  | .all t p => all d (imp (Environment.natural d)
      (imp (rawBound r d t) (rawMatrix r (d+1) p)))
  | .ex t p => neg (all d (imp (Environment.natural d)
      (neg (conj (rawBound r d t) (rawMatrix r (d+1) p)))))

def rawBlocks {n : Nat} (r d : Nat) : Nat → BForm n → Formula
  | 0,p => rawMatrix r d p
  | k+1,p => neg (all d (imp (Environment.natural d) (neg (rawBlocks r (d+1) k p))))

def rawBody (r : Nat) : Formula := rawBlocks r 0 2 Laver.Arith.matrix

private def doubleIntro (p : Formula) : Arrow p (neg (neg p)) := by
  have yes : Seq [neg p,p] p := Seq.top.weak
  have no : Seq [neg p,p] (neg p) := Seq.top
  exact (Seq.deny yes no).intro.proof

def compact (x : Nat) (p q : Formula) :
    Convert (neg (all x (imp p (neg q)))) (ex x (conj p q)) :=
  ⟨SchemeBody.compact x p q,
    SchemeBody.negate (SchemeBody.under x (doubleIntro (imp p (neg q))))⟩

def boundReady {n : Nat} (r d : Nat) (t : Term n) : Bool :=
  !(formalValue r d t (d+2)).occurs (d+1) &&
    decide (indices id (Quantifiers.bound d (d+2) (formalValue r d t (d+2))) =
      indices id (Quantifiers.bound d (d+1) (formalValue r d t (d+1))))

/-- The concrete readiness checks use only the term allocator's size.
The free-occurrence and bound-index conditions follow structurally. -/
theorem boundReadyOfRoom {n : Nat} (r d : Nat) (t : Term n)
    (room : ValueIndices.freshTop (d+2) t < r) :
    boundReady r d t = true := by
  have fresh := BoundIndices.outside r d t room
  have same := BoundIndices.same r d t room
  simp [boundReady,fresh,same]

def convertBound {n : Nat} (r d : Nat) (t : Term n)
    (checked : boundReady r d t = true) :
    Convert (rawBound r d t) (Quantifiers.bound d (d+1) (formalValue r d t (d+1))) := by
  obtain ⟨free,same⟩ := Bool.and_eq_true_iff.mp checked
  have fresh : (formalValue r d t (d+2)).occurs (d+1) = false := by
    simpa using free
  have identical : indices id (Quantifiers.bound d (d+2) (formalValue r d t (d+2))) =
      indices id (Quantifiers.bound d (d+1) (formalValue r d t (d+1))) :=
    of_decide_eq_true same
  have forward : Arrow (rawBound r d t)
      (Quantifiers.bound d (d+2) (formalValue r d t (d+2))) :=
    Atoms.variableForward .membership d (d+1) (d+2) _
      (by omega) (by omega) fresh
  have backward : Arrow (Quantifiers.bound d (d+2) (formalValue r d t (d+2)))
      (rawBound r d t) :=
    Atoms.variableBackward .membership d (d+1) (d+2) _
      (by omega) (by omega) (by omega) fresh
  exact ⟨SchemeBody.follow forward (SchemeBody.Index.sound identical),
    SchemeBody.follow (SchemeBody.Index.sound identical.symm) backward⟩

def ready {n : Nat} (r d : Nat) : BForm n → Bool
  | .eq _ _ | .lt _ _ => true
  | .neg p => ready r d p
  | .imp p q | .and p q => ready r d p && ready r d q
  | .all t p | .ex t p => boundReady r d t && ready r (d+1) p

def convertMatrix {n : Nat} (r d : Nat) (p : BForm n)
    (checked : ready r d p = true) : Convert (rawMatrix r d p) (sourceMatrix r d p) :=
  match p with
  | .eq _ _ => Convert.refl _
  | .lt _ _ => Convert.refl _
  | .neg q => (convertMatrix r d q checked).flip
  | .imp p q =>
      (convertMatrix r d p (Bool.and_eq_true_iff.mp checked).1).imply
        (convertMatrix r d q (Bool.and_eq_true_iff.mp checked).2)
  | .and p q =>
      (convertMatrix r d p (Bool.and_eq_true_iff.mp checked).1).pair
        (convertMatrix r d q (Bool.and_eq_true_iff.mp checked).2)
  | .all t p =>
      Convert.forallAt d
        ((Convert.refl (Environment.natural d)).imply
          ((convertBound r d t (Bool.and_eq_true_iff.mp checked).1).imply
            (convertMatrix r (d+1) p (Bool.and_eq_true_iff.mp checked).2)))
  | .ex t p =>
      (compact d (Environment.natural d)
        (conj (rawBound r d t) (rawMatrix r (d+1) p))).chain
          (Convert.existsAt d
            ((Convert.refl (Environment.natural d)).pair
              ((convertBound r d t (Bool.and_eq_true_iff.mp checked).1).pair
                (convertMatrix r (d+1) p (Bool.and_eq_true_iff.mp checked).2))))
termination_by structural p

def blocksReady {n : Nat} (r d : Nat) : Nat → BForm n → Bool
  | 0,p => ready r d p
  | k+1,p => blocksReady r (d+1) k p

def convertBlocks {n : Nat} (r d k : Nat) (p : BForm n)
    (checked : blocksReady r d k p = true) :
    Convert (rawBlocks r d k p) (sourceBlocks r d k p) :=
  match k with
  | 0 => convertMatrix r d p checked
  | k+1 =>
      (compact d (Environment.natural d) (rawBlocks r (d+1) k p)).chain
        (Convert.existsAt d
          ((Convert.refl (Environment.natural d)).pair
            (convertBlocks r (d+1) k p checked)))
termination_by structural k

def shifted : Formula := fromB (B.sigmaHat.body.subCA 0 Shared.parameter)

open FixedSyntax

private theorem sourceReady000 : ready parameter 3 p000 = true :=
  rfl

private theorem sourceReady001 : ready parameter 3 p001 = true :=
  rfl

private theorem sourceReady002 : ready parameter 5 p002 = true :=
  rfl

private theorem sourceBound003 : boundReady parameter 4 t026 = true :=
  boundReadyOfRoom parameter 4 t026 (by decide +kernel)

private theorem sourceReady003 : ready parameter 4 p003 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound003,sourceReady002⟩

private theorem sourceBound004 : boundReady parameter 3 t017 = true :=
  boundReadyOfRoom parameter 3 t017 (by decide +kernel)

private theorem sourceReady004 : ready parameter 3 p004 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound004,sourceReady003⟩

private theorem sourceReady005 : ready parameter 3 p005 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady001,sourceReady004⟩

private theorem sourceReady006 : ready parameter 3 p006 = true :=
  sourceReady005

private theorem sourceReady007 : ready parameter 3 p007 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady000,sourceReady006⟩

private theorem sourceBound008 : boundReady parameter 2 t005 = true :=
  boundReadyOfRoom parameter 2 t005 (by decide +kernel)

private theorem sourceReady008 : ready parameter 2 p008 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound008,sourceReady007⟩

private theorem sourceReady009 : ready parameter 2 p009 = true :=
  rfl

private theorem sourceReady010 : ready parameter 2 p010 = true :=
  rfl

private theorem sourceReady011 : ready parameter 5 p011 = true :=
  rfl

private theorem sourceReady012 : ready parameter 7 p012 = true :=
  rfl

private theorem sourceBound013 : boundReady parameter 6 t062 = true :=
  boundReadyOfRoom parameter 6 t062 (by decide +kernel)

private theorem sourceReady013 : ready parameter 6 p013 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound013,sourceReady012⟩

private theorem sourceBound014 : boundReady parameter 5 t052 = true :=
  boundReadyOfRoom parameter 5 t052 (by decide +kernel)

private theorem sourceReady014 : ready parameter 5 p014 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound014,sourceReady013⟩

private theorem sourceReady015 : ready parameter 5 p015 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady011,sourceReady014⟩

private theorem sourceBound016 : boundReady parameter 4 t020 = true :=
  boundReadyOfRoom parameter 4 t020 (by decide +kernel)

private theorem sourceReady016 : ready parameter 4 p016 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound016,sourceReady015⟩

private theorem sourceBound017 : boundReady parameter 3 t010 = true :=
  boundReadyOfRoom parameter 3 t010 (by decide +kernel)

private theorem sourceReady017 : ready parameter 3 p017 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound017,sourceReady016⟩

private theorem sourceBound018 : boundReady parameter 2 t004 = true :=
  boundReadyOfRoom parameter 2 t004 (by decide +kernel)

private theorem sourceReady018 : ready parameter 2 p018 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound018,sourceReady017⟩

private theorem sourceReady019 : ready parameter 3 p019 = true :=
  rfl

private theorem sourceReady020 : ready parameter 3 p020 = true :=
  rfl

private theorem sourceReady021 : ready parameter 5 p021 = true :=
  rfl

private theorem sourceBound022 : boundReady parameter 4 t087 = true :=
  boundReadyOfRoom parameter 4 t087 (by decide +kernel)

private theorem sourceReady022 : ready parameter 4 p022 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound022,sourceReady021⟩

private theorem sourceBound023 : boundReady parameter 3 t017 = true :=
  boundReadyOfRoom parameter 3 t017 (by decide +kernel)

private theorem sourceReady023 : ready parameter 3 p023 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound023,sourceReady022⟩

private theorem sourceReady024 : ready parameter 3 p024 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady020,sourceReady023⟩

private theorem sourceReady025 : ready parameter 3 p025 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady019,sourceReady024⟩

private theorem sourceReady026 : ready parameter 3 p026 = true :=
  rfl

private theorem sourceReady027 : ready parameter 5 p027 = true :=
  rfl

private theorem sourceBound028 : boundReady parameter 4 t087 = true :=
  boundReadyOfRoom parameter 4 t087 (by decide +kernel)

private theorem sourceReady028 : ready parameter 4 p028 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound028,sourceReady027⟩

private theorem sourceBound029 : boundReady parameter 3 t017 = true :=
  boundReadyOfRoom parameter 3 t017 (by decide +kernel)

private theorem sourceReady029 : ready parameter 3 p029 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound029,sourceReady028⟩

private theorem sourceReady030 : ready parameter 3 p030 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady001,sourceReady029⟩

private theorem sourceReady031 : ready parameter 3 p031 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady026,sourceReady030⟩

private theorem sourceReady032 : ready parameter 3 p032 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady025,sourceReady031⟩

private theorem sourceBound033 : boundReady parameter 2 t004 = true :=
  boundReadyOfRoom parameter 2 t004 (by decide +kernel)

private theorem sourceReady033 : ready parameter 2 p033 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound033,sourceReady032⟩

private theorem sourceReady034 : ready parameter 9 p034 = true :=
  rfl

private theorem sourceReady035 : ready parameter 11 p035 = true :=
  rfl

private theorem sourceBound036 : boundReady parameter 10 t122 = true :=
  boundReadyOfRoom parameter 10 t122 (by decide +kernel)

private theorem sourceReady036 : ready parameter 10 p036 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound036,sourceReady035⟩

private theorem sourceBound037 : boundReady parameter 9 t112 = true :=
  boundReadyOfRoom parameter 9 t112 (by decide +kernel)

private theorem sourceReady037 : ready parameter 9 p037 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound037,sourceReady036⟩

private theorem sourceReady038 : ready parameter 9 p038 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady034,sourceReady037⟩

private theorem sourceReady039 : ready parameter 9 p039 = true :=
  rfl

private theorem sourceReady040 : ready parameter 11 p040 = true :=
  rfl

private theorem sourceBound041 : boundReady parameter 10 t147 = true :=
  boundReadyOfRoom parameter 10 t147 (by decide +kernel)

private theorem sourceReady041 : ready parameter 10 p041 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound041,sourceReady040⟩

private theorem sourceBound042 : boundReady parameter 9 t112 = true :=
  boundReadyOfRoom parameter 9 t112 (by decide +kernel)

private theorem sourceReady042 : ready parameter 9 p042 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound042,sourceReady041⟩

private theorem sourceReady043 : ready parameter 9 p043 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady039,sourceReady042⟩

private theorem sourceReady044 : ready parameter 9 p044 = true :=
  rfl

private theorem sourceReady045 : ready parameter 11 p045 = true :=
  rfl

private theorem sourceBound046 : boundReady parameter 10 t159 = true :=
  boundReadyOfRoom parameter 10 t159 (by decide +kernel)

private theorem sourceReady046 : ready parameter 10 p046 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound046,sourceReady045⟩

private theorem sourceBound047 : boundReady parameter 9 t112 = true :=
  boundReadyOfRoom parameter 9 t112 (by decide +kernel)

private theorem sourceReady047 : ready parameter 9 p047 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound047,sourceReady046⟩

private theorem sourceReady048 : ready parameter 9 p048 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady044,sourceReady047⟩

private theorem sourceReady049 : ready parameter 9 p049 = true :=
  rfl

private theorem sourceReady050 : ready parameter 11 p050 = true :=
  rfl

private theorem sourceBound051 : boundReady parameter 10 t170 = true :=
  boundReadyOfRoom parameter 10 t170 (by decide +kernel)

private theorem sourceReady051 : ready parameter 10 p051 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound051,sourceReady050⟩

private theorem sourceBound052 : boundReady parameter 9 t112 = true :=
  boundReadyOfRoom parameter 9 t112 (by decide +kernel)

private theorem sourceReady052 : ready parameter 9 p052 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound052,sourceReady051⟩

private theorem sourceReady053 : ready parameter 9 p053 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady049,sourceReady052⟩

private theorem sourceReady054 : ready parameter 11 p054 = true :=
  rfl

private theorem sourceBound055 : boundReady parameter 10 t184 = true :=
  boundReadyOfRoom parameter 10 t184 (by decide +kernel)

private theorem sourceReady055 : ready parameter 10 p055 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound055,sourceReady054⟩

private theorem sourceBound056 : boundReady parameter 9 t112 = true :=
  boundReadyOfRoom parameter 9 t112 (by decide +kernel)

private theorem sourceReady056 : ready parameter 9 p056 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound056,sourceReady055⟩

private theorem sourceReady057 : ready parameter 9 p057 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady049,sourceReady056⟩

private theorem sourceReady058 : ready parameter 9 p058 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady053,sourceReady057⟩

private theorem sourceReady059 : ready parameter 9 p059 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady048,sourceReady058⟩

private theorem sourceReady060 : ready parameter 9 p060 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady043,sourceReady059⟩

private theorem sourceReady061 : ready parameter 9 p061 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady038,sourceReady060⟩

private theorem sourceBound062 : boundReady parameter 8 t192 = true :=
  boundReadyOfRoom parameter 8 t192 (by decide +kernel)

private theorem sourceReady062 : ready parameter 8 p062 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound062,sourceReady061⟩

private theorem sourceBound063 : boundReady parameter 7 t067 = true :=
  boundReadyOfRoom parameter 7 t067 (by decide +kernel)

private theorem sourceReady063 : ready parameter 7 p063 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound063,sourceReady062⟩

private theorem sourceBound064 : boundReady parameter 6 t055 = true :=
  boundReadyOfRoom parameter 6 t055 (by decide +kernel)

private theorem sourceReady064 : ready parameter 6 p064 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound064,sourceReady063⟩

private theorem sourceBound065 : boundReady parameter 5 t031 = true :=
  boundReadyOfRoom parameter 5 t031 (by decide +kernel)

private theorem sourceReady065 : ready parameter 5 p065 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound065,sourceReady064⟩

private theorem sourceBound066 : boundReady parameter 4 t020 = true :=
  boundReadyOfRoom parameter 4 t020 (by decide +kernel)

private theorem sourceReady066 : ready parameter 4 p066 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound066,sourceReady065⟩

private theorem sourceBound067 : boundReady parameter 3 t010 = true :=
  boundReadyOfRoom parameter 3 t010 (by decide +kernel)

private theorem sourceReady067 : ready parameter 3 p067 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound067,sourceReady066⟩

private theorem sourceBound068 : boundReady parameter 2 t004 = true :=
  boundReadyOfRoom parameter 2 t004 (by decide +kernel)

private theorem sourceReady068 : ready parameter 2 p068 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound068,sourceReady067⟩

private theorem sourceReady069 : ready parameter 2 p069 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady033,sourceReady068⟩

private theorem sourceReady070 : ready parameter 2 p070 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady018,sourceReady069⟩

private theorem sourceReady071 : ready parameter 2 p071 = true :=
  rfl

private theorem sourceReady072 : ready parameter 2 p072 = true :=
  sourceReady071

private theorem sourceReady073 : ready parameter 2 p073 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady072,sourceReady008⟩

private theorem sourceReady074 : ready parameter 2 p074 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady070,sourceReady073⟩

private theorem sourceReady075 : ready parameter 2 p075 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady010,sourceReady074⟩

private theorem sourceReady076 : ready parameter 2 p076 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady009,sourceReady075⟩

private theorem fixedReady : blocksReady Shared.parameter 0 2 Laver.Arith.matrix = true := by
  change ready parameter 2 Laver.Arith.matrix = true
  rw [← FixedSyntax.matrixSame]
  exact sourceReady076


/- The two translators differ only in their allocation of bound names.
Compare the arithmetic syntax before expanding its fixed graph templates. -/
namespace IndexComparison

private abbrev idx (σ : Nat → Nat) (p : Formula) : Formula :=
  LTF.B.FromTape.Body.Witness.Index.indices σ p

private abbrev ibind (x : Nat) (σ : Nat → Nat) : Nat → Nat :=
  LTF.B.FromTape.Body.Witness.Index.atBinder x σ

private def twice (m : Nat) (σ : Nat → Nat) : Nat → Nat :=
  ibind (m+1) (ibind m σ)

private theorem nameZero (r d : Nat) :
    ValueIndices.nameAt r (d+1) 0 = d := by
  unfold ValueIndices.nameAt
  rw [if_pos (by omega)]
  omega

private theorem nameAway (r d i x : Nat) (low : d ≤ x) (room : x < r) :
    ValueIndices.nameAt r d i ≠ x := by
  unfold ValueIndices.nameAt
  by_cases old : i < d
  · rw [if_pos old]
    omega
  · rw [if_neg old]
    omega

private theorem bindSame {x y i j : Nat} (σ τ : Nat → Nat)
    (source : i ≠ x) (target : j ≠ y) (same : σ i = τ j) :
    ibind x σ i = ibind y τ j := by
  simp only [ibind,LTF.B.FromTape.Body.Witness.Index.atBinder,
    if_neg source,if_neg target]
  exact congrArg (fun k : Nat => k+1) same

private theorem nextEnvironment {n m : Nat} (r d : Nat)
    (ρ : Fin n → Fin m) (σ τ : Nat → Nat) (room : d < r)
    (env : ∀ i, σ (ρ i).val = τ (ValueIndices.nameAt r d i.val)) :
    ∀ i, ibind m σ (B.ArithGraph.extend ρ i).val =
      ibind d τ (ValueIndices.nameAt r (d+1) i.val) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · change ibind m σ m = ibind d τ (ValueIndices.nameAt r (d+1) 0)
    rw [nameZero]
    simp [ibind,LTF.B.FromTape.Body.Witness.Index.atBinder]
  · intro j
    change ibind m σ (ρ j).val =
      ibind d τ (ValueIndices.nameAt r (d+1) (j.val+1))
    rw [ValueIndices.nameAt_lift]
    exact bindSame σ τ (Nat.ne_of_lt (ρ j).isLt)
      (nameAway r d j.val d (Nat.le_refl d) room) (env j)

private theorem twiceEnvironment {n m : Nat} (r d u : Nat)
    (ρ : Fin n → Fin m) (σ τ : Nat → Nat)
    (env : ∀ i, σ (ρ i).val = τ (ValueIndices.nameAt r d i.val))
    (low : d ≤ u) (room : u+1 < r) :
    ∀ i, twice m σ (ρ i).val =
      twice u τ (ValueIndices.nameAt r d i.val) := by
  intro i
  have src0 : (ρ i).val ≠ m := Nat.ne_of_lt (ρ i).isLt
  have src1 : (ρ i).val ≠ m+1 := by have h := (ρ i).isLt; omega
  have dst0 := nameAway r d i.val u low (by omega)
  have dst1 := nameAway r d i.val (u+1) (by omega) room
  simp only [twice,ibind,LTF.B.FromTape.Body.Witness.Index.atBinder,
    if_neg src0,if_neg src1,if_neg dst0,if_neg dst1]
  exact congrArg (fun k : Nat => k+1+1) (env i)

private theorem firstFresh (m d : Nat) (σ τ : Nat → Nat) :
    twice m σ m = twice d τ d := by
  have hm : m ≠ m+1 := by omega
  have hd : d ≠ d+1 := by omega
  simp [twice,ibind,LTF.B.FromTape.Body.Witness.Index.atBinder,hm,hd]

private theorem secondFresh (m d : Nat) (σ τ : Nat → Nat) :
    twice m σ (m+1) = twice d τ (d+1) := by
  simp [twice,ibind,LTF.B.FromTape.Body.Witness.Index.atBinder]

private theorem negAt (σ τ : Nat → Nat) {p q : Formula}
    (h : idx σ p = idx τ q) : idx σ (neg p) = idx τ (neg q) :=
  congrArg Formula.neg h

private theorem impAt (σ τ : Nat → Nat) {p q p' q' : Formula}
    (hp : idx σ p = idx τ p') (hq : idx σ q = idx τ q') :
    idx σ (imp p q) = idx τ (imp p' q') := by
  change imp (idx σ p) (idx σ q) = imp (idx τ p') (idx τ q')
  rw [hp,hq]

private theorem andAt (σ τ : Nat → Nat) {p q p' q' : Formula}
    (hp : idx σ p = idx τ p') (hq : idx σ q = idx τ q') :
    idx σ (conj p q) = idx τ (conj p' q') := by
  change conj (idx σ p) (idx σ q) = conj (idx τ p') (idx τ q')
  rw [hp,hq]

private theorem allAt (σ τ : Nat → Nat) {m d : Nat} {p q : Formula}
    (h : idx (ibind m σ) p = idx (ibind d τ) q) :
    idx σ (all m p) = idx τ (all d q) :=
  congrArg (all 0) h

private theorem exAt (σ τ : Nat → Nat) {m d : Nat} {p q : Formula}
    (h : idx (ibind m σ) p = idx (ibind d τ) q) :
    idx σ (ex m p) = idx τ (ex d q) :=
  congrArg (fun a : Formula => neg (all 0 (neg a))) h

private theorem naturalAt (m d : Nat) (σ τ : Nat → Nat) :
    idx (ibind m σ) (fromB (B.ArithGraph.natural (Fin.last m)).body) =
      idx (ibind d τ) (Environment.natural d) :=
  LTF.B.FromTape.Body.Witness.Index.naturalIndices m d (ibind m σ) (ibind d τ)
    (by simp [ibind,LTF.B.FromTape.Body.Witness.Index.atBinder])

private theorem eqFresh (m d : Nat) (σ τ : Nat → Nat) :
    idx (twice m σ)
      (fromB (B.ArithGraph.eq (Fin.last m).castSucc (Fin.last (m+1))).body) =
      idx (twice d τ) (eq d (d+1)) := by
  change eq (twice m σ m) (twice m σ (m+1)) =
    eq (twice d τ d) (twice d τ (d+1))
  rw [firstFresh m d σ τ,secondFresh m d σ τ]

private theorem memFresh (m d : Nat) (σ τ : Nat → Nat) :
    idx (twice m σ)
      (fromB (B.ArithGraph.mem (Fin.last m).castSucc (Fin.last (m+1))).body) =
      idx (twice d τ) (mem d (d+1)) := by
  change mem (twice m σ m) (twice m σ (m+1)) =
    mem (twice d τ d) (twice d τ (d+1))
  rw [firstFresh m d σ τ,secondFresh m d σ τ]

private theorem atomIndices {n m : Nat}
    (rel : B.ArithGraph.Binary) (R : Nat → Nat → Formula)
    (r d : Nat) (t u : Term n) (ρ : Fin n → Fin m) (σ τ : Nat → Nat)
    (env : ∀ i, σ (ρ i).val = τ (ValueIndices.nameAt r d i.val))
    (leftRoom : ValueIndices.freshTop d t < r)
    (rightRoom : ValueIndices.freshTop (d+1) u < r)
    (kernel : idx (twice m σ)
      (fromB (rel (Fin.last m).castSucc (Fin.last (m+1))).body) =
      idx (twice d τ) (R d (d+1))) :
    idx σ (fromB (B.ArithGraph.atom rel ρ t u).body) =
      idx τ (ex d (ex (d+1)
        (conj (formalValue r d t d)
          (conj (formalValue r d u (d+1)) (R d (d+1)))))) := by
  have bound : d+1 < r :=
    Nat.lt_of_le_of_lt (ValueIndices.start_le (d+1) u) rightRoom
  have inputs : ∀ i, twice m σ ((B.ArithGraph.u₂ ∘ ρ) i).val =
      twice d τ (ValueIndices.nameAt r d i.val) :=
    twiceEnvironment r d d ρ σ τ env (Nat.le_refl d) bound
  have left := ValueIndices.valueIndices r d d t (B.ArithGraph.u₂ ∘ ρ)
    (Fin.last m).castSucc (twice m σ) (twice d τ) inputs
    (firstFresh m d σ τ) (Nat.le_refl d) leftRoom
  have right := ValueIndices.valueIndices r d (d+1) u (B.ArithGraph.u₂ ∘ ρ)
    (Fin.last (m+1)) (twice m σ) (twice d τ) inputs
    (secondFresh m d σ τ) (by omega) rightRoom
  change idx σ (ex m (ex (m+1)
      (conj (fromB (B.ArithGraph.value t (B.ArithGraph.u₂ ∘ ρ)
        (Fin.last m).castSucc).body)
        (conj (fromB (B.ArithGraph.value u (B.ArithGraph.u₂ ∘ ρ)
          (Fin.last (m+1))).body)
          (fromB (rel (Fin.last m).castSucc (Fin.last (m+1))).body))))) = _
  apply exAt σ τ
  apply exAt (ibind m σ) (ibind d τ)
  exact andAt (twice m σ) (twice d τ) left
    (andAt (twice m σ) (twice d τ) right kernel)

private theorem formalZero {n : Nat} (r d z : Nat) :
    formalValue r (d+1) (.var (0 : Fin (n+1))) z = eq d z := by
  change eq (ValueIndices.nameAt r (d+1) 0) z = eq d z
  rw [nameZero]

private theorem boundIndices {n m : Nat} (r d : Nat) (t : Term n)
    (ρ : Fin n → Fin m) (σ τ : Nat → Nat)
    (env : ∀ i, σ (ρ i).val = τ (ValueIndices.nameAt r d i.val))
    (room : ValueIndices.freshTop (d+2) t < r) :
    idx (ibind m σ) (fromB (B.ArithGraph.atom B.ArithGraph.mem
      (B.ArithGraph.extend ρ) (.var 0) t.lift).body) =
      idx (ibind d τ) (rawBound r d t) := by
  have bound : d+2 < r :=
    Nat.lt_of_le_of_lt (ValueIndices.start_le (d+2) t) room
  have leftRoom : ValueIndices.freshTop (d+1) (.var (0 : Fin (n+1))) < r := by
    change d+1 < r
    omega
  have rightRoom : ValueIndices.freshTop (d+1+1) t.lift < r := by
    rw [ValueIndices.top_lift]
    exact room
  have h := atomIndices B.ArithGraph.mem Formula.mem r (d+1) (.var 0) t.lift
    (B.ArithGraph.extend ρ) (ibind m σ) (ibind d τ)
    (nextEnvironment r d ρ σ τ (by omega) env) leftRoom rightRoom
    (memFresh (m+1) (d+1) (ibind m σ) (ibind d τ))
  rw [formalZero,ValueIndices.formal_lift] at h
  exact h

def matrixTop {n : Nat} (d : Nat) (p : BForm n) : Nat :=
  match p with
  | .eq t u | .lt t u =>
      max (ValueIndices.freshTop d t) (ValueIndices.freshTop (d+1) u)
  | .neg p => matrixTop d p
  | .imp p q | .and p q => max (matrixTop d p) (matrixTop d q)
  | .all t p | .ex t p =>
      max (ValueIndices.freshTop (d+2) t) (matrixTop (d+1) p)
termination_by structural p

private def MatrixProperty {n : Nat} (r : Nat) (p : BForm n) : Prop :=
  ∀ {m : Nat} (d : Nat) (ρ : Fin n → Fin m) (σ τ : Nat → Nat),
    (∀ i, σ (ρ i).val = τ (ValueIndices.nameAt r d i.val)) →
    matrixTop d p < r →
    idx σ (fromB (B.ArithGraph.formula p.toForm ρ).body) =
      idx τ (rawMatrix r d p)

private theorem allMatrices {n : Nat} (r : Nat) (p : BForm n) :
    MatrixProperty r p := by
  induction p with
  | eq t u =>
    intro m d ρ σ τ env room
    exact atomIndices B.ArithGraph.eq Formula.eq r d t u ρ σ τ env
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) room)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) room)
      (eqFresh m d σ τ)
  | lt t u =>
    intro m d ρ σ τ env room
    exact atomIndices B.ArithGraph.mem Formula.mem r d t u ρ σ τ env
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) room)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) room)
      (memFresh m d σ τ)
  | neg p ih =>
    intro m d ρ σ τ env room
    exact negAt σ τ (ih d ρ σ τ env room)
  | imp p q ih jh =>
    intro m d ρ σ τ env room
    exact impAt σ τ
      (ih d ρ σ τ env (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) room))
      (jh d ρ σ τ env (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) room))
  | and p q ih jh =>
    intro m d ρ σ τ env room
    exact andAt σ τ
      (ih d ρ σ τ env (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) room))
      (jh d ρ σ τ env (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) room))
  | all t p ih =>
    intro m d ρ σ τ env room
    have boundRoom : ValueIndices.freshTop (d+2) t < r :=
      Nat.lt_of_le_of_lt (Nat.le_max_left _ _) room
    have childRoom : matrixTop (d+1) p < r :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) room
    have bound : d+2 < r :=
      Nat.lt_of_le_of_lt (ValueIndices.start_le (d+2) t) boundRoom
    have inputs := nextEnvironment r d ρ σ τ (by omega) env
    have child := ih (d+1) (B.ArithGraph.extend ρ) (ibind m σ) (ibind d τ)
      inputs childRoom
    apply allAt σ τ
    exact impAt (ibind m σ) (ibind d τ) (naturalAt m d σ τ)
      (impAt (ibind m σ) (ibind d τ)
        (boundIndices r d t ρ σ τ env boundRoom) child)
  | ex t p ih =>
    intro m d ρ σ τ env room
    have boundRoom : ValueIndices.freshTop (d+2) t < r :=
      Nat.lt_of_le_of_lt (Nat.le_max_left _ _) room
    have childRoom : matrixTop (d+1) p < r :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) room
    have bound : d+2 < r :=
      Nat.lt_of_le_of_lt (ValueIndices.start_le (d+2) t) boundRoom
    have inputs := nextEnvironment r d ρ σ τ (by omega) env
    have child := ih (d+1) (B.ArithGraph.extend ρ) (ibind m σ) (ibind d τ)
      inputs childRoom
    apply negAt σ τ
    apply allAt σ τ
    exact impAt (ibind m σ) (ibind d τ) (naturalAt m d σ τ)
      (negAt (ibind m σ) (ibind d τ)
        (andAt (ibind m σ) (ibind d τ)
          (boundIndices r d t ρ σ τ env boundRoom) child))

theorem matrixIndices {n m : Nat} (r d : Nat) (p : BForm n)
    (ρ : Fin n → Fin m) (σ τ : Nat → Nat)
    (env : ∀ i, σ (ρ i).val = τ (ValueIndices.nameAt r d i.val))
    (room : matrixTop d p < r) :
    idx σ (fromB (B.ArithGraph.formula p.toForm ρ).body) =
      idx τ (rawMatrix r d p) :=
  allMatrices r p d ρ σ τ env room

private theorem leading {n m : Nat} (d : Nat) (p : Laver.Arith.Form (n+1))
    (q : Formula) (ρ : Fin n → Fin m) (σ τ : Nat → Nat)
    (child : idx (ibind m σ)
      (fromB (B.ArithGraph.formula p (B.ArithGraph.extend ρ)).body) =
        idx (ibind d τ) q) :
    idx σ (fromB (B.ArithGraph.formula (Laver.Arith.Form.ex p) ρ).body) =
      idx τ (neg (all d (imp (Environment.natural d) (neg q)))) := by
  apply negAt σ τ
  apply allAt σ τ
  exact impAt (ibind m σ) (ibind d τ) (naturalAt m d σ τ)
    (negAt (ibind m σ) (ibind d τ) child)

theorem twoLeadingIndices (r : Nat) (p : BForm 3)
    (roomPrefix : 2 < r) (roomMatrix : matrixTop 2 p < r) :
    idx (B.Fm.setAt id 0 r)
      (fromB (B.ArithGraph.formula
        (Laver.Arith.Form.ex (Laver.Arith.Form.ex p.toForm)) id).body) =
      idx id (rawBlocks r 0 2 p) := by
  let σ₀ : Nat → Nat := B.Fm.setAt id 0 r
  let σ₁ := ibind 1 σ₀
  let τ₁ := ibind 0 id
  let σ₂ := ibind 2 σ₁
  let τ₂ := ibind 1 τ₁
  let ρ₀ : Fin 1 → Fin 1 := id
  let ρ₁ : Fin 2 → Fin 2 := B.ArithGraph.extend ρ₀
  let ρ₂ : Fin 3 → Fin 3 := B.ArithGraph.extend ρ₁
  have env₀ : ∀ i, σ₀ (ρ₀ i).val = id (ValueIndices.nameAt r 0 i.val) := by
    intro i
    have zero : i.val = 0 := by have bound := i.isLt; omega
    simp [σ₀,ρ₀,zero,B.Fm.setAt,ValueIndices.nameAt]
  have env₁ : ∀ i, σ₁ (ρ₁ i).val = τ₁ (ValueIndices.nameAt r 1 i.val) :=
    nextEnvironment r 0 ρ₀ σ₀ id (by omega) env₀
  have env₂ : ∀ i, σ₂ (ρ₂ i).val = τ₂ (ValueIndices.nameAt r 2 i.val) :=
    nextEnvironment r 1 ρ₁ σ₁ τ₁ (by omega) env₁
  have core := matrixIndices r 2 p ρ₂ σ₂ τ₂ env₂ roomMatrix
  exact leading 0 (Laver.Arith.Form.ex p.toForm) (rawBlocks r 1 1 p) ρ₀ σ₀ id
    (leading 1 p.toForm (rawMatrix r 2 p) ρ₁ σ₁ τ₁ core)

private theorem fixedRoom : matrixTop 2 Laver.Arith.matrix < parameter := by
  decide +kernel

theorem fixed :
    idx (B.Fm.setAt id 0 parameter) (fromB B.sigmaHat.body) =
      idx id (rawBody parameter) :=
  twoLeadingIndices parameter Laver.Arith.matrix (by decide) fixedRoom

end IndexComparison

private theorem fixedIndices :
    indices id shifted = indices id (rawBody Shared.parameter) := by
  calc
    indices id shifted =
        LTF.B.FromTape.Body.Witness.Index.indices id shifted :=
      SchemeBody.Index.commonIndices id shifted
    _ = LTF.B.FromTape.Body.Witness.Index.indices
        (B.Fm.setAt id 0 parameter) (fromB B.sigmaHat.body) :=
      LTF.B.FromTape.Body.Witness.Index.subCAIndices B.sigmaHat.body 0 parameter id
    _ = LTF.B.FromTape.Body.Witness.Index.indices id (rawBody parameter) :=
      IndexComparison.fixed
    _ = indices id (rawBody parameter) :=
      (SchemeBody.Index.commonIndices id (rawBody parameter)).symm


def normalized : Convert (rawBody Shared.parameter) (sourceBody Shared.parameter) :=
  convertBlocks Shared.parameter 0 2 Laver.Arith.matrix fixedReady

def forward : Arrow shifted (sourceBody Shared.parameter) :=
  SchemeBody.follow (SchemeBody.Index.sound fixedIndices) normalized.toTarget

def backward : Arrow (sourceBody Shared.parameter) shifted :=
  SchemeBody.follow normalized.toSource (SchemeBody.Index.sound fixedIndices.symm)

#print axioms convertMatrix
#print axioms convertBlocks
#print axioms forward
#print axioms backward
#print axioms boundReadyOfRoom
end LTF.EXPORT.Shared.Origin
