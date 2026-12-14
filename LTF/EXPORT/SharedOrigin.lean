import LTF.EXPORT.SharedFormulaSyntax
import LTF.EXPORT.SharedAtoms
import LTF.EXPORT.SchemeBodyAlpha
import LTF.EXPORT.SharedFixedSyntax
import LTF.EXPORT.TranslationFixedNames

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

private theorem sourceBound003 : boundReady parameter 4 t026 = true := by
  decide +kernel

private theorem sourceReady003 : ready parameter 4 p003 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound003,sourceReady002⟩

private theorem sourceBound004 : boundReady parameter 3 t017 = true := by
  decide +kernel

private theorem sourceReady004 : ready parameter 3 p004 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound004,sourceReady003⟩

private theorem sourceReady005 : ready parameter 3 p005 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady001,sourceReady004⟩

private theorem sourceReady006 : ready parameter 3 p006 = true :=
  sourceReady005

private theorem sourceReady007 : ready parameter 3 p007 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady000,sourceReady006⟩

private theorem sourceBound008 : boundReady parameter 2 t005 = true := by
  decide +kernel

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

private theorem sourceBound013 : boundReady parameter 6 t062 = true := by
  decide +kernel

private theorem sourceReady013 : ready parameter 6 p013 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound013,sourceReady012⟩

private theorem sourceBound014 : boundReady parameter 5 t052 = true := by
  decide +kernel

private theorem sourceReady014 : ready parameter 5 p014 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound014,sourceReady013⟩

private theorem sourceReady015 : ready parameter 5 p015 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady011,sourceReady014⟩

private theorem sourceBound016 : boundReady parameter 4 t020 = true := by
  decide +kernel

private theorem sourceReady016 : ready parameter 4 p016 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound016,sourceReady015⟩

private theorem sourceBound017 : boundReady parameter 3 t010 = true := by
  decide +kernel

private theorem sourceReady017 : ready parameter 3 p017 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound017,sourceReady016⟩

private theorem sourceBound018 : boundReady parameter 2 t004 = true := by
  decide +kernel

private theorem sourceReady018 : ready parameter 2 p018 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound018,sourceReady017⟩

private theorem sourceReady019 : ready parameter 3 p019 = true :=
  rfl

private theorem sourceReady020 : ready parameter 3 p020 = true :=
  rfl

private theorem sourceReady021 : ready parameter 5 p021 = true :=
  rfl

private theorem sourceBound022 : boundReady parameter 4 t087 = true := by
  decide +kernel

private theorem sourceReady022 : ready parameter 4 p022 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound022,sourceReady021⟩

private theorem sourceBound023 : boundReady parameter 3 t017 = true := by
  decide +kernel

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

private theorem sourceBound028 : boundReady parameter 4 t087 = true := by
  decide +kernel

private theorem sourceReady028 : ready parameter 4 p028 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound028,sourceReady027⟩

private theorem sourceBound029 : boundReady parameter 3 t017 = true := by
  decide +kernel

private theorem sourceReady029 : ready parameter 3 p029 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound029,sourceReady028⟩

private theorem sourceReady030 : ready parameter 3 p030 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady001,sourceReady029⟩

private theorem sourceReady031 : ready parameter 3 p031 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady026,sourceReady030⟩

private theorem sourceReady032 : ready parameter 3 p032 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady025,sourceReady031⟩

private theorem sourceBound033 : boundReady parameter 2 t004 = true := by
  decide +kernel

private theorem sourceReady033 : ready parameter 2 p033 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound033,sourceReady032⟩

private theorem sourceReady034 : ready parameter 9 p034 = true :=
  rfl

private theorem sourceReady035 : ready parameter 11 p035 = true :=
  rfl

private theorem sourceBound036 : boundReady parameter 10 t122 = true := by
  decide +kernel

private theorem sourceReady036 : ready parameter 10 p036 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound036,sourceReady035⟩

private theorem sourceBound037 : boundReady parameter 9 t112 = true := by
  decide +kernel

private theorem sourceReady037 : ready parameter 9 p037 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound037,sourceReady036⟩

private theorem sourceReady038 : ready parameter 9 p038 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady034,sourceReady037⟩

private theorem sourceReady039 : ready parameter 9 p039 = true :=
  rfl

private theorem sourceReady040 : ready parameter 11 p040 = true :=
  rfl

private theorem sourceBound041 : boundReady parameter 10 t147 = true := by
  decide +kernel

private theorem sourceReady041 : ready parameter 10 p041 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound041,sourceReady040⟩

private theorem sourceBound042 : boundReady parameter 9 t112 = true := by
  decide +kernel

private theorem sourceReady042 : ready parameter 9 p042 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound042,sourceReady041⟩

private theorem sourceReady043 : ready parameter 9 p043 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady039,sourceReady042⟩

private theorem sourceReady044 : ready parameter 9 p044 = true :=
  rfl

private theorem sourceReady045 : ready parameter 11 p045 = true :=
  rfl

private theorem sourceBound046 : boundReady parameter 10 t159 = true := by
  decide +kernel

private theorem sourceReady046 : ready parameter 10 p046 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound046,sourceReady045⟩

private theorem sourceBound047 : boundReady parameter 9 t112 = true := by
  decide +kernel

private theorem sourceReady047 : ready parameter 9 p047 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound047,sourceReady046⟩

private theorem sourceReady048 : ready parameter 9 p048 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady044,sourceReady047⟩

private theorem sourceReady049 : ready parameter 9 p049 = true :=
  rfl

private theorem sourceReady050 : ready parameter 11 p050 = true :=
  rfl

private theorem sourceBound051 : boundReady parameter 10 t170 = true := by
  decide +kernel

private theorem sourceReady051 : ready parameter 10 p051 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound051,sourceReady050⟩

private theorem sourceBound052 : boundReady parameter 9 t112 = true := by
  decide +kernel

private theorem sourceReady052 : ready parameter 9 p052 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound052,sourceReady051⟩

private theorem sourceReady053 : ready parameter 9 p053 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceReady049,sourceReady052⟩

private theorem sourceReady054 : ready parameter 11 p054 = true :=
  rfl

private theorem sourceBound055 : boundReady parameter 10 t184 = true := by
  decide +kernel

private theorem sourceReady055 : ready parameter 10 p055 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound055,sourceReady054⟩

private theorem sourceBound056 : boundReady parameter 9 t112 = true := by
  decide +kernel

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

private theorem sourceBound062 : boundReady parameter 8 t192 = true := by
  decide +kernel

private theorem sourceReady062 : ready parameter 8 p062 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound062,sourceReady061⟩

private theorem sourceBound063 : boundReady parameter 7 t067 = true := by
  decide +kernel

private theorem sourceReady063 : ready parameter 7 p063 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound063,sourceReady062⟩

private theorem sourceBound064 : boundReady parameter 6 t055 = true := by
  decide +kernel

private theorem sourceReady064 : ready parameter 6 p064 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound064,sourceReady063⟩

private theorem sourceBound065 : boundReady parameter 5 t031 = true := by
  decide +kernel

private theorem sourceReady065 : ready parameter 5 p065 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound065,sourceReady064⟩

private theorem sourceBound066 : boundReady parameter 4 t020 = true := by
  decide +kernel

private theorem sourceReady066 : ready parameter 4 p066 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound066,sourceReady065⟩

private theorem sourceBound067 : boundReady parameter 3 t010 = true := by
  decide +kernel

private theorem sourceReady067 : ready parameter 3 p067 = true :=
  Bool.and_eq_true_iff.mpr ⟨sourceBound067,sourceReady066⟩

private theorem sourceBound068 : boundReady parameter 2 t004 = true := by
  decide +kernel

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

/- Each finite index comparison below is cut into small subformulas.
The reconstruction lemma only uses Formula constructors and equality.
It is independent of either arithmetic semantics or a proof checker. -/
private def cutFirst : Formula → Formula
  | .neg p | .all _ p => p
  | .imp p _ => p
  | _ => eq 0 0

private def cutSecond : Formula → Formula
  | .imp _ q => q
  | _ => eq 0 0

private def cutDrop : Nat → Formula → Formula
  | 0,p => p
  | k+1,p => cutDrop k (cutFirst p)

private def cutSpine : List Bool → Formula → Formula
  | [],p => p
  | false::s,p => neg (cutSpine s p)
  | true::s,p => all 0 (cutSpine s p)

private def cutLeft (s : List Bool) (p : Formula × Formula) : Formula × Formula :=
  (cutFirst (cutDrop s.length p.1),cutFirst (cutDrop s.length p.2))

private def cutRight (s : List Bool) (p : Formula × Formula) : Formula × Formula :=
  (cutSecond (cutDrop s.length p.1),cutSecond (cutDrop s.length p.2))

private abbrev cutSame (p : Formula × Formula) : Prop := p.1 = p.2

private theorem cutBinary {a b c d : Formula} (h : a = b) (k : c = d) :
    imp a c = imp b d := by
  cases h
  cases k
  rfl

private theorem cutJoin (s : List Bool) (p : Formula × Formula)
    (hp : p.1 = cutSpine s (imp (cutLeft s p).1 (cutRight s p).1))
    (hq : p.2 = cutSpine s (imp (cutLeft s p).2 (cutRight s p).2))
    (left : cutSame (cutLeft s p)) (right : cutSame (cutRight s p)) :
    cutSame p :=
  hp.trans ((congrArg (cutSpine s) (cutBinary left right)).trans hq.symm)

/- The replacement of slot zero is literal: FixedNames.literalShift
already proves capture avoidance for the original sigma body. Keeping
that replacement outside the cuts avoids recomputing a fresh-name bound
for the whole matrix at every leaf. -/
private def index0000 : Formula × Formula :=
  (indices id (fromB (B.sigmaHat.body.sub 0 parameter)),
    indices id (rawBody parameter))

private def index0001 : Formula × Formula := cutLeft [false,true] index0000

private def index0002 : Formula × Formula := cutRight [false,true] index0000

private theorem indexEq0001 : cutSame index0001 := by
  decide +kernel

private def index0003 : Formula × Formula := cutLeft [false,false,true] index0002

private def index0004 : Formula × Formula := cutRight [false,false,true] index0002

private theorem indexEq0003 : cutSame index0003 := by
  decide +kernel

private def index0005 : Formula × Formula := cutLeft [false,false] index0004

private def index0006 : Formula × Formula := cutRight [false,false] index0004

private theorem indexEq0005 : cutSame index0005 := by
  decide +kernel

private def index0007 : Formula × Formula := cutLeft [false,false] index0006

private def index0008 : Formula × Formula := cutRight [false,false] index0006

private def index0009 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0007

private def index0010 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0007

private theorem indexEq0009 : cutSame index0009 := by
  decide +kernel

private def index0011 : Formula × Formula := cutLeft [false,false] index0010

private def index0012 : Formula × Formula := cutRight [false,false] index0010

private def index0013 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0011

private def index0014 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0011

private def index0015 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0013

private def index0016 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0013

private def index0017 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0015

private def index0018 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0015

private theorem indexEq0017 : cutSame index0017 := by
  decide +kernel

private def index0019 : Formula × Formula := cutLeft [false,false] index0018

private def index0020 : Formula × Formula := cutRight [false,false] index0018

private theorem indexEq0019 : cutSame index0019 := by
  decide +kernel

private def index0021 : Formula × Formula := cutLeft [false,false] index0020

private def index0022 : Formula × Formula := cutRight [false,false] index0020

private theorem indexEq0021 : cutSame index0021 := by
  decide +kernel

private def index0023 : Formula × Formula := cutLeft [false,false] index0022

private def index0024 : Formula × Formula := cutRight [false,false] index0022

private theorem indexEq0023 : cutSame index0023 := by
  decide +kernel

private def index0025 : Formula × Formula := cutLeft [false,false,true,false,false] index0024

private def index0026 : Formula × Formula := cutRight [false,false,true,false,false] index0024

private theorem indexEq0025 : cutSame index0025 := by
  decide +kernel

private def index0027 : Formula × Formula := cutLeft [false,false] index0026

private def index0028 : Formula × Formula := cutRight [false,false] index0026

private theorem indexEq0027 : cutSame index0027 := by
  decide +kernel

private def index0029 : Formula × Formula := cutLeft [false,false] index0028

private def index0030 : Formula × Formula := cutRight [false,false] index0028

private theorem indexEq0029 : cutSame index0029 := by
  decide +kernel

private def index0031 : Formula × Formula := cutLeft [false,false] index0030

private def index0032 : Formula × Formula := cutRight [false,false] index0030

private def index0033 : Formula × Formula := cutLeft [true] index0031

private def index0034 : Formula × Formula := cutRight [true] index0031

private theorem indexEq0033 : cutSame index0033 := by
  decide +kernel

private def index0035 : Formula × Formula := cutLeft [true] index0034

private def index0036 : Formula × Formula := cutRight [true] index0034

private theorem indexEq0035 : cutSame index0035 := by
  decide +kernel

private def index0037 : Formula × Formula := cutLeft [true] index0036

private def index0038 : Formula × Formula := cutRight [true] index0036

private theorem indexEq0037 : cutSame index0037 := by
  decide +kernel

private def index0039 : Formula × Formula := cutLeft [true] index0038

private def index0040 : Formula × Formula := cutRight [true] index0038

private theorem indexEq0039 : cutSame index0039 := by
  decide +kernel

private def index0041 : Formula × Formula := cutLeft [false] index0040

private def index0042 : Formula × Formula := cutRight [false] index0040

private theorem indexEq0041 : cutSame index0041 := by
  decide +kernel

private def index0043 : Formula × Formula := cutLeft [false,false] index0042

private def index0044 : Formula × Formula := cutRight [false,false] index0042

private theorem indexEq0043 : cutSame index0043 := by
  decide +kernel

private def index0045 : Formula × Formula := cutLeft [false,false,true,false,false] index0044

private def index0046 : Formula × Formula := cutRight [false,false,true,false,false] index0044

private theorem indexEq0045 : cutSame index0045 := by
  decide +kernel

private def index0047 : Formula × Formula := cutLeft [false,false] index0046

private def index0048 : Formula × Formula := cutRight [false,false] index0046

private theorem indexEq0047 : cutSame index0047 := by
  decide +kernel

private def index0049 : Formula × Formula := cutLeft [false,false] index0048

private def index0050 : Formula × Formula := cutRight [false,false] index0048

private theorem indexEq0049 : cutSame index0049 := by
  decide +kernel

private def index0051 : Formula × Formula := cutLeft [false,false] index0050

private def index0052 : Formula × Formula := cutRight [false,false] index0050

private def index0053 : Formula × Formula := cutLeft [true] index0051

private def index0054 : Formula × Formula := cutRight [true] index0051

private theorem indexEq0053 : cutSame index0053 := by
  decide +kernel

private def index0055 : Formula × Formula := cutLeft [true] index0054

private def index0056 : Formula × Formula := cutRight [true] index0054

private theorem indexEq0055 : cutSame index0055 := by
  decide +kernel

private def index0057 : Formula × Formula := cutLeft [true] index0056

private def index0058 : Formula × Formula := cutRight [true] index0056

private theorem indexEq0057 : cutSame index0057 := by
  decide +kernel

private theorem indexEq0058 : cutSame index0058 := by
  decide +kernel

private theorem indexEq0056 : cutSame index0056 :=
  cutJoin [true] index0056 (by rfl) (by rfl) indexEq0057 indexEq0058

private theorem indexEq0054 : cutSame index0054 :=
  cutJoin [true] index0054 (by rfl) (by rfl) indexEq0055 indexEq0056

private theorem indexEq0051 : cutSame index0051 :=
  cutJoin [true] index0051 (by rfl) (by rfl) indexEq0053 indexEq0054

private theorem indexEq0052 : cutSame index0052 := by
  decide +kernel

private theorem indexEq0050 : cutSame index0050 :=
  cutJoin [false,false] index0050 (by rfl) (by rfl) indexEq0051 indexEq0052

private theorem indexEq0048 : cutSame index0048 :=
  cutJoin [false,false] index0048 (by rfl) (by rfl) indexEq0049 indexEq0050

private theorem indexEq0046 : cutSame index0046 :=
  cutJoin [false,false] index0046 (by rfl) (by rfl) indexEq0047 indexEq0048

private theorem indexEq0044 : cutSame index0044 :=
  cutJoin [false,false,true,false,false] index0044 (by rfl) (by rfl) indexEq0045 indexEq0046

private theorem indexEq0042 : cutSame index0042 :=
  cutJoin [false,false] index0042 (by rfl) (by rfl) indexEq0043 indexEq0044

private theorem indexEq0040 : cutSame index0040 :=
  cutJoin [false] index0040 (by rfl) (by rfl) indexEq0041 indexEq0042

private theorem indexEq0038 : cutSame index0038 :=
  cutJoin [true] index0038 (by rfl) (by rfl) indexEq0039 indexEq0040

private theorem indexEq0036 : cutSame index0036 :=
  cutJoin [true] index0036 (by rfl) (by rfl) indexEq0037 indexEq0038

private theorem indexEq0034 : cutSame index0034 :=
  cutJoin [true] index0034 (by rfl) (by rfl) indexEq0035 indexEq0036

private theorem indexEq0031 : cutSame index0031 :=
  cutJoin [true] index0031 (by rfl) (by rfl) indexEq0033 indexEq0034

private theorem indexEq0032 : cutSame index0032 := by
  decide +kernel

private theorem indexEq0030 : cutSame index0030 :=
  cutJoin [false,false] index0030 (by rfl) (by rfl) indexEq0031 indexEq0032

private theorem indexEq0028 : cutSame index0028 :=
  cutJoin [false,false] index0028 (by rfl) (by rfl) indexEq0029 indexEq0030

private theorem indexEq0026 : cutSame index0026 :=
  cutJoin [false,false] index0026 (by rfl) (by rfl) indexEq0027 indexEq0028

private theorem indexEq0024 : cutSame index0024 :=
  cutJoin [false,false,true,false,false] index0024 (by rfl) (by rfl) indexEq0025 indexEq0026

private theorem indexEq0022 : cutSame index0022 :=
  cutJoin [false,false] index0022 (by rfl) (by rfl) indexEq0023 indexEq0024

private theorem indexEq0020 : cutSame index0020 :=
  cutJoin [false,false] index0020 (by rfl) (by rfl) indexEq0021 indexEq0022

private theorem indexEq0018 : cutSame index0018 :=
  cutJoin [false,false] index0018 (by rfl) (by rfl) indexEq0019 indexEq0020

private theorem indexEq0015 : cutSame index0015 :=
  cutJoin [false,true,false,false,true,false,false] index0015 (by rfl) (by rfl) indexEq0017 indexEq0018

private theorem indexEq0016 : cutSame index0016 := by
  decide +kernel

private theorem indexEq0013 : cutSame index0013 :=
  cutJoin [false,true,false,false,true,false,false] index0013 (by rfl) (by rfl) indexEq0015 indexEq0016

private def index0059 : Formula × Formula := cutLeft [false,false] index0014

private def index0060 : Formula × Formula := cutRight [false,false] index0014

private def index0061 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0059

private def index0062 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0059

private def index0063 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0061

private def index0064 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0061

private theorem indexEq0063 : cutSame index0063 := by
  decide +kernel

private def index0065 : Formula × Formula := cutLeft [false,false] index0064

private def index0066 : Formula × Formula := cutRight [false,false] index0064

private theorem indexEq0065 : cutSame index0065 := by
  decide +kernel

private def index0067 : Formula × Formula := cutLeft [false,false] index0066

private def index0068 : Formula × Formula := cutRight [false,false] index0066

private theorem indexEq0067 : cutSame index0067 := by
  decide +kernel

private def index0069 : Formula × Formula := cutLeft [false,false] index0068

private def index0070 : Formula × Formula := cutRight [false,false] index0068

private theorem indexEq0069 : cutSame index0069 := by
  decide +kernel

private def index0071 : Formula × Formula := cutLeft [false,false,true,false,false] index0070

private def index0072 : Formula × Formula := cutRight [false,false,true,false,false] index0070

private theorem indexEq0071 : cutSame index0071 := by
  decide +kernel

private def index0073 : Formula × Formula := cutLeft [false,false] index0072

private def index0074 : Formula × Formula := cutRight [false,false] index0072

private theorem indexEq0073 : cutSame index0073 := by
  decide +kernel

private def index0075 : Formula × Formula := cutLeft [false,false] index0074

private def index0076 : Formula × Formula := cutRight [false,false] index0074

private theorem indexEq0075 : cutSame index0075 := by
  decide +kernel

private def index0077 : Formula × Formula := cutLeft [false,false] index0076

private def index0078 : Formula × Formula := cutRight [false,false] index0076

private def index0079 : Formula × Formula := cutLeft [true] index0077

private def index0080 : Formula × Formula := cutRight [true] index0077

private theorem indexEq0079 : cutSame index0079 := by
  decide +kernel

private def index0081 : Formula × Formula := cutLeft [true] index0080

private def index0082 : Formula × Formula := cutRight [true] index0080

private theorem indexEq0081 : cutSame index0081 := by
  decide +kernel

private def index0083 : Formula × Formula := cutLeft [true] index0082

private def index0084 : Formula × Formula := cutRight [true] index0082

private theorem indexEq0083 : cutSame index0083 := by
  decide +kernel

private def index0085 : Formula × Formula := cutLeft [true] index0084

private def index0086 : Formula × Formula := cutRight [true] index0084

private theorem indexEq0085 : cutSame index0085 := by
  decide +kernel

private def index0087 : Formula × Formula := cutLeft [false] index0086

private def index0088 : Formula × Formula := cutRight [false] index0086

private theorem indexEq0087 : cutSame index0087 := by
  decide +kernel

private def index0089 : Formula × Formula := cutLeft [false,false] index0088

private def index0090 : Formula × Formula := cutRight [false,false] index0088

private theorem indexEq0089 : cutSame index0089 := by
  decide +kernel

private def index0091 : Formula × Formula := cutLeft [false,false,true,false,false] index0090

private def index0092 : Formula × Formula := cutRight [false,false,true,false,false] index0090

private theorem indexEq0091 : cutSame index0091 := by
  decide +kernel

private def index0093 : Formula × Formula := cutLeft [false,false] index0092

private def index0094 : Formula × Formula := cutRight [false,false] index0092

private theorem indexEq0093 : cutSame index0093 := by
  decide +kernel

private def index0095 : Formula × Formula := cutLeft [false,false] index0094

private def index0096 : Formula × Formula := cutRight [false,false] index0094

private theorem indexEq0095 : cutSame index0095 := by
  decide +kernel

private def index0097 : Formula × Formula := cutLeft [false,false] index0096

private def index0098 : Formula × Formula := cutRight [false,false] index0096

private def index0099 : Formula × Formula := cutLeft [true] index0097

private def index0100 : Formula × Formula := cutRight [true] index0097

private theorem indexEq0099 : cutSame index0099 := by
  decide +kernel

private def index0101 : Formula × Formula := cutLeft [true] index0100

private def index0102 : Formula × Formula := cutRight [true] index0100

private theorem indexEq0101 : cutSame index0101 := by
  decide +kernel

private def index0103 : Formula × Formula := cutLeft [true] index0102

private def index0104 : Formula × Formula := cutRight [true] index0102

private theorem indexEq0103 : cutSame index0103 := by
  decide +kernel

private theorem indexEq0104 : cutSame index0104 := by
  decide +kernel

private theorem indexEq0102 : cutSame index0102 :=
  cutJoin [true] index0102 (by rfl) (by rfl) indexEq0103 indexEq0104

private theorem indexEq0100 : cutSame index0100 :=
  cutJoin [true] index0100 (by rfl) (by rfl) indexEq0101 indexEq0102

private theorem indexEq0097 : cutSame index0097 :=
  cutJoin [true] index0097 (by rfl) (by rfl) indexEq0099 indexEq0100

private theorem indexEq0098 : cutSame index0098 := by
  decide +kernel

private theorem indexEq0096 : cutSame index0096 :=
  cutJoin [false,false] index0096 (by rfl) (by rfl) indexEq0097 indexEq0098

private theorem indexEq0094 : cutSame index0094 :=
  cutJoin [false,false] index0094 (by rfl) (by rfl) indexEq0095 indexEq0096

private theorem indexEq0092 : cutSame index0092 :=
  cutJoin [false,false] index0092 (by rfl) (by rfl) indexEq0093 indexEq0094

private theorem indexEq0090 : cutSame index0090 :=
  cutJoin [false,false,true,false,false] index0090 (by rfl) (by rfl) indexEq0091 indexEq0092

private theorem indexEq0088 : cutSame index0088 :=
  cutJoin [false,false] index0088 (by rfl) (by rfl) indexEq0089 indexEq0090

private theorem indexEq0086 : cutSame index0086 :=
  cutJoin [false] index0086 (by rfl) (by rfl) indexEq0087 indexEq0088

private theorem indexEq0084 : cutSame index0084 :=
  cutJoin [true] index0084 (by rfl) (by rfl) indexEq0085 indexEq0086

private theorem indexEq0082 : cutSame index0082 :=
  cutJoin [true] index0082 (by rfl) (by rfl) indexEq0083 indexEq0084

private theorem indexEq0080 : cutSame index0080 :=
  cutJoin [true] index0080 (by rfl) (by rfl) indexEq0081 indexEq0082

private theorem indexEq0077 : cutSame index0077 :=
  cutJoin [true] index0077 (by rfl) (by rfl) indexEq0079 indexEq0080

private theorem indexEq0078 : cutSame index0078 := by
  decide +kernel

private theorem indexEq0076 : cutSame index0076 :=
  cutJoin [false,false] index0076 (by rfl) (by rfl) indexEq0077 indexEq0078

private theorem indexEq0074 : cutSame index0074 :=
  cutJoin [false,false] index0074 (by rfl) (by rfl) indexEq0075 indexEq0076

private theorem indexEq0072 : cutSame index0072 :=
  cutJoin [false,false] index0072 (by rfl) (by rfl) indexEq0073 indexEq0074

private theorem indexEq0070 : cutSame index0070 :=
  cutJoin [false,false,true,false,false] index0070 (by rfl) (by rfl) indexEq0071 indexEq0072

private theorem indexEq0068 : cutSame index0068 :=
  cutJoin [false,false] index0068 (by rfl) (by rfl) indexEq0069 indexEq0070

private theorem indexEq0066 : cutSame index0066 :=
  cutJoin [false,false] index0066 (by rfl) (by rfl) indexEq0067 indexEq0068

private theorem indexEq0064 : cutSame index0064 :=
  cutJoin [false,false] index0064 (by rfl) (by rfl) indexEq0065 indexEq0066

private theorem indexEq0061 : cutSame index0061 :=
  cutJoin [false,true,false,false,true,false,false] index0061 (by rfl) (by rfl) indexEq0063 indexEq0064

private def index0105 : Formula × Formula := cutLeft [false,false] index0062

private def index0106 : Formula × Formula := cutRight [false,false] index0062

private def index0107 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0105

private def index0108 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0105

private theorem indexEq0107 : cutSame index0107 := by
  decide +kernel

private def index0109 : Formula × Formula := cutLeft [false,false] index0108

private def index0110 : Formula × Formula := cutRight [false,false] index0108

private theorem indexEq0109 : cutSame index0109 := by
  decide +kernel

private def index0111 : Formula × Formula := cutLeft [false,false] index0110

private def index0112 : Formula × Formula := cutRight [false,false] index0110

private theorem indexEq0111 : cutSame index0111 := by
  decide +kernel

private def index0113 : Formula × Formula := cutLeft [false,false] index0112

private def index0114 : Formula × Formula := cutRight [false,false] index0112

private theorem indexEq0113 : cutSame index0113 := by
  decide +kernel

private def index0115 : Formula × Formula := cutLeft [false,false,true,false,false] index0114

private def index0116 : Formula × Formula := cutRight [false,false,true,false,false] index0114

private theorem indexEq0115 : cutSame index0115 := by
  decide +kernel

private def index0117 : Formula × Formula := cutLeft [false,false] index0116

private def index0118 : Formula × Formula := cutRight [false,false] index0116

private theorem indexEq0117 : cutSame index0117 := by
  decide +kernel

private def index0119 : Formula × Formula := cutLeft [false,false] index0118

private def index0120 : Formula × Formula := cutRight [false,false] index0118

private theorem indexEq0119 : cutSame index0119 := by
  decide +kernel

private def index0121 : Formula × Formula := cutLeft [false,false] index0120

private def index0122 : Formula × Formula := cutRight [false,false] index0120

private def index0123 : Formula × Formula := cutLeft [true] index0121

private def index0124 : Formula × Formula := cutRight [true] index0121

private theorem indexEq0123 : cutSame index0123 := by
  decide +kernel

private def index0125 : Formula × Formula := cutLeft [true] index0124

private def index0126 : Formula × Formula := cutRight [true] index0124

private theorem indexEq0125 : cutSame index0125 := by
  decide +kernel

private def index0127 : Formula × Formula := cutLeft [true] index0126

private def index0128 : Formula × Formula := cutRight [true] index0126

private theorem indexEq0127 : cutSame index0127 := by
  decide +kernel

private def index0129 : Formula × Formula := cutLeft [true] index0128

private def index0130 : Formula × Formula := cutRight [true] index0128

private theorem indexEq0129 : cutSame index0129 := by
  decide +kernel

private def index0131 : Formula × Formula := cutLeft [false] index0130

private def index0132 : Formula × Formula := cutRight [false] index0130

private theorem indexEq0131 : cutSame index0131 := by
  decide +kernel

private def index0133 : Formula × Formula := cutLeft [false,false] index0132

private def index0134 : Formula × Formula := cutRight [false,false] index0132

private theorem indexEq0133 : cutSame index0133 := by
  decide +kernel

private def index0135 : Formula × Formula := cutLeft [false,false,true,false,false] index0134

private def index0136 : Formula × Formula := cutRight [false,false,true,false,false] index0134

private theorem indexEq0135 : cutSame index0135 := by
  decide +kernel

private def index0137 : Formula × Formula := cutLeft [false,false] index0136

private def index0138 : Formula × Formula := cutRight [false,false] index0136

private theorem indexEq0137 : cutSame index0137 := by
  decide +kernel

private def index0139 : Formula × Formula := cutLeft [false,false] index0138

private def index0140 : Formula × Formula := cutRight [false,false] index0138

private theorem indexEq0139 : cutSame index0139 := by
  decide +kernel

private def index0141 : Formula × Formula := cutLeft [false,false] index0140

private def index0142 : Formula × Formula := cutRight [false,false] index0140

private def index0143 : Formula × Formula := cutLeft [true] index0141

private def index0144 : Formula × Formula := cutRight [true] index0141

private theorem indexEq0143 : cutSame index0143 := by
  decide +kernel

private def index0145 : Formula × Formula := cutLeft [true] index0144

private def index0146 : Formula × Formula := cutRight [true] index0144

private theorem indexEq0145 : cutSame index0145 := by
  decide +kernel

private def index0147 : Formula × Formula := cutLeft [true] index0146

private def index0148 : Formula × Formula := cutRight [true] index0146

private theorem indexEq0147 : cutSame index0147 := by
  decide +kernel

private theorem indexEq0148 : cutSame index0148 := by
  decide +kernel

private theorem indexEq0146 : cutSame index0146 :=
  cutJoin [true] index0146 (by rfl) (by rfl) indexEq0147 indexEq0148

private theorem indexEq0144 : cutSame index0144 :=
  cutJoin [true] index0144 (by rfl) (by rfl) indexEq0145 indexEq0146

private theorem indexEq0141 : cutSame index0141 :=
  cutJoin [true] index0141 (by rfl) (by rfl) indexEq0143 indexEq0144

private theorem indexEq0142 : cutSame index0142 := by
  decide +kernel

private theorem indexEq0140 : cutSame index0140 :=
  cutJoin [false,false] index0140 (by rfl) (by rfl) indexEq0141 indexEq0142

private theorem indexEq0138 : cutSame index0138 :=
  cutJoin [false,false] index0138 (by rfl) (by rfl) indexEq0139 indexEq0140

private theorem indexEq0136 : cutSame index0136 :=
  cutJoin [false,false] index0136 (by rfl) (by rfl) indexEq0137 indexEq0138

private theorem indexEq0134 : cutSame index0134 :=
  cutJoin [false,false,true,false,false] index0134 (by rfl) (by rfl) indexEq0135 indexEq0136

private theorem indexEq0132 : cutSame index0132 :=
  cutJoin [false,false] index0132 (by rfl) (by rfl) indexEq0133 indexEq0134

private theorem indexEq0130 : cutSame index0130 :=
  cutJoin [false] index0130 (by rfl) (by rfl) indexEq0131 indexEq0132

private theorem indexEq0128 : cutSame index0128 :=
  cutJoin [true] index0128 (by rfl) (by rfl) indexEq0129 indexEq0130

private theorem indexEq0126 : cutSame index0126 :=
  cutJoin [true] index0126 (by rfl) (by rfl) indexEq0127 indexEq0128

private theorem indexEq0124 : cutSame index0124 :=
  cutJoin [true] index0124 (by rfl) (by rfl) indexEq0125 indexEq0126

private theorem indexEq0121 : cutSame index0121 :=
  cutJoin [true] index0121 (by rfl) (by rfl) indexEq0123 indexEq0124

private theorem indexEq0122 : cutSame index0122 := by
  decide +kernel

private theorem indexEq0120 : cutSame index0120 :=
  cutJoin [false,false] index0120 (by rfl) (by rfl) indexEq0121 indexEq0122

private theorem indexEq0118 : cutSame index0118 :=
  cutJoin [false,false] index0118 (by rfl) (by rfl) indexEq0119 indexEq0120

private theorem indexEq0116 : cutSame index0116 :=
  cutJoin [false,false] index0116 (by rfl) (by rfl) indexEq0117 indexEq0118

private theorem indexEq0114 : cutSame index0114 :=
  cutJoin [false,false,true,false,false] index0114 (by rfl) (by rfl) indexEq0115 indexEq0116

private theorem indexEq0112 : cutSame index0112 :=
  cutJoin [false,false] index0112 (by rfl) (by rfl) indexEq0113 indexEq0114

private theorem indexEq0110 : cutSame index0110 :=
  cutJoin [false,false] index0110 (by rfl) (by rfl) indexEq0111 indexEq0112

private theorem indexEq0108 : cutSame index0108 :=
  cutJoin [false,false] index0108 (by rfl) (by rfl) indexEq0109 indexEq0110

private theorem indexEq0105 : cutSame index0105 :=
  cutJoin [false,true,false,false,true,false,false] index0105 (by rfl) (by rfl) indexEq0107 indexEq0108

private def index0149 : Formula × Formula := cutLeft [false,false] index0106

private def index0150 : Formula × Formula := cutRight [false,false] index0106

private theorem indexEq0149 : cutSame index0149 := by
  decide +kernel

private def index0151 : Formula × Formula := cutLeft [false,false] index0150

private def index0152 : Formula × Formula := cutRight [false,false] index0150

private theorem indexEq0151 : cutSame index0151 := by
  decide +kernel

private def index0153 : Formula × Formula := cutLeft [false,false,true,false,false] index0152

private def index0154 : Formula × Formula := cutRight [false,false,true,false,false] index0152

private theorem indexEq0153 : cutSame index0153 := by
  decide +kernel

private def index0155 : Formula × Formula := cutLeft [false,false] index0154

private def index0156 : Formula × Formula := cutRight [false,false] index0154

private theorem indexEq0155 : cutSame index0155 := by
  decide +kernel

private def index0157 : Formula × Formula := cutLeft [false,false] index0156

private def index0158 : Formula × Formula := cutRight [false,false] index0156

private theorem indexEq0157 : cutSame index0157 := by
  decide +kernel

private def index0159 : Formula × Formula := cutLeft [false,false] index0158

private def index0160 : Formula × Formula := cutRight [false,false] index0158

private def index0161 : Formula × Formula := cutLeft [true] index0159

private def index0162 : Formula × Formula := cutRight [true] index0159

private theorem indexEq0161 : cutSame index0161 := by
  decide +kernel

private def index0163 : Formula × Formula := cutLeft [true] index0162

private def index0164 : Formula × Formula := cutRight [true] index0162

private theorem indexEq0163 : cutSame index0163 := by
  decide +kernel

private def index0165 : Formula × Formula := cutLeft [true] index0164

private def index0166 : Formula × Formula := cutRight [true] index0164

private theorem indexEq0165 : cutSame index0165 := by
  decide +kernel

private theorem indexEq0166 : cutSame index0166 := by
  decide +kernel

private theorem indexEq0164 : cutSame index0164 :=
  cutJoin [true] index0164 (by rfl) (by rfl) indexEq0165 indexEq0166

private theorem indexEq0162 : cutSame index0162 :=
  cutJoin [true] index0162 (by rfl) (by rfl) indexEq0163 indexEq0164

private theorem indexEq0159 : cutSame index0159 :=
  cutJoin [true] index0159 (by rfl) (by rfl) indexEq0161 indexEq0162

private theorem indexEq0160 : cutSame index0160 := by
  decide +kernel

private theorem indexEq0158 : cutSame index0158 :=
  cutJoin [false,false] index0158 (by rfl) (by rfl) indexEq0159 indexEq0160

private theorem indexEq0156 : cutSame index0156 :=
  cutJoin [false,false] index0156 (by rfl) (by rfl) indexEq0157 indexEq0158

private theorem indexEq0154 : cutSame index0154 :=
  cutJoin [false,false] index0154 (by rfl) (by rfl) indexEq0155 indexEq0156

private theorem indexEq0152 : cutSame index0152 :=
  cutJoin [false,false,true,false,false] index0152 (by rfl) (by rfl) indexEq0153 indexEq0154

private theorem indexEq0150 : cutSame index0150 :=
  cutJoin [false,false] index0150 (by rfl) (by rfl) indexEq0151 indexEq0152

private theorem indexEq0106 : cutSame index0106 :=
  cutJoin [false,false] index0106 (by rfl) (by rfl) indexEq0149 indexEq0150

private theorem indexEq0062 : cutSame index0062 :=
  cutJoin [false,false] index0062 (by rfl) (by rfl) indexEq0105 indexEq0106

private theorem indexEq0059 : cutSame index0059 :=
  cutJoin [false,true,false,false,true,false,false] index0059 (by rfl) (by rfl) indexEq0061 indexEq0062

private def index0167 : Formula × Formula := cutLeft [false,false] index0060

private def index0168 : Formula × Formula := cutRight [false,false] index0060

private theorem indexEq0167 : cutSame index0167 := by
  decide +kernel

private def index0169 : Formula × Formula := cutLeft [false,false] index0168

private def index0170 : Formula × Formula := cutRight [false,false] index0168

private theorem indexEq0169 : cutSame index0169 := by
  decide +kernel

private def index0171 : Formula × Formula := cutLeft [false,false,true,false,false] index0170

private def index0172 : Formula × Formula := cutRight [false,false,true,false,false] index0170

private theorem indexEq0171 : cutSame index0171 := by
  decide +kernel

private def index0173 : Formula × Formula := cutLeft [false,false] index0172

private def index0174 : Formula × Formula := cutRight [false,false] index0172

private theorem indexEq0173 : cutSame index0173 := by
  decide +kernel

private def index0175 : Formula × Formula := cutLeft [false,false] index0174

private def index0176 : Formula × Formula := cutRight [false,false] index0174

private theorem indexEq0175 : cutSame index0175 := by
  decide +kernel

private def index0177 : Formula × Formula := cutLeft [false,false] index0176

private def index0178 : Formula × Formula := cutRight [false,false] index0176

private def index0179 : Formula × Formula := cutLeft [true] index0177

private def index0180 : Formula × Formula := cutRight [true] index0177

private theorem indexEq0179 : cutSame index0179 := by
  decide +kernel

private def index0181 : Formula × Formula := cutLeft [true] index0180

private def index0182 : Formula × Formula := cutRight [true] index0180

private theorem indexEq0181 : cutSame index0181 := by
  decide +kernel

private def index0183 : Formula × Formula := cutLeft [true] index0182

private def index0184 : Formula × Formula := cutRight [true] index0182

private theorem indexEq0183 : cutSame index0183 := by
  decide +kernel

private def index0185 : Formula × Formula := cutLeft [true] index0184

private def index0186 : Formula × Formula := cutRight [true] index0184

private theorem indexEq0185 : cutSame index0185 := by
  decide +kernel

private def index0187 : Formula × Formula := cutLeft [false] index0186

private def index0188 : Formula × Formula := cutRight [false] index0186

private theorem indexEq0187 : cutSame index0187 := by
  decide +kernel

private def index0189 : Formula × Formula := cutLeft [false,false] index0188

private def index0190 : Formula × Formula := cutRight [false,false] index0188

private theorem indexEq0189 : cutSame index0189 := by
  decide +kernel

private def index0191 : Formula × Formula := cutLeft [false,false,true,false,false] index0190

private def index0192 : Formula × Formula := cutRight [false,false,true,false,false] index0190

private theorem indexEq0191 : cutSame index0191 := by
  decide +kernel

private def index0193 : Formula × Formula := cutLeft [false,false] index0192

private def index0194 : Formula × Formula := cutRight [false,false] index0192

private theorem indexEq0193 : cutSame index0193 := by
  decide +kernel

private def index0195 : Formula × Formula := cutLeft [false,false] index0194

private def index0196 : Formula × Formula := cutRight [false,false] index0194

private theorem indexEq0195 : cutSame index0195 := by
  decide +kernel

private def index0197 : Formula × Formula := cutLeft [false,false] index0196

private def index0198 : Formula × Formula := cutRight [false,false] index0196

private def index0199 : Formula × Formula := cutLeft [true] index0197

private def index0200 : Formula × Formula := cutRight [true] index0197

private theorem indexEq0199 : cutSame index0199 := by
  decide +kernel

private def index0201 : Formula × Formula := cutLeft [true] index0200

private def index0202 : Formula × Formula := cutRight [true] index0200

private theorem indexEq0201 : cutSame index0201 := by
  decide +kernel

private def index0203 : Formula × Formula := cutLeft [true] index0202

private def index0204 : Formula × Formula := cutRight [true] index0202

private theorem indexEq0203 : cutSame index0203 := by
  decide +kernel

private theorem indexEq0204 : cutSame index0204 := by
  decide +kernel

private theorem indexEq0202 : cutSame index0202 :=
  cutJoin [true] index0202 (by rfl) (by rfl) indexEq0203 indexEq0204

private theorem indexEq0200 : cutSame index0200 :=
  cutJoin [true] index0200 (by rfl) (by rfl) indexEq0201 indexEq0202

private theorem indexEq0197 : cutSame index0197 :=
  cutJoin [true] index0197 (by rfl) (by rfl) indexEq0199 indexEq0200

private theorem indexEq0198 : cutSame index0198 := by
  decide +kernel

private theorem indexEq0196 : cutSame index0196 :=
  cutJoin [false,false] index0196 (by rfl) (by rfl) indexEq0197 indexEq0198

private theorem indexEq0194 : cutSame index0194 :=
  cutJoin [false,false] index0194 (by rfl) (by rfl) indexEq0195 indexEq0196

private theorem indexEq0192 : cutSame index0192 :=
  cutJoin [false,false] index0192 (by rfl) (by rfl) indexEq0193 indexEq0194

private theorem indexEq0190 : cutSame index0190 :=
  cutJoin [false,false,true,false,false] index0190 (by rfl) (by rfl) indexEq0191 indexEq0192

private theorem indexEq0188 : cutSame index0188 :=
  cutJoin [false,false] index0188 (by rfl) (by rfl) indexEq0189 indexEq0190

private theorem indexEq0186 : cutSame index0186 :=
  cutJoin [false] index0186 (by rfl) (by rfl) indexEq0187 indexEq0188

private theorem indexEq0184 : cutSame index0184 :=
  cutJoin [true] index0184 (by rfl) (by rfl) indexEq0185 indexEq0186

private theorem indexEq0182 : cutSame index0182 :=
  cutJoin [true] index0182 (by rfl) (by rfl) indexEq0183 indexEq0184

private theorem indexEq0180 : cutSame index0180 :=
  cutJoin [true] index0180 (by rfl) (by rfl) indexEq0181 indexEq0182

private theorem indexEq0177 : cutSame index0177 :=
  cutJoin [true] index0177 (by rfl) (by rfl) indexEq0179 indexEq0180

private theorem indexEq0178 : cutSame index0178 := by
  decide +kernel

private theorem indexEq0176 : cutSame index0176 :=
  cutJoin [false,false] index0176 (by rfl) (by rfl) indexEq0177 indexEq0178

private theorem indexEq0174 : cutSame index0174 :=
  cutJoin [false,false] index0174 (by rfl) (by rfl) indexEq0175 indexEq0176

private theorem indexEq0172 : cutSame index0172 :=
  cutJoin [false,false] index0172 (by rfl) (by rfl) indexEq0173 indexEq0174

private theorem indexEq0170 : cutSame index0170 :=
  cutJoin [false,false,true,false,false] index0170 (by rfl) (by rfl) indexEq0171 indexEq0172

private theorem indexEq0168 : cutSame index0168 :=
  cutJoin [false,false] index0168 (by rfl) (by rfl) indexEq0169 indexEq0170

private theorem indexEq0060 : cutSame index0060 :=
  cutJoin [false,false] index0060 (by rfl) (by rfl) indexEq0167 indexEq0168

private theorem indexEq0014 : cutSame index0014 :=
  cutJoin [false,false] index0014 (by rfl) (by rfl) indexEq0059 indexEq0060

private theorem indexEq0011 : cutSame index0011 :=
  cutJoin [false,true,false,false,true,false,false] index0011 (by rfl) (by rfl) indexEq0013 indexEq0014

private theorem indexEq0012 : cutSame index0012 := by
  decide +kernel

private theorem indexEq0010 : cutSame index0010 :=
  cutJoin [false,false] index0010 (by rfl) (by rfl) indexEq0011 indexEq0012

private theorem indexEq0007 : cutSame index0007 :=
  cutJoin [false,true,false,false,true,false,false] index0007 (by rfl) (by rfl) indexEq0009 indexEq0010

private def index0205 : Formula × Formula := cutLeft [false,false] index0008

private def index0206 : Formula × Formula := cutRight [false,false] index0008

private def index0207 : Formula × Formula := cutLeft [false] index0205

private def index0208 : Formula × Formula := cutRight [false] index0205

private def index0209 : Formula × Formula := cutLeft [true] index0207

private def index0210 : Formula × Formula := cutRight [true] index0207

private theorem indexEq0209 : cutSame index0209 := by
  decide +kernel

private def index0211 : Formula × Formula := cutLeft [] index0210

private def index0212 : Formula × Formula := cutRight [] index0210

private def index0213 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0211

private def index0214 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0211

private theorem indexEq0213 : cutSame index0213 := by
  decide +kernel

private def index0215 : Formula × Formula := cutLeft [false,false] index0214

private def index0216 : Formula × Formula := cutRight [false,false] index0214

private def index0217 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0215

private def index0218 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0215

private theorem indexEq0217 : cutSame index0217 := by
  decide +kernel

private def index0219 : Formula × Formula := cutLeft [false,false] index0218

private def index0220 : Formula × Formula := cutRight [false,false] index0218

private theorem indexEq0219 : cutSame index0219 := by
  decide +kernel

private def index0221 : Formula × Formula := cutLeft [false,false] index0220

private def index0222 : Formula × Formula := cutRight [false,false] index0220

private theorem indexEq0221 : cutSame index0221 := by
  decide +kernel

private def index0223 : Formula × Formula := cutLeft [false,false] index0222

private def index0224 : Formula × Formula := cutRight [false,false] index0222

private theorem indexEq0223 : cutSame index0223 := by
  decide +kernel

private def index0225 : Formula × Formula := cutLeft [false,false,true,false,false] index0224

private def index0226 : Formula × Formula := cutRight [false,false,true,false,false] index0224

private theorem indexEq0225 : cutSame index0225 := by
  decide +kernel

private def index0227 : Formula × Formula := cutLeft [false,false] index0226

private def index0228 : Formula × Formula := cutRight [false,false] index0226

private theorem indexEq0227 : cutSame index0227 := by
  decide +kernel

private def index0229 : Formula × Formula := cutLeft [false,false] index0228

private def index0230 : Formula × Formula := cutRight [false,false] index0228

private theorem indexEq0229 : cutSame index0229 := by
  decide +kernel

private def index0231 : Formula × Formula := cutLeft [false,false] index0230

private def index0232 : Formula × Formula := cutRight [false,false] index0230

private def index0233 : Formula × Formula := cutLeft [true] index0231

private def index0234 : Formula × Formula := cutRight [true] index0231

private theorem indexEq0233 : cutSame index0233 := by
  decide +kernel

private def index0235 : Formula × Formula := cutLeft [true] index0234

private def index0236 : Formula × Formula := cutRight [true] index0234

private theorem indexEq0235 : cutSame index0235 := by
  decide +kernel

private def index0237 : Formula × Formula := cutLeft [true] index0236

private def index0238 : Formula × Formula := cutRight [true] index0236

private theorem indexEq0237 : cutSame index0237 := by
  decide +kernel

private def index0239 : Formula × Formula := cutLeft [true] index0238

private def index0240 : Formula × Formula := cutRight [true] index0238

private theorem indexEq0239 : cutSame index0239 := by
  decide +kernel

private def index0241 : Formula × Formula := cutLeft [false] index0240

private def index0242 : Formula × Formula := cutRight [false] index0240

private theorem indexEq0241 : cutSame index0241 := by
  decide +kernel

private def index0243 : Formula × Formula := cutLeft [false,false] index0242

private def index0244 : Formula × Formula := cutRight [false,false] index0242

private theorem indexEq0243 : cutSame index0243 := by
  decide +kernel

private def index0245 : Formula × Formula := cutLeft [false,false,true,false,false] index0244

private def index0246 : Formula × Formula := cutRight [false,false,true,false,false] index0244

private theorem indexEq0245 : cutSame index0245 := by
  decide +kernel

private def index0247 : Formula × Formula := cutLeft [false,false] index0246

private def index0248 : Formula × Formula := cutRight [false,false] index0246

private theorem indexEq0247 : cutSame index0247 := by
  decide +kernel

private def index0249 : Formula × Formula := cutLeft [false,false] index0248

private def index0250 : Formula × Formula := cutRight [false,false] index0248

private theorem indexEq0249 : cutSame index0249 := by
  decide +kernel

private def index0251 : Formula × Formula := cutLeft [false,false] index0250

private def index0252 : Formula × Formula := cutRight [false,false] index0250

private def index0253 : Formula × Formula := cutLeft [true] index0251

private def index0254 : Formula × Formula := cutRight [true] index0251

private theorem indexEq0253 : cutSame index0253 := by
  decide +kernel

private def index0255 : Formula × Formula := cutLeft [true] index0254

private def index0256 : Formula × Formula := cutRight [true] index0254

private theorem indexEq0255 : cutSame index0255 := by
  decide +kernel

private def index0257 : Formula × Formula := cutLeft [true] index0256

private def index0258 : Formula × Formula := cutRight [true] index0256

private theorem indexEq0257 : cutSame index0257 := by
  decide +kernel

private theorem indexEq0258 : cutSame index0258 := by
  decide +kernel

private theorem indexEq0256 : cutSame index0256 :=
  cutJoin [true] index0256 (by rfl) (by rfl) indexEq0257 indexEq0258

private theorem indexEq0254 : cutSame index0254 :=
  cutJoin [true] index0254 (by rfl) (by rfl) indexEq0255 indexEq0256

private theorem indexEq0251 : cutSame index0251 :=
  cutJoin [true] index0251 (by rfl) (by rfl) indexEq0253 indexEq0254

private theorem indexEq0252 : cutSame index0252 := by
  decide +kernel

private theorem indexEq0250 : cutSame index0250 :=
  cutJoin [false,false] index0250 (by rfl) (by rfl) indexEq0251 indexEq0252

private theorem indexEq0248 : cutSame index0248 :=
  cutJoin [false,false] index0248 (by rfl) (by rfl) indexEq0249 indexEq0250

private theorem indexEq0246 : cutSame index0246 :=
  cutJoin [false,false] index0246 (by rfl) (by rfl) indexEq0247 indexEq0248

private theorem indexEq0244 : cutSame index0244 :=
  cutJoin [false,false,true,false,false] index0244 (by rfl) (by rfl) indexEq0245 indexEq0246

private theorem indexEq0242 : cutSame index0242 :=
  cutJoin [false,false] index0242 (by rfl) (by rfl) indexEq0243 indexEq0244

private theorem indexEq0240 : cutSame index0240 :=
  cutJoin [false] index0240 (by rfl) (by rfl) indexEq0241 indexEq0242

private theorem indexEq0238 : cutSame index0238 :=
  cutJoin [true] index0238 (by rfl) (by rfl) indexEq0239 indexEq0240

private theorem indexEq0236 : cutSame index0236 :=
  cutJoin [true] index0236 (by rfl) (by rfl) indexEq0237 indexEq0238

private theorem indexEq0234 : cutSame index0234 :=
  cutJoin [true] index0234 (by rfl) (by rfl) indexEq0235 indexEq0236

private theorem indexEq0231 : cutSame index0231 :=
  cutJoin [true] index0231 (by rfl) (by rfl) indexEq0233 indexEq0234

private theorem indexEq0232 : cutSame index0232 := by
  decide +kernel

private theorem indexEq0230 : cutSame index0230 :=
  cutJoin [false,false] index0230 (by rfl) (by rfl) indexEq0231 indexEq0232

private theorem indexEq0228 : cutSame index0228 :=
  cutJoin [false,false] index0228 (by rfl) (by rfl) indexEq0229 indexEq0230

private theorem indexEq0226 : cutSame index0226 :=
  cutJoin [false,false] index0226 (by rfl) (by rfl) indexEq0227 indexEq0228

private theorem indexEq0224 : cutSame index0224 :=
  cutJoin [false,false,true,false,false] index0224 (by rfl) (by rfl) indexEq0225 indexEq0226

private theorem indexEq0222 : cutSame index0222 :=
  cutJoin [false,false] index0222 (by rfl) (by rfl) indexEq0223 indexEq0224

private theorem indexEq0220 : cutSame index0220 :=
  cutJoin [false,false] index0220 (by rfl) (by rfl) indexEq0221 indexEq0222

private theorem indexEq0218 : cutSame index0218 :=
  cutJoin [false,false] index0218 (by rfl) (by rfl) indexEq0219 indexEq0220

private theorem indexEq0215 : cutSame index0215 :=
  cutJoin [false,true,false,false,true,false,false] index0215 (by rfl) (by rfl) indexEq0217 indexEq0218

private theorem indexEq0216 : cutSame index0216 := by
  decide +kernel

private theorem indexEq0214 : cutSame index0214 :=
  cutJoin [false,false] index0214 (by rfl) (by rfl) indexEq0215 indexEq0216

private theorem indexEq0211 : cutSame index0211 :=
  cutJoin [false,true,false,false,true,false,false] index0211 (by rfl) (by rfl) indexEq0213 indexEq0214

private def index0259 : Formula × Formula := cutLeft [true] index0212

private def index0260 : Formula × Formula := cutRight [true] index0212

private theorem indexEq0259 : cutSame index0259 := by
  decide +kernel

private def index0261 : Formula × Formula := cutLeft [] index0260

private def index0262 : Formula × Formula := cutRight [] index0260

private def index0263 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0261

private def index0264 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0261

private theorem indexEq0263 : cutSame index0263 := by
  decide +kernel

private def index0265 : Formula × Formula := cutLeft [false,false] index0264

private def index0266 : Formula × Formula := cutRight [false,false] index0264

private def index0267 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0265

private def index0268 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0265

private theorem indexEq0267 : cutSame index0267 := by
  decide +kernel

private def index0269 : Formula × Formula := cutLeft [false,false] index0268

private def index0270 : Formula × Formula := cutRight [false,false] index0268

private theorem indexEq0269 : cutSame index0269 := by
  decide +kernel

private def index0271 : Formula × Formula := cutLeft [false,false] index0270

private def index0272 : Formula × Formula := cutRight [false,false] index0270

private theorem indexEq0271 : cutSame index0271 := by
  decide +kernel

private def index0273 : Formula × Formula := cutLeft [false,false] index0272

private def index0274 : Formula × Formula := cutRight [false,false] index0272

private theorem indexEq0273 : cutSame index0273 := by
  decide +kernel

private def index0275 : Formula × Formula := cutLeft [false,false,true,false,false] index0274

private def index0276 : Formula × Formula := cutRight [false,false,true,false,false] index0274

private theorem indexEq0275 : cutSame index0275 := by
  decide +kernel

private def index0277 : Formula × Formula := cutLeft [false,false] index0276

private def index0278 : Formula × Formula := cutRight [false,false] index0276

private theorem indexEq0277 : cutSame index0277 := by
  decide +kernel

private def index0279 : Formula × Formula := cutLeft [false,false] index0278

private def index0280 : Formula × Formula := cutRight [false,false] index0278

private theorem indexEq0279 : cutSame index0279 := by
  decide +kernel

private def index0281 : Formula × Formula := cutLeft [false,false] index0280

private def index0282 : Formula × Formula := cutRight [false,false] index0280

private def index0283 : Formula × Formula := cutLeft [true] index0281

private def index0284 : Formula × Formula := cutRight [true] index0281

private theorem indexEq0283 : cutSame index0283 := by
  decide +kernel

private def index0285 : Formula × Formula := cutLeft [true] index0284

private def index0286 : Formula × Formula := cutRight [true] index0284

private theorem indexEq0285 : cutSame index0285 := by
  decide +kernel

private def index0287 : Formula × Formula := cutLeft [true] index0286

private def index0288 : Formula × Formula := cutRight [true] index0286

private theorem indexEq0287 : cutSame index0287 := by
  decide +kernel

private def index0289 : Formula × Formula := cutLeft [true] index0288

private def index0290 : Formula × Formula := cutRight [true] index0288

private theorem indexEq0289 : cutSame index0289 := by
  decide +kernel

private def index0291 : Formula × Formula := cutLeft [false] index0290

private def index0292 : Formula × Formula := cutRight [false] index0290

private theorem indexEq0291 : cutSame index0291 := by
  decide +kernel

private def index0293 : Formula × Formula := cutLeft [false,false] index0292

private def index0294 : Formula × Formula := cutRight [false,false] index0292

private theorem indexEq0293 : cutSame index0293 := by
  decide +kernel

private def index0295 : Formula × Formula := cutLeft [false,false,true,false,false] index0294

private def index0296 : Formula × Formula := cutRight [false,false,true,false,false] index0294

private theorem indexEq0295 : cutSame index0295 := by
  decide +kernel

private def index0297 : Formula × Formula := cutLeft [false,false] index0296

private def index0298 : Formula × Formula := cutRight [false,false] index0296

private theorem indexEq0297 : cutSame index0297 := by
  decide +kernel

private def index0299 : Formula × Formula := cutLeft [false,false] index0298

private def index0300 : Formula × Formula := cutRight [false,false] index0298

private theorem indexEq0299 : cutSame index0299 := by
  decide +kernel

private def index0301 : Formula × Formula := cutLeft [false,false] index0300

private def index0302 : Formula × Formula := cutRight [false,false] index0300

private def index0303 : Formula × Formula := cutLeft [true] index0301

private def index0304 : Formula × Formula := cutRight [true] index0301

private theorem indexEq0303 : cutSame index0303 := by
  decide +kernel

private def index0305 : Formula × Formula := cutLeft [true] index0304

private def index0306 : Formula × Formula := cutRight [true] index0304

private theorem indexEq0305 : cutSame index0305 := by
  decide +kernel

private def index0307 : Formula × Formula := cutLeft [true] index0306

private def index0308 : Formula × Formula := cutRight [true] index0306

private theorem indexEq0307 : cutSame index0307 := by
  decide +kernel

private theorem indexEq0308 : cutSame index0308 := by
  decide +kernel

private theorem indexEq0306 : cutSame index0306 :=
  cutJoin [true] index0306 (by rfl) (by rfl) indexEq0307 indexEq0308

private theorem indexEq0304 : cutSame index0304 :=
  cutJoin [true] index0304 (by rfl) (by rfl) indexEq0305 indexEq0306

private theorem indexEq0301 : cutSame index0301 :=
  cutJoin [true] index0301 (by rfl) (by rfl) indexEq0303 indexEq0304

private theorem indexEq0302 : cutSame index0302 := by
  decide +kernel

private theorem indexEq0300 : cutSame index0300 :=
  cutJoin [false,false] index0300 (by rfl) (by rfl) indexEq0301 indexEq0302

private theorem indexEq0298 : cutSame index0298 :=
  cutJoin [false,false] index0298 (by rfl) (by rfl) indexEq0299 indexEq0300

private theorem indexEq0296 : cutSame index0296 :=
  cutJoin [false,false] index0296 (by rfl) (by rfl) indexEq0297 indexEq0298

private theorem indexEq0294 : cutSame index0294 :=
  cutJoin [false,false,true,false,false] index0294 (by rfl) (by rfl) indexEq0295 indexEq0296

private theorem indexEq0292 : cutSame index0292 :=
  cutJoin [false,false] index0292 (by rfl) (by rfl) indexEq0293 indexEq0294

private theorem indexEq0290 : cutSame index0290 :=
  cutJoin [false] index0290 (by rfl) (by rfl) indexEq0291 indexEq0292

private theorem indexEq0288 : cutSame index0288 :=
  cutJoin [true] index0288 (by rfl) (by rfl) indexEq0289 indexEq0290

private theorem indexEq0286 : cutSame index0286 :=
  cutJoin [true] index0286 (by rfl) (by rfl) indexEq0287 indexEq0288

private theorem indexEq0284 : cutSame index0284 :=
  cutJoin [true] index0284 (by rfl) (by rfl) indexEq0285 indexEq0286

private theorem indexEq0281 : cutSame index0281 :=
  cutJoin [true] index0281 (by rfl) (by rfl) indexEq0283 indexEq0284

private theorem indexEq0282 : cutSame index0282 := by
  decide +kernel

private theorem indexEq0280 : cutSame index0280 :=
  cutJoin [false,false] index0280 (by rfl) (by rfl) indexEq0281 indexEq0282

private theorem indexEq0278 : cutSame index0278 :=
  cutJoin [false,false] index0278 (by rfl) (by rfl) indexEq0279 indexEq0280

private theorem indexEq0276 : cutSame index0276 :=
  cutJoin [false,false] index0276 (by rfl) (by rfl) indexEq0277 indexEq0278

private theorem indexEq0274 : cutSame index0274 :=
  cutJoin [false,false,true,false,false] index0274 (by rfl) (by rfl) indexEq0275 indexEq0276

private theorem indexEq0272 : cutSame index0272 :=
  cutJoin [false,false] index0272 (by rfl) (by rfl) indexEq0273 indexEq0274

private theorem indexEq0270 : cutSame index0270 :=
  cutJoin [false,false] index0270 (by rfl) (by rfl) indexEq0271 indexEq0272

private theorem indexEq0268 : cutSame index0268 :=
  cutJoin [false,false] index0268 (by rfl) (by rfl) indexEq0269 indexEq0270

private theorem indexEq0265 : cutSame index0265 :=
  cutJoin [false,true,false,false,true,false,false] index0265 (by rfl) (by rfl) indexEq0267 indexEq0268

private theorem indexEq0266 : cutSame index0266 := by
  decide +kernel

private theorem indexEq0264 : cutSame index0264 :=
  cutJoin [false,false] index0264 (by rfl) (by rfl) indexEq0265 indexEq0266

private theorem indexEq0261 : cutSame index0261 :=
  cutJoin [false,true,false,false,true,false,false] index0261 (by rfl) (by rfl) indexEq0263 indexEq0264

private def index0309 : Formula × Formula := cutLeft [false,true] index0262

private def index0310 : Formula × Formula := cutRight [false,true] index0262

private theorem indexEq0309 : cutSame index0309 := by
  decide +kernel

private def index0311 : Formula × Formula := cutLeft [false,false] index0310

private def index0312 : Formula × Formula := cutRight [false,false] index0310

private def index0313 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0311

private def index0314 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0311

private theorem indexEq0313 : cutSame index0313 := by
  decide +kernel

private def index0315 : Formula × Formula := cutLeft [false,false] index0314

private def index0316 : Formula × Formula := cutRight [false,false] index0314

private def index0317 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0315

private def index0318 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0315

private theorem indexEq0317 : cutSame index0317 := by
  decide +kernel

private def index0319 : Formula × Formula := cutLeft [false,false] index0318

private def index0320 : Formula × Formula := cutRight [false,false] index0318

private theorem indexEq0319 : cutSame index0319 := by
  decide +kernel

private def index0321 : Formula × Formula := cutLeft [false,false] index0320

private def index0322 : Formula × Formula := cutRight [false,false] index0320

private theorem indexEq0321 : cutSame index0321 := by
  decide +kernel

private def index0323 : Formula × Formula := cutLeft [false,false] index0322

private def index0324 : Formula × Formula := cutRight [false,false] index0322

private theorem indexEq0323 : cutSame index0323 := by
  decide +kernel

private def index0325 : Formula × Formula := cutLeft [false,false,true,false,false] index0324

private def index0326 : Formula × Formula := cutRight [false,false,true,false,false] index0324

private theorem indexEq0325 : cutSame index0325 := by
  decide +kernel

private def index0327 : Formula × Formula := cutLeft [false,false] index0326

private def index0328 : Formula × Formula := cutRight [false,false] index0326

private theorem indexEq0327 : cutSame index0327 := by
  decide +kernel

private def index0329 : Formula × Formula := cutLeft [false,false] index0328

private def index0330 : Formula × Formula := cutRight [false,false] index0328

private theorem indexEq0329 : cutSame index0329 := by
  decide +kernel

private def index0331 : Formula × Formula := cutLeft [false,false] index0330

private def index0332 : Formula × Formula := cutRight [false,false] index0330

private def index0333 : Formula × Formula := cutLeft [true] index0331

private def index0334 : Formula × Formula := cutRight [true] index0331

private theorem indexEq0333 : cutSame index0333 := by
  decide +kernel

private def index0335 : Formula × Formula := cutLeft [true] index0334

private def index0336 : Formula × Formula := cutRight [true] index0334

private theorem indexEq0335 : cutSame index0335 := by
  decide +kernel

private def index0337 : Formula × Formula := cutLeft [true] index0336

private def index0338 : Formula × Formula := cutRight [true] index0336

private theorem indexEq0337 : cutSame index0337 := by
  decide +kernel

private def index0339 : Formula × Formula := cutLeft [true] index0338

private def index0340 : Formula × Formula := cutRight [true] index0338

private theorem indexEq0339 : cutSame index0339 := by
  decide +kernel

private def index0341 : Formula × Formula := cutLeft [false] index0340

private def index0342 : Formula × Formula := cutRight [false] index0340

private theorem indexEq0341 : cutSame index0341 := by
  decide +kernel

private def index0343 : Formula × Formula := cutLeft [false,false] index0342

private def index0344 : Formula × Formula := cutRight [false,false] index0342

private theorem indexEq0343 : cutSame index0343 := by
  decide +kernel

private def index0345 : Formula × Formula := cutLeft [false,false,true,false,false] index0344

private def index0346 : Formula × Formula := cutRight [false,false,true,false,false] index0344

private theorem indexEq0345 : cutSame index0345 := by
  decide +kernel

private def index0347 : Formula × Formula := cutLeft [false,false] index0346

private def index0348 : Formula × Formula := cutRight [false,false] index0346

private theorem indexEq0347 : cutSame index0347 := by
  decide +kernel

private def index0349 : Formula × Formula := cutLeft [false,false] index0348

private def index0350 : Formula × Formula := cutRight [false,false] index0348

private theorem indexEq0349 : cutSame index0349 := by
  decide +kernel

private def index0351 : Formula × Formula := cutLeft [false,false] index0350

private def index0352 : Formula × Formula := cutRight [false,false] index0350

private def index0353 : Formula × Formula := cutLeft [true] index0351

private def index0354 : Formula × Formula := cutRight [true] index0351

private theorem indexEq0353 : cutSame index0353 := by
  decide +kernel

private def index0355 : Formula × Formula := cutLeft [true] index0354

private def index0356 : Formula × Formula := cutRight [true] index0354

private theorem indexEq0355 : cutSame index0355 := by
  decide +kernel

private def index0357 : Formula × Formula := cutLeft [true] index0356

private def index0358 : Formula × Formula := cutRight [true] index0356

private theorem indexEq0357 : cutSame index0357 := by
  decide +kernel

private theorem indexEq0358 : cutSame index0358 := by
  decide +kernel

private theorem indexEq0356 : cutSame index0356 :=
  cutJoin [true] index0356 (by rfl) (by rfl) indexEq0357 indexEq0358

private theorem indexEq0354 : cutSame index0354 :=
  cutJoin [true] index0354 (by rfl) (by rfl) indexEq0355 indexEq0356

private theorem indexEq0351 : cutSame index0351 :=
  cutJoin [true] index0351 (by rfl) (by rfl) indexEq0353 indexEq0354

private theorem indexEq0352 : cutSame index0352 := by
  decide +kernel

private theorem indexEq0350 : cutSame index0350 :=
  cutJoin [false,false] index0350 (by rfl) (by rfl) indexEq0351 indexEq0352

private theorem indexEq0348 : cutSame index0348 :=
  cutJoin [false,false] index0348 (by rfl) (by rfl) indexEq0349 indexEq0350

private theorem indexEq0346 : cutSame index0346 :=
  cutJoin [false,false] index0346 (by rfl) (by rfl) indexEq0347 indexEq0348

private theorem indexEq0344 : cutSame index0344 :=
  cutJoin [false,false,true,false,false] index0344 (by rfl) (by rfl) indexEq0345 indexEq0346

private theorem indexEq0342 : cutSame index0342 :=
  cutJoin [false,false] index0342 (by rfl) (by rfl) indexEq0343 indexEq0344

private theorem indexEq0340 : cutSame index0340 :=
  cutJoin [false] index0340 (by rfl) (by rfl) indexEq0341 indexEq0342

private theorem indexEq0338 : cutSame index0338 :=
  cutJoin [true] index0338 (by rfl) (by rfl) indexEq0339 indexEq0340

private theorem indexEq0336 : cutSame index0336 :=
  cutJoin [true] index0336 (by rfl) (by rfl) indexEq0337 indexEq0338

private theorem indexEq0334 : cutSame index0334 :=
  cutJoin [true] index0334 (by rfl) (by rfl) indexEq0335 indexEq0336

private theorem indexEq0331 : cutSame index0331 :=
  cutJoin [true] index0331 (by rfl) (by rfl) indexEq0333 indexEq0334

private theorem indexEq0332 : cutSame index0332 := by
  decide +kernel

private theorem indexEq0330 : cutSame index0330 :=
  cutJoin [false,false] index0330 (by rfl) (by rfl) indexEq0331 indexEq0332

private theorem indexEq0328 : cutSame index0328 :=
  cutJoin [false,false] index0328 (by rfl) (by rfl) indexEq0329 indexEq0330

private theorem indexEq0326 : cutSame index0326 :=
  cutJoin [false,false] index0326 (by rfl) (by rfl) indexEq0327 indexEq0328

private theorem indexEq0324 : cutSame index0324 :=
  cutJoin [false,false,true,false,false] index0324 (by rfl) (by rfl) indexEq0325 indexEq0326

private theorem indexEq0322 : cutSame index0322 :=
  cutJoin [false,false] index0322 (by rfl) (by rfl) indexEq0323 indexEq0324

private theorem indexEq0320 : cutSame index0320 :=
  cutJoin [false,false] index0320 (by rfl) (by rfl) indexEq0321 indexEq0322

private theorem indexEq0318 : cutSame index0318 :=
  cutJoin [false,false] index0318 (by rfl) (by rfl) indexEq0319 indexEq0320

private theorem indexEq0315 : cutSame index0315 :=
  cutJoin [false,true,false,false,true,false,false] index0315 (by rfl) (by rfl) indexEq0317 indexEq0318

private theorem indexEq0316 : cutSame index0316 := by
  decide +kernel

private theorem indexEq0314 : cutSame index0314 :=
  cutJoin [false,false] index0314 (by rfl) (by rfl) indexEq0315 indexEq0316

private theorem indexEq0311 : cutSame index0311 :=
  cutJoin [false,true,false,false,true,false,false] index0311 (by rfl) (by rfl) indexEq0313 indexEq0314

private def index0359 : Formula × Formula := cutLeft [false,false] index0312

private def index0360 : Formula × Formula := cutRight [false,false] index0312

private def index0361 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0359

private def index0362 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0359

private theorem indexEq0361 : cutSame index0361 := by
  decide +kernel

private def index0363 : Formula × Formula := cutLeft [false,false] index0362

private def index0364 : Formula × Formula := cutRight [false,false] index0362

private def index0365 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0363

private def index0366 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0363

private def index0367 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0365

private def index0368 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0365

private theorem indexEq0367 : cutSame index0367 := by
  decide +kernel

private def index0369 : Formula × Formula := cutLeft [false,false] index0368

private def index0370 : Formula × Formula := cutRight [false,false] index0368

private theorem indexEq0369 : cutSame index0369 := by
  decide +kernel

private def index0371 : Formula × Formula := cutLeft [false,false] index0370

private def index0372 : Formula × Formula := cutRight [false,false] index0370

private theorem indexEq0371 : cutSame index0371 := by
  decide +kernel

private def index0373 : Formula × Formula := cutLeft [false,false] index0372

private def index0374 : Formula × Formula := cutRight [false,false] index0372

private theorem indexEq0373 : cutSame index0373 := by
  decide +kernel

private def index0375 : Formula × Formula := cutLeft [false,false,true,false,false] index0374

private def index0376 : Formula × Formula := cutRight [false,false,true,false,false] index0374

private theorem indexEq0375 : cutSame index0375 := by
  decide +kernel

private def index0377 : Formula × Formula := cutLeft [false,false] index0376

private def index0378 : Formula × Formula := cutRight [false,false] index0376

private theorem indexEq0377 : cutSame index0377 := by
  decide +kernel

private def index0379 : Formula × Formula := cutLeft [false,false] index0378

private def index0380 : Formula × Formula := cutRight [false,false] index0378

private theorem indexEq0379 : cutSame index0379 := by
  decide +kernel

private def index0381 : Formula × Formula := cutLeft [false,false] index0380

private def index0382 : Formula × Formula := cutRight [false,false] index0380

private def index0383 : Formula × Formula := cutLeft [true] index0381

private def index0384 : Formula × Formula := cutRight [true] index0381

private theorem indexEq0383 : cutSame index0383 := by
  decide +kernel

private def index0385 : Formula × Formula := cutLeft [true] index0384

private def index0386 : Formula × Formula := cutRight [true] index0384

private theorem indexEq0385 : cutSame index0385 := by
  decide +kernel

private def index0387 : Formula × Formula := cutLeft [true] index0386

private def index0388 : Formula × Formula := cutRight [true] index0386

private theorem indexEq0387 : cutSame index0387 := by
  decide +kernel

private def index0389 : Formula × Formula := cutLeft [true] index0388

private def index0390 : Formula × Formula := cutRight [true] index0388

private theorem indexEq0389 : cutSame index0389 := by
  decide +kernel

private def index0391 : Formula × Formula := cutLeft [false] index0390

private def index0392 : Formula × Formula := cutRight [false] index0390

private theorem indexEq0391 : cutSame index0391 := by
  decide +kernel

private def index0393 : Formula × Formula := cutLeft [false,false] index0392

private def index0394 : Formula × Formula := cutRight [false,false] index0392

private theorem indexEq0393 : cutSame index0393 := by
  decide +kernel

private def index0395 : Formula × Formula := cutLeft [false,false,true,false,false] index0394

private def index0396 : Formula × Formula := cutRight [false,false,true,false,false] index0394

private theorem indexEq0395 : cutSame index0395 := by
  decide +kernel

private def index0397 : Formula × Formula := cutLeft [false,false] index0396

private def index0398 : Formula × Formula := cutRight [false,false] index0396

private theorem indexEq0397 : cutSame index0397 := by
  decide +kernel

private def index0399 : Formula × Formula := cutLeft [false,false] index0398

private def index0400 : Formula × Formula := cutRight [false,false] index0398

private theorem indexEq0399 : cutSame index0399 := by
  decide +kernel

private def index0401 : Formula × Formula := cutLeft [false,false] index0400

private def index0402 : Formula × Formula := cutRight [false,false] index0400

private def index0403 : Formula × Formula := cutLeft [true] index0401

private def index0404 : Formula × Formula := cutRight [true] index0401

private theorem indexEq0403 : cutSame index0403 := by
  decide +kernel

private def index0405 : Formula × Formula := cutLeft [true] index0404

private def index0406 : Formula × Formula := cutRight [true] index0404

private theorem indexEq0405 : cutSame index0405 := by
  decide +kernel

private def index0407 : Formula × Formula := cutLeft [true] index0406

private def index0408 : Formula × Formula := cutRight [true] index0406

private theorem indexEq0407 : cutSame index0407 := by
  decide +kernel

private theorem indexEq0408 : cutSame index0408 := by
  decide +kernel

private theorem indexEq0406 : cutSame index0406 :=
  cutJoin [true] index0406 (by rfl) (by rfl) indexEq0407 indexEq0408

private theorem indexEq0404 : cutSame index0404 :=
  cutJoin [true] index0404 (by rfl) (by rfl) indexEq0405 indexEq0406

private theorem indexEq0401 : cutSame index0401 :=
  cutJoin [true] index0401 (by rfl) (by rfl) indexEq0403 indexEq0404

private theorem indexEq0402 : cutSame index0402 := by
  decide +kernel

private theorem indexEq0400 : cutSame index0400 :=
  cutJoin [false,false] index0400 (by rfl) (by rfl) indexEq0401 indexEq0402

private theorem indexEq0398 : cutSame index0398 :=
  cutJoin [false,false] index0398 (by rfl) (by rfl) indexEq0399 indexEq0400

private theorem indexEq0396 : cutSame index0396 :=
  cutJoin [false,false] index0396 (by rfl) (by rfl) indexEq0397 indexEq0398

private theorem indexEq0394 : cutSame index0394 :=
  cutJoin [false,false,true,false,false] index0394 (by rfl) (by rfl) indexEq0395 indexEq0396

private theorem indexEq0392 : cutSame index0392 :=
  cutJoin [false,false] index0392 (by rfl) (by rfl) indexEq0393 indexEq0394

private theorem indexEq0390 : cutSame index0390 :=
  cutJoin [false] index0390 (by rfl) (by rfl) indexEq0391 indexEq0392

private theorem indexEq0388 : cutSame index0388 :=
  cutJoin [true] index0388 (by rfl) (by rfl) indexEq0389 indexEq0390

private theorem indexEq0386 : cutSame index0386 :=
  cutJoin [true] index0386 (by rfl) (by rfl) indexEq0387 indexEq0388

private theorem indexEq0384 : cutSame index0384 :=
  cutJoin [true] index0384 (by rfl) (by rfl) indexEq0385 indexEq0386

private theorem indexEq0381 : cutSame index0381 :=
  cutJoin [true] index0381 (by rfl) (by rfl) indexEq0383 indexEq0384

private theorem indexEq0382 : cutSame index0382 := by
  decide +kernel

private theorem indexEq0380 : cutSame index0380 :=
  cutJoin [false,false] index0380 (by rfl) (by rfl) indexEq0381 indexEq0382

private theorem indexEq0378 : cutSame index0378 :=
  cutJoin [false,false] index0378 (by rfl) (by rfl) indexEq0379 indexEq0380

private theorem indexEq0376 : cutSame index0376 :=
  cutJoin [false,false] index0376 (by rfl) (by rfl) indexEq0377 indexEq0378

private theorem indexEq0374 : cutSame index0374 :=
  cutJoin [false,false,true,false,false] index0374 (by rfl) (by rfl) indexEq0375 indexEq0376

private theorem indexEq0372 : cutSame index0372 :=
  cutJoin [false,false] index0372 (by rfl) (by rfl) indexEq0373 indexEq0374

private theorem indexEq0370 : cutSame index0370 :=
  cutJoin [false,false] index0370 (by rfl) (by rfl) indexEq0371 indexEq0372

private theorem indexEq0368 : cutSame index0368 :=
  cutJoin [false,false] index0368 (by rfl) (by rfl) indexEq0369 indexEq0370

private theorem indexEq0365 : cutSame index0365 :=
  cutJoin [false,true,false,false,true,false,false] index0365 (by rfl) (by rfl) indexEq0367 indexEq0368

private theorem indexEq0366 : cutSame index0366 := by
  decide +kernel

private theorem indexEq0363 : cutSame index0363 :=
  cutJoin [false,true,false,false,true,false,false] index0363 (by rfl) (by rfl) indexEq0365 indexEq0366

private theorem indexEq0364 : cutSame index0364 := by
  decide +kernel

private theorem indexEq0362 : cutSame index0362 :=
  cutJoin [false,false] index0362 (by rfl) (by rfl) indexEq0363 indexEq0364

private theorem indexEq0359 : cutSame index0359 :=
  cutJoin [false,true,false,false,true,false,false] index0359 (by rfl) (by rfl) indexEq0361 indexEq0362

private def index0409 : Formula × Formula := cutLeft [false,false,true] index0360

private def index0410 : Formula × Formula := cutRight [false,false,true] index0360

private theorem indexEq0409 : cutSame index0409 := by
  decide +kernel

private def index0411 : Formula × Formula := cutLeft [false,false] index0410

private def index0412 : Formula × Formula := cutRight [false,false] index0410

private theorem indexEq0411 : cutSame index0411 := by
  decide +kernel

private def index0413 : Formula × Formula := cutLeft [false,false,true] index0412

private def index0414 : Formula × Formula := cutRight [false,false,true] index0412

private theorem indexEq0413 : cutSame index0413 := by
  decide +kernel

private def index0415 : Formula × Formula := cutLeft [false,false] index0414

private def index0416 : Formula × Formula := cutRight [false,false] index0414

private def index0417 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0415

private def index0418 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0415

private theorem indexEq0417 : cutSame index0417 := by
  decide +kernel

private def index0419 : Formula × Formula := cutLeft [false,false] index0418

private def index0420 : Formula × Formula := cutRight [false,false] index0418

private def index0421 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0419

private def index0422 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0419

private def index0423 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0421

private def index0424 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0421

private def index0425 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0423

private def index0426 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0423

private theorem indexEq0425 : cutSame index0425 := by
  decide +kernel

private def index0427 : Formula × Formula := cutLeft [false,false] index0426

private def index0428 : Formula × Formula := cutRight [false,false] index0426

private theorem indexEq0427 : cutSame index0427 := by
  decide +kernel

private def index0429 : Formula × Formula := cutLeft [false,false] index0428

private def index0430 : Formula × Formula := cutRight [false,false] index0428

private theorem indexEq0429 : cutSame index0429 := by
  decide +kernel

private def index0431 : Formula × Formula := cutLeft [false,false] index0430

private def index0432 : Formula × Formula := cutRight [false,false] index0430

private theorem indexEq0431 : cutSame index0431 := by
  decide +kernel

private def index0433 : Formula × Formula := cutLeft [false,false,true,false,false] index0432

private def index0434 : Formula × Formula := cutRight [false,false,true,false,false] index0432

private theorem indexEq0433 : cutSame index0433 := by
  decide +kernel

private def index0435 : Formula × Formula := cutLeft [false,false] index0434

private def index0436 : Formula × Formula := cutRight [false,false] index0434

private theorem indexEq0435 : cutSame index0435 := by
  decide +kernel

private def index0437 : Formula × Formula := cutLeft [false,false] index0436

private def index0438 : Formula × Formula := cutRight [false,false] index0436

private theorem indexEq0437 : cutSame index0437 := by
  decide +kernel

private def index0439 : Formula × Formula := cutLeft [false,false] index0438

private def index0440 : Formula × Formula := cutRight [false,false] index0438

private def index0441 : Formula × Formula := cutLeft [true] index0439

private def index0442 : Formula × Formula := cutRight [true] index0439

private theorem indexEq0441 : cutSame index0441 := by
  decide +kernel

private def index0443 : Formula × Formula := cutLeft [true] index0442

private def index0444 : Formula × Formula := cutRight [true] index0442

private theorem indexEq0443 : cutSame index0443 := by
  decide +kernel

private def index0445 : Formula × Formula := cutLeft [true] index0444

private def index0446 : Formula × Formula := cutRight [true] index0444

private theorem indexEq0445 : cutSame index0445 := by
  decide +kernel

private def index0447 : Formula × Formula := cutLeft [true] index0446

private def index0448 : Formula × Formula := cutRight [true] index0446

private theorem indexEq0447 : cutSame index0447 := by
  decide +kernel

private def index0449 : Formula × Formula := cutLeft [false] index0448

private def index0450 : Formula × Formula := cutRight [false] index0448

private theorem indexEq0449 : cutSame index0449 := by
  decide +kernel

private def index0451 : Formula × Formula := cutLeft [false,false] index0450

private def index0452 : Formula × Formula := cutRight [false,false] index0450

private theorem indexEq0451 : cutSame index0451 := by
  decide +kernel

private def index0453 : Formula × Formula := cutLeft [false,false,true,false,false] index0452

private def index0454 : Formula × Formula := cutRight [false,false,true,false,false] index0452

private theorem indexEq0453 : cutSame index0453 := by
  decide +kernel

private def index0455 : Formula × Formula := cutLeft [false,false] index0454

private def index0456 : Formula × Formula := cutRight [false,false] index0454

private theorem indexEq0455 : cutSame index0455 := by
  decide +kernel

private def index0457 : Formula × Formula := cutLeft [false,false] index0456

private def index0458 : Formula × Formula := cutRight [false,false] index0456

private theorem indexEq0457 : cutSame index0457 := by
  decide +kernel

private def index0459 : Formula × Formula := cutLeft [false,false] index0458

private def index0460 : Formula × Formula := cutRight [false,false] index0458

private def index0461 : Formula × Formula := cutLeft [true] index0459

private def index0462 : Formula × Formula := cutRight [true] index0459

private theorem indexEq0461 : cutSame index0461 := by
  decide +kernel

private def index0463 : Formula × Formula := cutLeft [true] index0462

private def index0464 : Formula × Formula := cutRight [true] index0462

private theorem indexEq0463 : cutSame index0463 := by
  decide +kernel

private def index0465 : Formula × Formula := cutLeft [true] index0464

private def index0466 : Formula × Formula := cutRight [true] index0464

private theorem indexEq0465 : cutSame index0465 := by
  decide +kernel

private theorem indexEq0466 : cutSame index0466 := by
  decide +kernel

private theorem indexEq0464 : cutSame index0464 :=
  cutJoin [true] index0464 (by rfl) (by rfl) indexEq0465 indexEq0466

private theorem indexEq0462 : cutSame index0462 :=
  cutJoin [true] index0462 (by rfl) (by rfl) indexEq0463 indexEq0464

private theorem indexEq0459 : cutSame index0459 :=
  cutJoin [true] index0459 (by rfl) (by rfl) indexEq0461 indexEq0462

private theorem indexEq0460 : cutSame index0460 := by
  decide +kernel

private theorem indexEq0458 : cutSame index0458 :=
  cutJoin [false,false] index0458 (by rfl) (by rfl) indexEq0459 indexEq0460

private theorem indexEq0456 : cutSame index0456 :=
  cutJoin [false,false] index0456 (by rfl) (by rfl) indexEq0457 indexEq0458

private theorem indexEq0454 : cutSame index0454 :=
  cutJoin [false,false] index0454 (by rfl) (by rfl) indexEq0455 indexEq0456

private theorem indexEq0452 : cutSame index0452 :=
  cutJoin [false,false,true,false,false] index0452 (by rfl) (by rfl) indexEq0453 indexEq0454

private theorem indexEq0450 : cutSame index0450 :=
  cutJoin [false,false] index0450 (by rfl) (by rfl) indexEq0451 indexEq0452

private theorem indexEq0448 : cutSame index0448 :=
  cutJoin [false] index0448 (by rfl) (by rfl) indexEq0449 indexEq0450

private theorem indexEq0446 : cutSame index0446 :=
  cutJoin [true] index0446 (by rfl) (by rfl) indexEq0447 indexEq0448

private theorem indexEq0444 : cutSame index0444 :=
  cutJoin [true] index0444 (by rfl) (by rfl) indexEq0445 indexEq0446

private theorem indexEq0442 : cutSame index0442 :=
  cutJoin [true] index0442 (by rfl) (by rfl) indexEq0443 indexEq0444

private theorem indexEq0439 : cutSame index0439 :=
  cutJoin [true] index0439 (by rfl) (by rfl) indexEq0441 indexEq0442

private theorem indexEq0440 : cutSame index0440 := by
  decide +kernel

private theorem indexEq0438 : cutSame index0438 :=
  cutJoin [false,false] index0438 (by rfl) (by rfl) indexEq0439 indexEq0440

private theorem indexEq0436 : cutSame index0436 :=
  cutJoin [false,false] index0436 (by rfl) (by rfl) indexEq0437 indexEq0438

private theorem indexEq0434 : cutSame index0434 :=
  cutJoin [false,false] index0434 (by rfl) (by rfl) indexEq0435 indexEq0436

private theorem indexEq0432 : cutSame index0432 :=
  cutJoin [false,false,true,false,false] index0432 (by rfl) (by rfl) indexEq0433 indexEq0434

private theorem indexEq0430 : cutSame index0430 :=
  cutJoin [false,false] index0430 (by rfl) (by rfl) indexEq0431 indexEq0432

private theorem indexEq0428 : cutSame index0428 :=
  cutJoin [false,false] index0428 (by rfl) (by rfl) indexEq0429 indexEq0430

private theorem indexEq0426 : cutSame index0426 :=
  cutJoin [false,false] index0426 (by rfl) (by rfl) indexEq0427 indexEq0428

private theorem indexEq0423 : cutSame index0423 :=
  cutJoin [false,true,false,false,true,false,false] index0423 (by rfl) (by rfl) indexEq0425 indexEq0426

private theorem indexEq0424 : cutSame index0424 := by
  decide +kernel

private theorem indexEq0421 : cutSame index0421 :=
  cutJoin [false,true,false,false,true,false,false] index0421 (by rfl) (by rfl) indexEq0423 indexEq0424

private def index0467 : Formula × Formula := cutLeft [false,false] index0422

private def index0468 : Formula × Formula := cutRight [false,false] index0422

private def index0469 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0467

private def index0470 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0467

private theorem indexEq0469 : cutSame index0469 := by
  decide +kernel

private def index0471 : Formula × Formula := cutLeft [false,false] index0470

private def index0472 : Formula × Formula := cutRight [false,false] index0470

private def index0473 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0471

private def index0474 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0471

private def index0475 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0473

private def index0476 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0473

private theorem indexEq0475 : cutSame index0475 := by
  decide +kernel

private def index0477 : Formula × Formula := cutLeft [false,false] index0476

private def index0478 : Formula × Formula := cutRight [false,false] index0476

private theorem indexEq0477 : cutSame index0477 := by
  decide +kernel

private def index0479 : Formula × Formula := cutLeft [false,false] index0478

private def index0480 : Formula × Formula := cutRight [false,false] index0478

private theorem indexEq0479 : cutSame index0479 := by
  decide +kernel

private def index0481 : Formula × Formula := cutLeft [false,false] index0480

private def index0482 : Formula × Formula := cutRight [false,false] index0480

private theorem indexEq0481 : cutSame index0481 := by
  decide +kernel

private def index0483 : Formula × Formula := cutLeft [false,false,true,false,false] index0482

private def index0484 : Formula × Formula := cutRight [false,false,true,false,false] index0482

private theorem indexEq0483 : cutSame index0483 := by
  decide +kernel

private def index0485 : Formula × Formula := cutLeft [false,false] index0484

private def index0486 : Formula × Formula := cutRight [false,false] index0484

private theorem indexEq0485 : cutSame index0485 := by
  decide +kernel

private def index0487 : Formula × Formula := cutLeft [false,false] index0486

private def index0488 : Formula × Formula := cutRight [false,false] index0486

private theorem indexEq0487 : cutSame index0487 := by
  decide +kernel

private def index0489 : Formula × Formula := cutLeft [false,false] index0488

private def index0490 : Formula × Formula := cutRight [false,false] index0488

private def index0491 : Formula × Formula := cutLeft [true] index0489

private def index0492 : Formula × Formula := cutRight [true] index0489

private theorem indexEq0491 : cutSame index0491 := by
  decide +kernel

private def index0493 : Formula × Formula := cutLeft [true] index0492

private def index0494 : Formula × Formula := cutRight [true] index0492

private theorem indexEq0493 : cutSame index0493 := by
  decide +kernel

private def index0495 : Formula × Formula := cutLeft [true] index0494

private def index0496 : Formula × Formula := cutRight [true] index0494

private theorem indexEq0495 : cutSame index0495 := by
  decide +kernel

private def index0497 : Formula × Formula := cutLeft [true] index0496

private def index0498 : Formula × Formula := cutRight [true] index0496

private theorem indexEq0497 : cutSame index0497 := by
  decide +kernel

private def index0499 : Formula × Formula := cutLeft [false] index0498

private def index0500 : Formula × Formula := cutRight [false] index0498

private theorem indexEq0499 : cutSame index0499 := by
  decide +kernel

private def index0501 : Formula × Formula := cutLeft [false,false] index0500

private def index0502 : Formula × Formula := cutRight [false,false] index0500

private theorem indexEq0501 : cutSame index0501 := by
  decide +kernel

private def index0503 : Formula × Formula := cutLeft [false,false,true,false,false] index0502

private def index0504 : Formula × Formula := cutRight [false,false,true,false,false] index0502

private theorem indexEq0503 : cutSame index0503 := by
  decide +kernel

private def index0505 : Formula × Formula := cutLeft [false,false] index0504

private def index0506 : Formula × Formula := cutRight [false,false] index0504

private theorem indexEq0505 : cutSame index0505 := by
  decide +kernel

private def index0507 : Formula × Formula := cutLeft [false,false] index0506

private def index0508 : Formula × Formula := cutRight [false,false] index0506

private theorem indexEq0507 : cutSame index0507 := by
  decide +kernel

private def index0509 : Formula × Formula := cutLeft [false,false] index0508

private def index0510 : Formula × Formula := cutRight [false,false] index0508

private def index0511 : Formula × Formula := cutLeft [true] index0509

private def index0512 : Formula × Formula := cutRight [true] index0509

private theorem indexEq0511 : cutSame index0511 := by
  decide +kernel

private def index0513 : Formula × Formula := cutLeft [true] index0512

private def index0514 : Formula × Formula := cutRight [true] index0512

private theorem indexEq0513 : cutSame index0513 := by
  decide +kernel

private def index0515 : Formula × Formula := cutLeft [true] index0514

private def index0516 : Formula × Formula := cutRight [true] index0514

private theorem indexEq0515 : cutSame index0515 := by
  decide +kernel

private theorem indexEq0516 : cutSame index0516 := by
  decide +kernel

private theorem indexEq0514 : cutSame index0514 :=
  cutJoin [true] index0514 (by rfl) (by rfl) indexEq0515 indexEq0516

private theorem indexEq0512 : cutSame index0512 :=
  cutJoin [true] index0512 (by rfl) (by rfl) indexEq0513 indexEq0514

private theorem indexEq0509 : cutSame index0509 :=
  cutJoin [true] index0509 (by rfl) (by rfl) indexEq0511 indexEq0512

private theorem indexEq0510 : cutSame index0510 := by
  decide +kernel

private theorem indexEq0508 : cutSame index0508 :=
  cutJoin [false,false] index0508 (by rfl) (by rfl) indexEq0509 indexEq0510

private theorem indexEq0506 : cutSame index0506 :=
  cutJoin [false,false] index0506 (by rfl) (by rfl) indexEq0507 indexEq0508

private theorem indexEq0504 : cutSame index0504 :=
  cutJoin [false,false] index0504 (by rfl) (by rfl) indexEq0505 indexEq0506

private theorem indexEq0502 : cutSame index0502 :=
  cutJoin [false,false,true,false,false] index0502 (by rfl) (by rfl) indexEq0503 indexEq0504

private theorem indexEq0500 : cutSame index0500 :=
  cutJoin [false,false] index0500 (by rfl) (by rfl) indexEq0501 indexEq0502

private theorem indexEq0498 : cutSame index0498 :=
  cutJoin [false] index0498 (by rfl) (by rfl) indexEq0499 indexEq0500

private theorem indexEq0496 : cutSame index0496 :=
  cutJoin [true] index0496 (by rfl) (by rfl) indexEq0497 indexEq0498

private theorem indexEq0494 : cutSame index0494 :=
  cutJoin [true] index0494 (by rfl) (by rfl) indexEq0495 indexEq0496

private theorem indexEq0492 : cutSame index0492 :=
  cutJoin [true] index0492 (by rfl) (by rfl) indexEq0493 indexEq0494

private theorem indexEq0489 : cutSame index0489 :=
  cutJoin [true] index0489 (by rfl) (by rfl) indexEq0491 indexEq0492

private theorem indexEq0490 : cutSame index0490 := by
  decide +kernel

private theorem indexEq0488 : cutSame index0488 :=
  cutJoin [false,false] index0488 (by rfl) (by rfl) indexEq0489 indexEq0490

private theorem indexEq0486 : cutSame index0486 :=
  cutJoin [false,false] index0486 (by rfl) (by rfl) indexEq0487 indexEq0488

private theorem indexEq0484 : cutSame index0484 :=
  cutJoin [false,false] index0484 (by rfl) (by rfl) indexEq0485 indexEq0486

private theorem indexEq0482 : cutSame index0482 :=
  cutJoin [false,false,true,false,false] index0482 (by rfl) (by rfl) indexEq0483 indexEq0484

private theorem indexEq0480 : cutSame index0480 :=
  cutJoin [false,false] index0480 (by rfl) (by rfl) indexEq0481 indexEq0482

private theorem indexEq0478 : cutSame index0478 :=
  cutJoin [false,false] index0478 (by rfl) (by rfl) indexEq0479 indexEq0480

private theorem indexEq0476 : cutSame index0476 :=
  cutJoin [false,false] index0476 (by rfl) (by rfl) indexEq0477 indexEq0478

private theorem indexEq0473 : cutSame index0473 :=
  cutJoin [false,true,false,false,true,false,false] index0473 (by rfl) (by rfl) indexEq0475 indexEq0476

private def index0517 : Formula × Formula := cutLeft [false,false] index0474

private def index0518 : Formula × Formula := cutRight [false,false] index0474

private theorem indexEq0517 : cutSame index0517 := by
  decide +kernel

private def index0519 : Formula × Formula := cutLeft [false,false] index0518

private def index0520 : Formula × Formula := cutRight [false,false] index0518

private theorem indexEq0519 : cutSame index0519 := by
  decide +kernel

private def index0521 : Formula × Formula := cutLeft [false,false] index0520

private def index0522 : Formula × Formula := cutRight [false,false] index0520

private theorem indexEq0521 : cutSame index0521 := by
  decide +kernel

private def index0523 : Formula × Formula := cutLeft [false,false,true,false,false] index0522

private def index0524 : Formula × Formula := cutRight [false,false,true,false,false] index0522

private theorem indexEq0523 : cutSame index0523 := by
  decide +kernel

private def index0525 : Formula × Formula := cutLeft [false,false] index0524

private def index0526 : Formula × Formula := cutRight [false,false] index0524

private theorem indexEq0525 : cutSame index0525 := by
  decide +kernel

private def index0527 : Formula × Formula := cutLeft [false,false] index0526

private def index0528 : Formula × Formula := cutRight [false,false] index0526

private theorem indexEq0527 : cutSame index0527 := by
  decide +kernel

private def index0529 : Formula × Formula := cutLeft [false,false] index0528

private def index0530 : Formula × Formula := cutRight [false,false] index0528

private def index0531 : Formula × Formula := cutLeft [true] index0529

private def index0532 : Formula × Formula := cutRight [true] index0529

private theorem indexEq0531 : cutSame index0531 := by
  decide +kernel

private def index0533 : Formula × Formula := cutLeft [true] index0532

private def index0534 : Formula × Formula := cutRight [true] index0532

private theorem indexEq0533 : cutSame index0533 := by
  decide +kernel

private def index0535 : Formula × Formula := cutLeft [true] index0534

private def index0536 : Formula × Formula := cutRight [true] index0534

private theorem indexEq0535 : cutSame index0535 := by
  decide +kernel

private theorem indexEq0536 : cutSame index0536 := by
  decide +kernel

private theorem indexEq0534 : cutSame index0534 :=
  cutJoin [true] index0534 (by rfl) (by rfl) indexEq0535 indexEq0536

private theorem indexEq0532 : cutSame index0532 :=
  cutJoin [true] index0532 (by rfl) (by rfl) indexEq0533 indexEq0534

private theorem indexEq0529 : cutSame index0529 :=
  cutJoin [true] index0529 (by rfl) (by rfl) indexEq0531 indexEq0532

private theorem indexEq0530 : cutSame index0530 := by
  decide +kernel

private theorem indexEq0528 : cutSame index0528 :=
  cutJoin [false,false] index0528 (by rfl) (by rfl) indexEq0529 indexEq0530

private theorem indexEq0526 : cutSame index0526 :=
  cutJoin [false,false] index0526 (by rfl) (by rfl) indexEq0527 indexEq0528

private theorem indexEq0524 : cutSame index0524 :=
  cutJoin [false,false] index0524 (by rfl) (by rfl) indexEq0525 indexEq0526

private theorem indexEq0522 : cutSame index0522 :=
  cutJoin [false,false,true,false,false] index0522 (by rfl) (by rfl) indexEq0523 indexEq0524

private theorem indexEq0520 : cutSame index0520 :=
  cutJoin [false,false] index0520 (by rfl) (by rfl) indexEq0521 indexEq0522

private theorem indexEq0518 : cutSame index0518 :=
  cutJoin [false,false] index0518 (by rfl) (by rfl) indexEq0519 indexEq0520

private theorem indexEq0474 : cutSame index0474 :=
  cutJoin [false,false] index0474 (by rfl) (by rfl) indexEq0517 indexEq0518

private theorem indexEq0471 : cutSame index0471 :=
  cutJoin [false,true,false,false,true,false,false] index0471 (by rfl) (by rfl) indexEq0473 indexEq0474

private theorem indexEq0472 : cutSame index0472 := by
  decide +kernel

private theorem indexEq0470 : cutSame index0470 :=
  cutJoin [false,false] index0470 (by rfl) (by rfl) indexEq0471 indexEq0472

private theorem indexEq0467 : cutSame index0467 :=
  cutJoin [false,true,false,false,true,false,false] index0467 (by rfl) (by rfl) indexEq0469 indexEq0470

private def index0537 : Formula × Formula := cutLeft [false,false] index0468

private def index0538 : Formula × Formula := cutRight [false,false] index0468

private theorem indexEq0537 : cutSame index0537 := by
  decide +kernel

private def index0539 : Formula × Formula := cutLeft [false,false] index0538

private def index0540 : Formula × Formula := cutRight [false,false] index0538

private theorem indexEq0539 : cutSame index0539 := by
  decide +kernel

private def index0541 : Formula × Formula := cutLeft [false,false,true,false,false] index0540

private def index0542 : Formula × Formula := cutRight [false,false,true,false,false] index0540

private theorem indexEq0541 : cutSame index0541 := by
  decide +kernel

private def index0543 : Formula × Formula := cutLeft [false,false] index0542

private def index0544 : Formula × Formula := cutRight [false,false] index0542

private theorem indexEq0543 : cutSame index0543 := by
  decide +kernel

private def index0545 : Formula × Formula := cutLeft [false,false] index0544

private def index0546 : Formula × Formula := cutRight [false,false] index0544

private theorem indexEq0545 : cutSame index0545 := by
  decide +kernel

private def index0547 : Formula × Formula := cutLeft [false,false] index0546

private def index0548 : Formula × Formula := cutRight [false,false] index0546

private def index0549 : Formula × Formula := cutLeft [true] index0547

private def index0550 : Formula × Formula := cutRight [true] index0547

private theorem indexEq0549 : cutSame index0549 := by
  decide +kernel

private def index0551 : Formula × Formula := cutLeft [true] index0550

private def index0552 : Formula × Formula := cutRight [true] index0550

private theorem indexEq0551 : cutSame index0551 := by
  decide +kernel

private def index0553 : Formula × Formula := cutLeft [true] index0552

private def index0554 : Formula × Formula := cutRight [true] index0552

private theorem indexEq0553 : cutSame index0553 := by
  decide +kernel

private def index0555 : Formula × Formula := cutLeft [true] index0554

private def index0556 : Formula × Formula := cutRight [true] index0554

private theorem indexEq0555 : cutSame index0555 := by
  decide +kernel

private def index0557 : Formula × Formula := cutLeft [false] index0556

private def index0558 : Formula × Formula := cutRight [false] index0556

private theorem indexEq0557 : cutSame index0557 := by
  decide +kernel

private def index0559 : Formula × Formula := cutLeft [false,false] index0558

private def index0560 : Formula × Formula := cutRight [false,false] index0558

private theorem indexEq0559 : cutSame index0559 := by
  decide +kernel

private def index0561 : Formula × Formula := cutLeft [false,false,true,false,false] index0560

private def index0562 : Formula × Formula := cutRight [false,false,true,false,false] index0560

private theorem indexEq0561 : cutSame index0561 := by
  decide +kernel

private def index0563 : Formula × Formula := cutLeft [false,false] index0562

private def index0564 : Formula × Formula := cutRight [false,false] index0562

private theorem indexEq0563 : cutSame index0563 := by
  decide +kernel

private def index0565 : Formula × Formula := cutLeft [false,false] index0564

private def index0566 : Formula × Formula := cutRight [false,false] index0564

private theorem indexEq0565 : cutSame index0565 := by
  decide +kernel

private def index0567 : Formula × Formula := cutLeft [false,false] index0566

private def index0568 : Formula × Formula := cutRight [false,false] index0566

private def index0569 : Formula × Formula := cutLeft [true] index0567

private def index0570 : Formula × Formula := cutRight [true] index0567

private theorem indexEq0569 : cutSame index0569 := by
  decide +kernel

private def index0571 : Formula × Formula := cutLeft [true] index0570

private def index0572 : Formula × Formula := cutRight [true] index0570

private theorem indexEq0571 : cutSame index0571 := by
  decide +kernel

private def index0573 : Formula × Formula := cutLeft [true] index0572

private def index0574 : Formula × Formula := cutRight [true] index0572

private theorem indexEq0573 : cutSame index0573 := by
  decide +kernel

private theorem indexEq0574 : cutSame index0574 := by
  decide +kernel

private theorem indexEq0572 : cutSame index0572 :=
  cutJoin [true] index0572 (by rfl) (by rfl) indexEq0573 indexEq0574

private theorem indexEq0570 : cutSame index0570 :=
  cutJoin [true] index0570 (by rfl) (by rfl) indexEq0571 indexEq0572

private theorem indexEq0567 : cutSame index0567 :=
  cutJoin [true] index0567 (by rfl) (by rfl) indexEq0569 indexEq0570

private theorem indexEq0568 : cutSame index0568 := by
  decide +kernel

private theorem indexEq0566 : cutSame index0566 :=
  cutJoin [false,false] index0566 (by rfl) (by rfl) indexEq0567 indexEq0568

private theorem indexEq0564 : cutSame index0564 :=
  cutJoin [false,false] index0564 (by rfl) (by rfl) indexEq0565 indexEq0566

private theorem indexEq0562 : cutSame index0562 :=
  cutJoin [false,false] index0562 (by rfl) (by rfl) indexEq0563 indexEq0564

private theorem indexEq0560 : cutSame index0560 :=
  cutJoin [false,false,true,false,false] index0560 (by rfl) (by rfl) indexEq0561 indexEq0562

private theorem indexEq0558 : cutSame index0558 :=
  cutJoin [false,false] index0558 (by rfl) (by rfl) indexEq0559 indexEq0560

private theorem indexEq0556 : cutSame index0556 :=
  cutJoin [false] index0556 (by rfl) (by rfl) indexEq0557 indexEq0558

private theorem indexEq0554 : cutSame index0554 :=
  cutJoin [true] index0554 (by rfl) (by rfl) indexEq0555 indexEq0556

private theorem indexEq0552 : cutSame index0552 :=
  cutJoin [true] index0552 (by rfl) (by rfl) indexEq0553 indexEq0554

private theorem indexEq0550 : cutSame index0550 :=
  cutJoin [true] index0550 (by rfl) (by rfl) indexEq0551 indexEq0552

private theorem indexEq0547 : cutSame index0547 :=
  cutJoin [true] index0547 (by rfl) (by rfl) indexEq0549 indexEq0550

private theorem indexEq0548 : cutSame index0548 := by
  decide +kernel

private theorem indexEq0546 : cutSame index0546 :=
  cutJoin [false,false] index0546 (by rfl) (by rfl) indexEq0547 indexEq0548

private theorem indexEq0544 : cutSame index0544 :=
  cutJoin [false,false] index0544 (by rfl) (by rfl) indexEq0545 indexEq0546

private theorem indexEq0542 : cutSame index0542 :=
  cutJoin [false,false] index0542 (by rfl) (by rfl) indexEq0543 indexEq0544

private theorem indexEq0540 : cutSame index0540 :=
  cutJoin [false,false,true,false,false] index0540 (by rfl) (by rfl) indexEq0541 indexEq0542

private theorem indexEq0538 : cutSame index0538 :=
  cutJoin [false,false] index0538 (by rfl) (by rfl) indexEq0539 indexEq0540

private theorem indexEq0468 : cutSame index0468 :=
  cutJoin [false,false] index0468 (by rfl) (by rfl) indexEq0537 indexEq0538

private theorem indexEq0422 : cutSame index0422 :=
  cutJoin [false,false] index0422 (by rfl) (by rfl) indexEq0467 indexEq0468

private theorem indexEq0419 : cutSame index0419 :=
  cutJoin [false,true,false,false,true,false,false] index0419 (by rfl) (by rfl) indexEq0421 indexEq0422

private theorem indexEq0420 : cutSame index0420 := by
  decide +kernel

private theorem indexEq0418 : cutSame index0418 :=
  cutJoin [false,false] index0418 (by rfl) (by rfl) indexEq0419 indexEq0420

private theorem indexEq0415 : cutSame index0415 :=
  cutJoin [false,true,false,false,true,false,false] index0415 (by rfl) (by rfl) indexEq0417 indexEq0418

private def index0575 : Formula × Formula := cutLeft [false,false,true,false,false,true,false,false] index0416

private def index0576 : Formula × Formula := cutRight [false,false,true,false,false,true,false,false] index0416

private theorem indexEq0575 : cutSame index0575 := by
  decide +kernel

private def index0577 : Formula × Formula := cutLeft [false,false] index0576

private def index0578 : Formula × Formula := cutRight [false,false] index0576

private def index0579 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0577

private def index0580 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0577

private theorem indexEq0579 : cutSame index0579 := by
  decide +kernel

private def index0581 : Formula × Formula := cutLeft [false,false] index0580

private def index0582 : Formula × Formula := cutRight [false,false] index0580

private def index0583 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0581

private def index0584 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0581

private def index0585 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0583

private def index0586 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0583

private def index0587 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0585

private def index0588 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0585

private def index0589 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0587

private def index0590 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0587

private theorem indexEq0589 : cutSame index0589 := by
  decide +kernel

private def index0591 : Formula × Formula := cutLeft [false,false] index0590

private def index0592 : Formula × Formula := cutRight [false,false] index0590

private theorem indexEq0591 : cutSame index0591 := by
  decide +kernel

private def index0593 : Formula × Formula := cutLeft [false,false] index0592

private def index0594 : Formula × Formula := cutRight [false,false] index0592

private theorem indexEq0593 : cutSame index0593 := by
  decide +kernel

private def index0595 : Formula × Formula := cutLeft [false,false] index0594

private def index0596 : Formula × Formula := cutRight [false,false] index0594

private theorem indexEq0595 : cutSame index0595 := by
  decide +kernel

private def index0597 : Formula × Formula := cutLeft [false,false,true,false,false] index0596

private def index0598 : Formula × Formula := cutRight [false,false,true,false,false] index0596

private theorem indexEq0597 : cutSame index0597 := by
  decide +kernel

private def index0599 : Formula × Formula := cutLeft [false,false] index0598

private def index0600 : Formula × Formula := cutRight [false,false] index0598

private theorem indexEq0599 : cutSame index0599 := by
  decide +kernel

private def index0601 : Formula × Formula := cutLeft [false,false] index0600

private def index0602 : Formula × Formula := cutRight [false,false] index0600

private theorem indexEq0601 : cutSame index0601 := by
  decide +kernel

private def index0603 : Formula × Formula := cutLeft [false,false] index0602

private def index0604 : Formula × Formula := cutRight [false,false] index0602

private def index0605 : Formula × Formula := cutLeft [true] index0603

private def index0606 : Formula × Formula := cutRight [true] index0603

private theorem indexEq0605 : cutSame index0605 := by
  decide +kernel

private def index0607 : Formula × Formula := cutLeft [true] index0606

private def index0608 : Formula × Formula := cutRight [true] index0606

private theorem indexEq0607 : cutSame index0607 := by
  decide +kernel

private def index0609 : Formula × Formula := cutLeft [true] index0608

private def index0610 : Formula × Formula := cutRight [true] index0608

private theorem indexEq0609 : cutSame index0609 := by
  decide +kernel

private def index0611 : Formula × Formula := cutLeft [true] index0610

private def index0612 : Formula × Formula := cutRight [true] index0610

private theorem indexEq0611 : cutSame index0611 := by
  decide +kernel

private def index0613 : Formula × Formula := cutLeft [false] index0612

private def index0614 : Formula × Formula := cutRight [false] index0612

private theorem indexEq0613 : cutSame index0613 := by
  decide +kernel

private def index0615 : Formula × Formula := cutLeft [false,false] index0614

private def index0616 : Formula × Formula := cutRight [false,false] index0614

private theorem indexEq0615 : cutSame index0615 := by
  decide +kernel

private def index0617 : Formula × Formula := cutLeft [false,false,true,false,false] index0616

private def index0618 : Formula × Formula := cutRight [false,false,true,false,false] index0616

private theorem indexEq0617 : cutSame index0617 := by
  decide +kernel

private def index0619 : Formula × Formula := cutLeft [false,false] index0618

private def index0620 : Formula × Formula := cutRight [false,false] index0618

private theorem indexEq0619 : cutSame index0619 := by
  decide +kernel

private def index0621 : Formula × Formula := cutLeft [false,false] index0620

private def index0622 : Formula × Formula := cutRight [false,false] index0620

private theorem indexEq0621 : cutSame index0621 := by
  decide +kernel

private def index0623 : Formula × Formula := cutLeft [false,false] index0622

private def index0624 : Formula × Formula := cutRight [false,false] index0622

private def index0625 : Formula × Formula := cutLeft [true] index0623

private def index0626 : Formula × Formula := cutRight [true] index0623

private theorem indexEq0625 : cutSame index0625 := by
  decide +kernel

private def index0627 : Formula × Formula := cutLeft [true] index0626

private def index0628 : Formula × Formula := cutRight [true] index0626

private theorem indexEq0627 : cutSame index0627 := by
  decide +kernel

private def index0629 : Formula × Formula := cutLeft [true] index0628

private def index0630 : Formula × Formula := cutRight [true] index0628

private theorem indexEq0629 : cutSame index0629 := by
  decide +kernel

private theorem indexEq0630 : cutSame index0630 := by
  decide +kernel

private theorem indexEq0628 : cutSame index0628 :=
  cutJoin [true] index0628 (by rfl) (by rfl) indexEq0629 indexEq0630

private theorem indexEq0626 : cutSame index0626 :=
  cutJoin [true] index0626 (by rfl) (by rfl) indexEq0627 indexEq0628

private theorem indexEq0623 : cutSame index0623 :=
  cutJoin [true] index0623 (by rfl) (by rfl) indexEq0625 indexEq0626

private theorem indexEq0624 : cutSame index0624 := by
  decide +kernel

private theorem indexEq0622 : cutSame index0622 :=
  cutJoin [false,false] index0622 (by rfl) (by rfl) indexEq0623 indexEq0624

private theorem indexEq0620 : cutSame index0620 :=
  cutJoin [false,false] index0620 (by rfl) (by rfl) indexEq0621 indexEq0622

private theorem indexEq0618 : cutSame index0618 :=
  cutJoin [false,false] index0618 (by rfl) (by rfl) indexEq0619 indexEq0620

private theorem indexEq0616 : cutSame index0616 :=
  cutJoin [false,false,true,false,false] index0616 (by rfl) (by rfl) indexEq0617 indexEq0618

private theorem indexEq0614 : cutSame index0614 :=
  cutJoin [false,false] index0614 (by rfl) (by rfl) indexEq0615 indexEq0616

private theorem indexEq0612 : cutSame index0612 :=
  cutJoin [false] index0612 (by rfl) (by rfl) indexEq0613 indexEq0614

private theorem indexEq0610 : cutSame index0610 :=
  cutJoin [true] index0610 (by rfl) (by rfl) indexEq0611 indexEq0612

private theorem indexEq0608 : cutSame index0608 :=
  cutJoin [true] index0608 (by rfl) (by rfl) indexEq0609 indexEq0610

private theorem indexEq0606 : cutSame index0606 :=
  cutJoin [true] index0606 (by rfl) (by rfl) indexEq0607 indexEq0608

private theorem indexEq0603 : cutSame index0603 :=
  cutJoin [true] index0603 (by rfl) (by rfl) indexEq0605 indexEq0606

private theorem indexEq0604 : cutSame index0604 := by
  decide +kernel

private theorem indexEq0602 : cutSame index0602 :=
  cutJoin [false,false] index0602 (by rfl) (by rfl) indexEq0603 indexEq0604

private theorem indexEq0600 : cutSame index0600 :=
  cutJoin [false,false] index0600 (by rfl) (by rfl) indexEq0601 indexEq0602

private theorem indexEq0598 : cutSame index0598 :=
  cutJoin [false,false] index0598 (by rfl) (by rfl) indexEq0599 indexEq0600

private theorem indexEq0596 : cutSame index0596 :=
  cutJoin [false,false,true,false,false] index0596 (by rfl) (by rfl) indexEq0597 indexEq0598

private theorem indexEq0594 : cutSame index0594 :=
  cutJoin [false,false] index0594 (by rfl) (by rfl) indexEq0595 indexEq0596

private theorem indexEq0592 : cutSame index0592 :=
  cutJoin [false,false] index0592 (by rfl) (by rfl) indexEq0593 indexEq0594

private theorem indexEq0590 : cutSame index0590 :=
  cutJoin [false,false] index0590 (by rfl) (by rfl) indexEq0591 indexEq0592

private theorem indexEq0587 : cutSame index0587 :=
  cutJoin [false,true,false,false,true,false,false] index0587 (by rfl) (by rfl) indexEq0589 indexEq0590

private theorem indexEq0588 : cutSame index0588 := by
  decide +kernel

private theorem indexEq0585 : cutSame index0585 :=
  cutJoin [false,true,false,false,true,false,false] index0585 (by rfl) (by rfl) indexEq0587 indexEq0588

private def index0631 : Formula × Formula := cutLeft [false,false] index0586

private def index0632 : Formula × Formula := cutRight [false,false] index0586

private def index0633 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0631

private def index0634 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0631

private theorem indexEq0633 : cutSame index0633 := by
  decide +kernel

private def index0635 : Formula × Formula := cutLeft [false,false] index0634

private def index0636 : Formula × Formula := cutRight [false,false] index0634

private def index0637 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0635

private def index0638 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0635

private def index0639 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0637

private def index0640 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0637

private theorem indexEq0639 : cutSame index0639 := by
  decide +kernel

private def index0641 : Formula × Formula := cutLeft [false,false] index0640

private def index0642 : Formula × Formula := cutRight [false,false] index0640

private theorem indexEq0641 : cutSame index0641 := by
  decide +kernel

private def index0643 : Formula × Formula := cutLeft [false,false] index0642

private def index0644 : Formula × Formula := cutRight [false,false] index0642

private theorem indexEq0643 : cutSame index0643 := by
  decide +kernel

private def index0645 : Formula × Formula := cutLeft [false,false] index0644

private def index0646 : Formula × Formula := cutRight [false,false] index0644

private theorem indexEq0645 : cutSame index0645 := by
  decide +kernel

private def index0647 : Formula × Formula := cutLeft [false,false,true,false,false] index0646

private def index0648 : Formula × Formula := cutRight [false,false,true,false,false] index0646

private theorem indexEq0647 : cutSame index0647 := by
  decide +kernel

private def index0649 : Formula × Formula := cutLeft [false,false] index0648

private def index0650 : Formula × Formula := cutRight [false,false] index0648

private theorem indexEq0649 : cutSame index0649 := by
  decide +kernel

private def index0651 : Formula × Formula := cutLeft [false,false] index0650

private def index0652 : Formula × Formula := cutRight [false,false] index0650

private theorem indexEq0651 : cutSame index0651 := by
  decide +kernel

private def index0653 : Formula × Formula := cutLeft [false,false] index0652

private def index0654 : Formula × Formula := cutRight [false,false] index0652

private def index0655 : Formula × Formula := cutLeft [true] index0653

private def index0656 : Formula × Formula := cutRight [true] index0653

private theorem indexEq0655 : cutSame index0655 := by
  decide +kernel

private def index0657 : Formula × Formula := cutLeft [true] index0656

private def index0658 : Formula × Formula := cutRight [true] index0656

private theorem indexEq0657 : cutSame index0657 := by
  decide +kernel

private def index0659 : Formula × Formula := cutLeft [true] index0658

private def index0660 : Formula × Formula := cutRight [true] index0658

private theorem indexEq0659 : cutSame index0659 := by
  decide +kernel

private def index0661 : Formula × Formula := cutLeft [true] index0660

private def index0662 : Formula × Formula := cutRight [true] index0660

private theorem indexEq0661 : cutSame index0661 := by
  decide +kernel

private def index0663 : Formula × Formula := cutLeft [false] index0662

private def index0664 : Formula × Formula := cutRight [false] index0662

private theorem indexEq0663 : cutSame index0663 := by
  decide +kernel

private def index0665 : Formula × Formula := cutLeft [false,false] index0664

private def index0666 : Formula × Formula := cutRight [false,false] index0664

private theorem indexEq0665 : cutSame index0665 := by
  decide +kernel

private def index0667 : Formula × Formula := cutLeft [false,false,true,false,false] index0666

private def index0668 : Formula × Formula := cutRight [false,false,true,false,false] index0666

private theorem indexEq0667 : cutSame index0667 := by
  decide +kernel

private def index0669 : Formula × Formula := cutLeft [false,false] index0668

private def index0670 : Formula × Formula := cutRight [false,false] index0668

private theorem indexEq0669 : cutSame index0669 := by
  decide +kernel

private def index0671 : Formula × Formula := cutLeft [false,false] index0670

private def index0672 : Formula × Formula := cutRight [false,false] index0670

private theorem indexEq0671 : cutSame index0671 := by
  decide +kernel

private def index0673 : Formula × Formula := cutLeft [false,false] index0672

private def index0674 : Formula × Formula := cutRight [false,false] index0672

private def index0675 : Formula × Formula := cutLeft [true] index0673

private def index0676 : Formula × Formula := cutRight [true] index0673

private theorem indexEq0675 : cutSame index0675 := by
  decide +kernel

private def index0677 : Formula × Formula := cutLeft [true] index0676

private def index0678 : Formula × Formula := cutRight [true] index0676

private theorem indexEq0677 : cutSame index0677 := by
  decide +kernel

private def index0679 : Formula × Formula := cutLeft [true] index0678

private def index0680 : Formula × Formula := cutRight [true] index0678

private theorem indexEq0679 : cutSame index0679 := by
  decide +kernel

private theorem indexEq0680 : cutSame index0680 := by
  decide +kernel

private theorem indexEq0678 : cutSame index0678 :=
  cutJoin [true] index0678 (by rfl) (by rfl) indexEq0679 indexEq0680

private theorem indexEq0676 : cutSame index0676 :=
  cutJoin [true] index0676 (by rfl) (by rfl) indexEq0677 indexEq0678

private theorem indexEq0673 : cutSame index0673 :=
  cutJoin [true] index0673 (by rfl) (by rfl) indexEq0675 indexEq0676

private theorem indexEq0674 : cutSame index0674 := by
  decide +kernel

private theorem indexEq0672 : cutSame index0672 :=
  cutJoin [false,false] index0672 (by rfl) (by rfl) indexEq0673 indexEq0674

private theorem indexEq0670 : cutSame index0670 :=
  cutJoin [false,false] index0670 (by rfl) (by rfl) indexEq0671 indexEq0672

private theorem indexEq0668 : cutSame index0668 :=
  cutJoin [false,false] index0668 (by rfl) (by rfl) indexEq0669 indexEq0670

private theorem indexEq0666 : cutSame index0666 :=
  cutJoin [false,false,true,false,false] index0666 (by rfl) (by rfl) indexEq0667 indexEq0668

private theorem indexEq0664 : cutSame index0664 :=
  cutJoin [false,false] index0664 (by rfl) (by rfl) indexEq0665 indexEq0666

private theorem indexEq0662 : cutSame index0662 :=
  cutJoin [false] index0662 (by rfl) (by rfl) indexEq0663 indexEq0664

private theorem indexEq0660 : cutSame index0660 :=
  cutJoin [true] index0660 (by rfl) (by rfl) indexEq0661 indexEq0662

private theorem indexEq0658 : cutSame index0658 :=
  cutJoin [true] index0658 (by rfl) (by rfl) indexEq0659 indexEq0660

private theorem indexEq0656 : cutSame index0656 :=
  cutJoin [true] index0656 (by rfl) (by rfl) indexEq0657 indexEq0658

private theorem indexEq0653 : cutSame index0653 :=
  cutJoin [true] index0653 (by rfl) (by rfl) indexEq0655 indexEq0656

private theorem indexEq0654 : cutSame index0654 := by
  decide +kernel

private theorem indexEq0652 : cutSame index0652 :=
  cutJoin [false,false] index0652 (by rfl) (by rfl) indexEq0653 indexEq0654

private theorem indexEq0650 : cutSame index0650 :=
  cutJoin [false,false] index0650 (by rfl) (by rfl) indexEq0651 indexEq0652

private theorem indexEq0648 : cutSame index0648 :=
  cutJoin [false,false] index0648 (by rfl) (by rfl) indexEq0649 indexEq0650

private theorem indexEq0646 : cutSame index0646 :=
  cutJoin [false,false,true,false,false] index0646 (by rfl) (by rfl) indexEq0647 indexEq0648

private theorem indexEq0644 : cutSame index0644 :=
  cutJoin [false,false] index0644 (by rfl) (by rfl) indexEq0645 indexEq0646

private theorem indexEq0642 : cutSame index0642 :=
  cutJoin [false,false] index0642 (by rfl) (by rfl) indexEq0643 indexEq0644

private theorem indexEq0640 : cutSame index0640 :=
  cutJoin [false,false] index0640 (by rfl) (by rfl) indexEq0641 indexEq0642

private theorem indexEq0637 : cutSame index0637 :=
  cutJoin [false,true,false,false,true,false,false] index0637 (by rfl) (by rfl) indexEq0639 indexEq0640

private def index0681 : Formula × Formula := cutLeft [false,false] index0638

private def index0682 : Formula × Formula := cutRight [false,false] index0638

private theorem indexEq0681 : cutSame index0681 := by
  decide +kernel

private def index0683 : Formula × Formula := cutLeft [false,false] index0682

private def index0684 : Formula × Formula := cutRight [false,false] index0682

private theorem indexEq0683 : cutSame index0683 := by
  decide +kernel

private def index0685 : Formula × Formula := cutLeft [false,false] index0684

private def index0686 : Formula × Formula := cutRight [false,false] index0684

private theorem indexEq0685 : cutSame index0685 := by
  decide +kernel

private def index0687 : Formula × Formula := cutLeft [false,false,true,false,false] index0686

private def index0688 : Formula × Formula := cutRight [false,false,true,false,false] index0686

private theorem indexEq0687 : cutSame index0687 := by
  decide +kernel

private def index0689 : Formula × Formula := cutLeft [false,false] index0688

private def index0690 : Formula × Formula := cutRight [false,false] index0688

private theorem indexEq0689 : cutSame index0689 := by
  decide +kernel

private def index0691 : Formula × Formula := cutLeft [false,false] index0690

private def index0692 : Formula × Formula := cutRight [false,false] index0690

private theorem indexEq0691 : cutSame index0691 := by
  decide +kernel

private def index0693 : Formula × Formula := cutLeft [false,false] index0692

private def index0694 : Formula × Formula := cutRight [false,false] index0692

private def index0695 : Formula × Formula := cutLeft [true] index0693

private def index0696 : Formula × Formula := cutRight [true] index0693

private theorem indexEq0695 : cutSame index0695 := by
  decide +kernel

private def index0697 : Formula × Formula := cutLeft [true] index0696

private def index0698 : Formula × Formula := cutRight [true] index0696

private theorem indexEq0697 : cutSame index0697 := by
  decide +kernel

private def index0699 : Formula × Formula := cutLeft [true] index0698

private def index0700 : Formula × Formula := cutRight [true] index0698

private theorem indexEq0699 : cutSame index0699 := by
  decide +kernel

private theorem indexEq0700 : cutSame index0700 := by
  decide +kernel

private theorem indexEq0698 : cutSame index0698 :=
  cutJoin [true] index0698 (by rfl) (by rfl) indexEq0699 indexEq0700

private theorem indexEq0696 : cutSame index0696 :=
  cutJoin [true] index0696 (by rfl) (by rfl) indexEq0697 indexEq0698

private theorem indexEq0693 : cutSame index0693 :=
  cutJoin [true] index0693 (by rfl) (by rfl) indexEq0695 indexEq0696

private theorem indexEq0694 : cutSame index0694 := by
  decide +kernel

private theorem indexEq0692 : cutSame index0692 :=
  cutJoin [false,false] index0692 (by rfl) (by rfl) indexEq0693 indexEq0694

private theorem indexEq0690 : cutSame index0690 :=
  cutJoin [false,false] index0690 (by rfl) (by rfl) indexEq0691 indexEq0692

private theorem indexEq0688 : cutSame index0688 :=
  cutJoin [false,false] index0688 (by rfl) (by rfl) indexEq0689 indexEq0690

private theorem indexEq0686 : cutSame index0686 :=
  cutJoin [false,false,true,false,false] index0686 (by rfl) (by rfl) indexEq0687 indexEq0688

private theorem indexEq0684 : cutSame index0684 :=
  cutJoin [false,false] index0684 (by rfl) (by rfl) indexEq0685 indexEq0686

private theorem indexEq0682 : cutSame index0682 :=
  cutJoin [false,false] index0682 (by rfl) (by rfl) indexEq0683 indexEq0684

private theorem indexEq0638 : cutSame index0638 :=
  cutJoin [false,false] index0638 (by rfl) (by rfl) indexEq0681 indexEq0682

private theorem indexEq0635 : cutSame index0635 :=
  cutJoin [false,true,false,false,true,false,false] index0635 (by rfl) (by rfl) indexEq0637 indexEq0638

private theorem indexEq0636 : cutSame index0636 := by
  decide +kernel

private theorem indexEq0634 : cutSame index0634 :=
  cutJoin [false,false] index0634 (by rfl) (by rfl) indexEq0635 indexEq0636

private theorem indexEq0631 : cutSame index0631 :=
  cutJoin [false,true,false,false,true,false,false] index0631 (by rfl) (by rfl) indexEq0633 indexEq0634

private def index0701 : Formula × Formula := cutLeft [false,false] index0632

private def index0702 : Formula × Formula := cutRight [false,false] index0632

private theorem indexEq0701 : cutSame index0701 := by
  decide +kernel

private def index0703 : Formula × Formula := cutLeft [false,false] index0702

private def index0704 : Formula × Formula := cutRight [false,false] index0702

private theorem indexEq0703 : cutSame index0703 := by
  decide +kernel

private def index0705 : Formula × Formula := cutLeft [false,false,true,false,false] index0704

private def index0706 : Formula × Formula := cutRight [false,false,true,false,false] index0704

private theorem indexEq0705 : cutSame index0705 := by
  decide +kernel

private def index0707 : Formula × Formula := cutLeft [false,false] index0706

private def index0708 : Formula × Formula := cutRight [false,false] index0706

private theorem indexEq0707 : cutSame index0707 := by
  decide +kernel

private def index0709 : Formula × Formula := cutLeft [false,false] index0708

private def index0710 : Formula × Formula := cutRight [false,false] index0708

private theorem indexEq0709 : cutSame index0709 := by
  decide +kernel

private def index0711 : Formula × Formula := cutLeft [false,false] index0710

private def index0712 : Formula × Formula := cutRight [false,false] index0710

private def index0713 : Formula × Formula := cutLeft [true] index0711

private def index0714 : Formula × Formula := cutRight [true] index0711

private theorem indexEq0713 : cutSame index0713 := by
  decide +kernel

private def index0715 : Formula × Formula := cutLeft [true] index0714

private def index0716 : Formula × Formula := cutRight [true] index0714

private theorem indexEq0715 : cutSame index0715 := by
  decide +kernel

private def index0717 : Formula × Formula := cutLeft [true] index0716

private def index0718 : Formula × Formula := cutRight [true] index0716

private theorem indexEq0717 : cutSame index0717 := by
  decide +kernel

private def index0719 : Formula × Formula := cutLeft [true] index0718

private def index0720 : Formula × Formula := cutRight [true] index0718

private theorem indexEq0719 : cutSame index0719 := by
  decide +kernel

private def index0721 : Formula × Formula := cutLeft [false] index0720

private def index0722 : Formula × Formula := cutRight [false] index0720

private theorem indexEq0721 : cutSame index0721 := by
  decide +kernel

private def index0723 : Formula × Formula := cutLeft [false,false] index0722

private def index0724 : Formula × Formula := cutRight [false,false] index0722

private theorem indexEq0723 : cutSame index0723 := by
  decide +kernel

private def index0725 : Formula × Formula := cutLeft [false,false,true,false,false] index0724

private def index0726 : Formula × Formula := cutRight [false,false,true,false,false] index0724

private theorem indexEq0725 : cutSame index0725 := by
  decide +kernel

private def index0727 : Formula × Formula := cutLeft [false,false] index0726

private def index0728 : Formula × Formula := cutRight [false,false] index0726

private theorem indexEq0727 : cutSame index0727 := by
  decide +kernel

private def index0729 : Formula × Formula := cutLeft [false,false] index0728

private def index0730 : Formula × Formula := cutRight [false,false] index0728

private theorem indexEq0729 : cutSame index0729 := by
  decide +kernel

private def index0731 : Formula × Formula := cutLeft [false,false] index0730

private def index0732 : Formula × Formula := cutRight [false,false] index0730

private def index0733 : Formula × Formula := cutLeft [true] index0731

private def index0734 : Formula × Formula := cutRight [true] index0731

private theorem indexEq0733 : cutSame index0733 := by
  decide +kernel

private def index0735 : Formula × Formula := cutLeft [true] index0734

private def index0736 : Formula × Formula := cutRight [true] index0734

private theorem indexEq0735 : cutSame index0735 := by
  decide +kernel

private def index0737 : Formula × Formula := cutLeft [true] index0736

private def index0738 : Formula × Formula := cutRight [true] index0736

private theorem indexEq0737 : cutSame index0737 := by
  decide +kernel

private theorem indexEq0738 : cutSame index0738 := by
  decide +kernel

private theorem indexEq0736 : cutSame index0736 :=
  cutJoin [true] index0736 (by rfl) (by rfl) indexEq0737 indexEq0738

private theorem indexEq0734 : cutSame index0734 :=
  cutJoin [true] index0734 (by rfl) (by rfl) indexEq0735 indexEq0736

private theorem indexEq0731 : cutSame index0731 :=
  cutJoin [true] index0731 (by rfl) (by rfl) indexEq0733 indexEq0734

private theorem indexEq0732 : cutSame index0732 := by
  decide +kernel

private theorem indexEq0730 : cutSame index0730 :=
  cutJoin [false,false] index0730 (by rfl) (by rfl) indexEq0731 indexEq0732

private theorem indexEq0728 : cutSame index0728 :=
  cutJoin [false,false] index0728 (by rfl) (by rfl) indexEq0729 indexEq0730

private theorem indexEq0726 : cutSame index0726 :=
  cutJoin [false,false] index0726 (by rfl) (by rfl) indexEq0727 indexEq0728

private theorem indexEq0724 : cutSame index0724 :=
  cutJoin [false,false,true,false,false] index0724 (by rfl) (by rfl) indexEq0725 indexEq0726

private theorem indexEq0722 : cutSame index0722 :=
  cutJoin [false,false] index0722 (by rfl) (by rfl) indexEq0723 indexEq0724

private theorem indexEq0720 : cutSame index0720 :=
  cutJoin [false] index0720 (by rfl) (by rfl) indexEq0721 indexEq0722

private theorem indexEq0718 : cutSame index0718 :=
  cutJoin [true] index0718 (by rfl) (by rfl) indexEq0719 indexEq0720

private theorem indexEq0716 : cutSame index0716 :=
  cutJoin [true] index0716 (by rfl) (by rfl) indexEq0717 indexEq0718

private theorem indexEq0714 : cutSame index0714 :=
  cutJoin [true] index0714 (by rfl) (by rfl) indexEq0715 indexEq0716

private theorem indexEq0711 : cutSame index0711 :=
  cutJoin [true] index0711 (by rfl) (by rfl) indexEq0713 indexEq0714

private theorem indexEq0712 : cutSame index0712 := by
  decide +kernel

private theorem indexEq0710 : cutSame index0710 :=
  cutJoin [false,false] index0710 (by rfl) (by rfl) indexEq0711 indexEq0712

private theorem indexEq0708 : cutSame index0708 :=
  cutJoin [false,false] index0708 (by rfl) (by rfl) indexEq0709 indexEq0710

private theorem indexEq0706 : cutSame index0706 :=
  cutJoin [false,false] index0706 (by rfl) (by rfl) indexEq0707 indexEq0708

private theorem indexEq0704 : cutSame index0704 :=
  cutJoin [false,false,true,false,false] index0704 (by rfl) (by rfl) indexEq0705 indexEq0706

private theorem indexEq0702 : cutSame index0702 :=
  cutJoin [false,false] index0702 (by rfl) (by rfl) indexEq0703 indexEq0704

private theorem indexEq0632 : cutSame index0632 :=
  cutJoin [false,false] index0632 (by rfl) (by rfl) indexEq0701 indexEq0702

private theorem indexEq0586 : cutSame index0586 :=
  cutJoin [false,false] index0586 (by rfl) (by rfl) indexEq0631 indexEq0632

private theorem indexEq0583 : cutSame index0583 :=
  cutJoin [false,true,false,false,true,false,false] index0583 (by rfl) (by rfl) indexEq0585 indexEq0586

private def index0739 : Formula × Formula := cutLeft [false,false] index0584

private def index0740 : Formula × Formula := cutRight [false,false] index0584

private def index0741 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0739

private def index0742 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0739

private theorem indexEq0741 : cutSame index0741 := by
  decide +kernel

private def index0743 : Formula × Formula := cutLeft [false,false] index0742

private def index0744 : Formula × Formula := cutRight [false,false] index0742

private def index0745 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0743

private def index0746 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0743

private def index0747 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0745

private def index0748 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0745

private def index0749 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0747

private def index0750 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0747

private theorem indexEq0749 : cutSame index0749 := by
  decide +kernel

private def index0751 : Formula × Formula := cutLeft [false,false] index0750

private def index0752 : Formula × Formula := cutRight [false,false] index0750

private theorem indexEq0751 : cutSame index0751 := by
  decide +kernel

private def index0753 : Formula × Formula := cutLeft [false,false] index0752

private def index0754 : Formula × Formula := cutRight [false,false] index0752

private theorem indexEq0753 : cutSame index0753 := by
  decide +kernel

private def index0755 : Formula × Formula := cutLeft [false,false] index0754

private def index0756 : Formula × Formula := cutRight [false,false] index0754

private theorem indexEq0755 : cutSame index0755 := by
  decide +kernel

private def index0757 : Formula × Formula := cutLeft [false,false,true,false,false] index0756

private def index0758 : Formula × Formula := cutRight [false,false,true,false,false] index0756

private theorem indexEq0757 : cutSame index0757 := by
  decide +kernel

private def index0759 : Formula × Formula := cutLeft [false,false] index0758

private def index0760 : Formula × Formula := cutRight [false,false] index0758

private theorem indexEq0759 : cutSame index0759 := by
  decide +kernel

private def index0761 : Formula × Formula := cutLeft [false,false] index0760

private def index0762 : Formula × Formula := cutRight [false,false] index0760

private theorem indexEq0761 : cutSame index0761 := by
  decide +kernel

private def index0763 : Formula × Formula := cutLeft [false,false] index0762

private def index0764 : Formula × Formula := cutRight [false,false] index0762

private def index0765 : Formula × Formula := cutLeft [true] index0763

private def index0766 : Formula × Formula := cutRight [true] index0763

private theorem indexEq0765 : cutSame index0765 := by
  decide +kernel

private def index0767 : Formula × Formula := cutLeft [true] index0766

private def index0768 : Formula × Formula := cutRight [true] index0766

private theorem indexEq0767 : cutSame index0767 := by
  decide +kernel

private def index0769 : Formula × Formula := cutLeft [true] index0768

private def index0770 : Formula × Formula := cutRight [true] index0768

private theorem indexEq0769 : cutSame index0769 := by
  decide +kernel

private def index0771 : Formula × Formula := cutLeft [true] index0770

private def index0772 : Formula × Formula := cutRight [true] index0770

private theorem indexEq0771 : cutSame index0771 := by
  decide +kernel

private def index0773 : Formula × Formula := cutLeft [false] index0772

private def index0774 : Formula × Formula := cutRight [false] index0772

private theorem indexEq0773 : cutSame index0773 := by
  decide +kernel

private def index0775 : Formula × Formula := cutLeft [false,false] index0774

private def index0776 : Formula × Formula := cutRight [false,false] index0774

private theorem indexEq0775 : cutSame index0775 := by
  decide +kernel

private def index0777 : Formula × Formula := cutLeft [false,false,true,false,false] index0776

private def index0778 : Formula × Formula := cutRight [false,false,true,false,false] index0776

private theorem indexEq0777 : cutSame index0777 := by
  decide +kernel

private def index0779 : Formula × Formula := cutLeft [false,false] index0778

private def index0780 : Formula × Formula := cutRight [false,false] index0778

private theorem indexEq0779 : cutSame index0779 := by
  decide +kernel

private def index0781 : Formula × Formula := cutLeft [false,false] index0780

private def index0782 : Formula × Formula := cutRight [false,false] index0780

private theorem indexEq0781 : cutSame index0781 := by
  decide +kernel

private def index0783 : Formula × Formula := cutLeft [false,false] index0782

private def index0784 : Formula × Formula := cutRight [false,false] index0782

private def index0785 : Formula × Formula := cutLeft [true] index0783

private def index0786 : Formula × Formula := cutRight [true] index0783

private theorem indexEq0785 : cutSame index0785 := by
  decide +kernel

private def index0787 : Formula × Formula := cutLeft [true] index0786

private def index0788 : Formula × Formula := cutRight [true] index0786

private theorem indexEq0787 : cutSame index0787 := by
  decide +kernel

private def index0789 : Formula × Formula := cutLeft [true] index0788

private def index0790 : Formula × Formula := cutRight [true] index0788

private theorem indexEq0789 : cutSame index0789 := by
  decide +kernel

private theorem indexEq0790 : cutSame index0790 := by
  decide +kernel

private theorem indexEq0788 : cutSame index0788 :=
  cutJoin [true] index0788 (by rfl) (by rfl) indexEq0789 indexEq0790

private theorem indexEq0786 : cutSame index0786 :=
  cutJoin [true] index0786 (by rfl) (by rfl) indexEq0787 indexEq0788

private theorem indexEq0783 : cutSame index0783 :=
  cutJoin [true] index0783 (by rfl) (by rfl) indexEq0785 indexEq0786

private theorem indexEq0784 : cutSame index0784 := by
  decide +kernel

private theorem indexEq0782 : cutSame index0782 :=
  cutJoin [false,false] index0782 (by rfl) (by rfl) indexEq0783 indexEq0784

private theorem indexEq0780 : cutSame index0780 :=
  cutJoin [false,false] index0780 (by rfl) (by rfl) indexEq0781 indexEq0782

private theorem indexEq0778 : cutSame index0778 :=
  cutJoin [false,false] index0778 (by rfl) (by rfl) indexEq0779 indexEq0780

private theorem indexEq0776 : cutSame index0776 :=
  cutJoin [false,false,true,false,false] index0776 (by rfl) (by rfl) indexEq0777 indexEq0778

private theorem indexEq0774 : cutSame index0774 :=
  cutJoin [false,false] index0774 (by rfl) (by rfl) indexEq0775 indexEq0776

private theorem indexEq0772 : cutSame index0772 :=
  cutJoin [false] index0772 (by rfl) (by rfl) indexEq0773 indexEq0774

private theorem indexEq0770 : cutSame index0770 :=
  cutJoin [true] index0770 (by rfl) (by rfl) indexEq0771 indexEq0772

private theorem indexEq0768 : cutSame index0768 :=
  cutJoin [true] index0768 (by rfl) (by rfl) indexEq0769 indexEq0770

private theorem indexEq0766 : cutSame index0766 :=
  cutJoin [true] index0766 (by rfl) (by rfl) indexEq0767 indexEq0768

private theorem indexEq0763 : cutSame index0763 :=
  cutJoin [true] index0763 (by rfl) (by rfl) indexEq0765 indexEq0766

private theorem indexEq0764 : cutSame index0764 := by
  decide +kernel

private theorem indexEq0762 : cutSame index0762 :=
  cutJoin [false,false] index0762 (by rfl) (by rfl) indexEq0763 indexEq0764

private theorem indexEq0760 : cutSame index0760 :=
  cutJoin [false,false] index0760 (by rfl) (by rfl) indexEq0761 indexEq0762

private theorem indexEq0758 : cutSame index0758 :=
  cutJoin [false,false] index0758 (by rfl) (by rfl) indexEq0759 indexEq0760

private theorem indexEq0756 : cutSame index0756 :=
  cutJoin [false,false,true,false,false] index0756 (by rfl) (by rfl) indexEq0757 indexEq0758

private theorem indexEq0754 : cutSame index0754 :=
  cutJoin [false,false] index0754 (by rfl) (by rfl) indexEq0755 indexEq0756

private theorem indexEq0752 : cutSame index0752 :=
  cutJoin [false,false] index0752 (by rfl) (by rfl) indexEq0753 indexEq0754

private theorem indexEq0750 : cutSame index0750 :=
  cutJoin [false,false] index0750 (by rfl) (by rfl) indexEq0751 indexEq0752

private theorem indexEq0747 : cutSame index0747 :=
  cutJoin [false,true,false,false,true,false,false] index0747 (by rfl) (by rfl) indexEq0749 indexEq0750

private theorem indexEq0748 : cutSame index0748 := by
  decide +kernel

private theorem indexEq0745 : cutSame index0745 :=
  cutJoin [false,true,false,false,true,false,false] index0745 (by rfl) (by rfl) indexEq0747 indexEq0748

private def index0791 : Formula × Formula := cutLeft [false,false] index0746

private def index0792 : Formula × Formula := cutRight [false,false] index0746

private theorem indexEq0791 : cutSame index0791 := by
  decide +kernel

private def index0793 : Formula × Formula := cutLeft [false,false] index0792

private def index0794 : Formula × Formula := cutRight [false,false] index0792

private theorem indexEq0793 : cutSame index0793 := by
  decide +kernel

private def index0795 : Formula × Formula := cutLeft [false,false] index0794

private def index0796 : Formula × Formula := cutRight [false,false] index0794

private theorem indexEq0795 : cutSame index0795 := by
  decide +kernel

private def index0797 : Formula × Formula := cutLeft [false,false,true,false,false] index0796

private def index0798 : Formula × Formula := cutRight [false,false,true,false,false] index0796

private theorem indexEq0797 : cutSame index0797 := by
  decide +kernel

private def index0799 : Formula × Formula := cutLeft [false,false] index0798

private def index0800 : Formula × Formula := cutRight [false,false] index0798

private theorem indexEq0799 : cutSame index0799 := by
  decide +kernel

private def index0801 : Formula × Formula := cutLeft [false,false] index0800

private def index0802 : Formula × Formula := cutRight [false,false] index0800

private theorem indexEq0801 : cutSame index0801 := by
  decide +kernel

private def index0803 : Formula × Formula := cutLeft [false,false] index0802

private def index0804 : Formula × Formula := cutRight [false,false] index0802

private def index0805 : Formula × Formula := cutLeft [true] index0803

private def index0806 : Formula × Formula := cutRight [true] index0803

private theorem indexEq0805 : cutSame index0805 := by
  decide +kernel

private def index0807 : Formula × Formula := cutLeft [true] index0806

private def index0808 : Formula × Formula := cutRight [true] index0806

private theorem indexEq0807 : cutSame index0807 := by
  decide +kernel

private def index0809 : Formula × Formula := cutLeft [true] index0808

private def index0810 : Formula × Formula := cutRight [true] index0808

private theorem indexEq0809 : cutSame index0809 := by
  decide +kernel

private theorem indexEq0810 : cutSame index0810 := by
  decide +kernel

private theorem indexEq0808 : cutSame index0808 :=
  cutJoin [true] index0808 (by rfl) (by rfl) indexEq0809 indexEq0810

private theorem indexEq0806 : cutSame index0806 :=
  cutJoin [true] index0806 (by rfl) (by rfl) indexEq0807 indexEq0808

private theorem indexEq0803 : cutSame index0803 :=
  cutJoin [true] index0803 (by rfl) (by rfl) indexEq0805 indexEq0806

private theorem indexEq0804 : cutSame index0804 := by
  decide +kernel

private theorem indexEq0802 : cutSame index0802 :=
  cutJoin [false,false] index0802 (by rfl) (by rfl) indexEq0803 indexEq0804

private theorem indexEq0800 : cutSame index0800 :=
  cutJoin [false,false] index0800 (by rfl) (by rfl) indexEq0801 indexEq0802

private theorem indexEq0798 : cutSame index0798 :=
  cutJoin [false,false] index0798 (by rfl) (by rfl) indexEq0799 indexEq0800

private theorem indexEq0796 : cutSame index0796 :=
  cutJoin [false,false,true,false,false] index0796 (by rfl) (by rfl) indexEq0797 indexEq0798

private theorem indexEq0794 : cutSame index0794 :=
  cutJoin [false,false] index0794 (by rfl) (by rfl) indexEq0795 indexEq0796

private theorem indexEq0792 : cutSame index0792 :=
  cutJoin [false,false] index0792 (by rfl) (by rfl) indexEq0793 indexEq0794

private theorem indexEq0746 : cutSame index0746 :=
  cutJoin [false,false] index0746 (by rfl) (by rfl) indexEq0791 indexEq0792

private theorem indexEq0743 : cutSame index0743 :=
  cutJoin [false,true,false,false,true,false,false] index0743 (by rfl) (by rfl) indexEq0745 indexEq0746

private theorem indexEq0744 : cutSame index0744 := by
  decide +kernel

private theorem indexEq0742 : cutSame index0742 :=
  cutJoin [false,false] index0742 (by rfl) (by rfl) indexEq0743 indexEq0744

private theorem indexEq0739 : cutSame index0739 :=
  cutJoin [false,true,false,false,true,false,false] index0739 (by rfl) (by rfl) indexEq0741 indexEq0742

private def index0811 : Formula × Formula := cutLeft [false,false] index0740

private def index0812 : Formula × Formula := cutRight [false,false] index0740

private theorem indexEq0811 : cutSame index0811 := by
  decide +kernel

private def index0813 : Formula × Formula := cutLeft [false,false] index0812

private def index0814 : Formula × Formula := cutRight [false,false] index0812

private theorem indexEq0813 : cutSame index0813 := by
  decide +kernel

private def index0815 : Formula × Formula := cutLeft [false,false,true,false,false] index0814

private def index0816 : Formula × Formula := cutRight [false,false,true,false,false] index0814

private theorem indexEq0815 : cutSame index0815 := by
  decide +kernel

private def index0817 : Formula × Formula := cutLeft [false,false] index0816

private def index0818 : Formula × Formula := cutRight [false,false] index0816

private theorem indexEq0817 : cutSame index0817 := by
  decide +kernel

private def index0819 : Formula × Formula := cutLeft [false,false] index0818

private def index0820 : Formula × Formula := cutRight [false,false] index0818

private theorem indexEq0819 : cutSame index0819 := by
  decide +kernel

private def index0821 : Formula × Formula := cutLeft [false,false] index0820

private def index0822 : Formula × Formula := cutRight [false,false] index0820

private def index0823 : Formula × Formula := cutLeft [true] index0821

private def index0824 : Formula × Formula := cutRight [true] index0821

private theorem indexEq0823 : cutSame index0823 := by
  decide +kernel

private def index0825 : Formula × Formula := cutLeft [true] index0824

private def index0826 : Formula × Formula := cutRight [true] index0824

private theorem indexEq0825 : cutSame index0825 := by
  decide +kernel

private def index0827 : Formula × Formula := cutLeft [true] index0826

private def index0828 : Formula × Formula := cutRight [true] index0826

private theorem indexEq0827 : cutSame index0827 := by
  decide +kernel

private theorem indexEq0828 : cutSame index0828 := by
  decide +kernel

private theorem indexEq0826 : cutSame index0826 :=
  cutJoin [true] index0826 (by rfl) (by rfl) indexEq0827 indexEq0828

private theorem indexEq0824 : cutSame index0824 :=
  cutJoin [true] index0824 (by rfl) (by rfl) indexEq0825 indexEq0826

private theorem indexEq0821 : cutSame index0821 :=
  cutJoin [true] index0821 (by rfl) (by rfl) indexEq0823 indexEq0824

private theorem indexEq0822 : cutSame index0822 := by
  decide +kernel

private theorem indexEq0820 : cutSame index0820 :=
  cutJoin [false,false] index0820 (by rfl) (by rfl) indexEq0821 indexEq0822

private theorem indexEq0818 : cutSame index0818 :=
  cutJoin [false,false] index0818 (by rfl) (by rfl) indexEq0819 indexEq0820

private theorem indexEq0816 : cutSame index0816 :=
  cutJoin [false,false] index0816 (by rfl) (by rfl) indexEq0817 indexEq0818

private theorem indexEq0814 : cutSame index0814 :=
  cutJoin [false,false,true,false,false] index0814 (by rfl) (by rfl) indexEq0815 indexEq0816

private theorem indexEq0812 : cutSame index0812 :=
  cutJoin [false,false] index0812 (by rfl) (by rfl) indexEq0813 indexEq0814

private theorem indexEq0740 : cutSame index0740 :=
  cutJoin [false,false] index0740 (by rfl) (by rfl) indexEq0811 indexEq0812

private theorem indexEq0584 : cutSame index0584 :=
  cutJoin [false,false] index0584 (by rfl) (by rfl) indexEq0739 indexEq0740

private theorem indexEq0581 : cutSame index0581 :=
  cutJoin [false,true,false,false,true,false,false] index0581 (by rfl) (by rfl) indexEq0583 indexEq0584

private theorem indexEq0582 : cutSame index0582 := by
  decide +kernel

private theorem indexEq0580 : cutSame index0580 :=
  cutJoin [false,false] index0580 (by rfl) (by rfl) indexEq0581 indexEq0582

private theorem indexEq0577 : cutSame index0577 :=
  cutJoin [false,true,false,false,true,false,false] index0577 (by rfl) (by rfl) indexEq0579 indexEq0580

private theorem indexEq0578 : cutSame index0578 := by
  decide +kernel

private theorem indexEq0576 : cutSame index0576 :=
  cutJoin [false,false] index0576 (by rfl) (by rfl) indexEq0577 indexEq0578

private theorem indexEq0416 : cutSame index0416 :=
  cutJoin [false,false,true,false,false,true,false,false] index0416 (by rfl) (by rfl) indexEq0575 indexEq0576

private theorem indexEq0414 : cutSame index0414 :=
  cutJoin [false,false] index0414 (by rfl) (by rfl) indexEq0415 indexEq0416

private theorem indexEq0412 : cutSame index0412 :=
  cutJoin [false,false,true] index0412 (by rfl) (by rfl) indexEq0413 indexEq0414

private theorem indexEq0410 : cutSame index0410 :=
  cutJoin [false,false] index0410 (by rfl) (by rfl) indexEq0411 indexEq0412

private theorem indexEq0360 : cutSame index0360 :=
  cutJoin [false,false,true] index0360 (by rfl) (by rfl) indexEq0409 indexEq0410

private theorem indexEq0312 : cutSame index0312 :=
  cutJoin [false,false] index0312 (by rfl) (by rfl) indexEq0359 indexEq0360

private theorem indexEq0310 : cutSame index0310 :=
  cutJoin [false,false] index0310 (by rfl) (by rfl) indexEq0311 indexEq0312

private theorem indexEq0262 : cutSame index0262 :=
  cutJoin [false,true] index0262 (by rfl) (by rfl) indexEq0309 indexEq0310

private theorem indexEq0260 : cutSame index0260 :=
  cutJoin [] index0260 (by rfl) (by rfl) indexEq0261 indexEq0262

private theorem indexEq0212 : cutSame index0212 :=
  cutJoin [true] index0212 (by rfl) (by rfl) indexEq0259 indexEq0260

private theorem indexEq0210 : cutSame index0210 :=
  cutJoin [] index0210 (by rfl) (by rfl) indexEq0211 indexEq0212

private theorem indexEq0207 : cutSame index0207 :=
  cutJoin [true] index0207 (by rfl) (by rfl) indexEq0209 indexEq0210

private def index0829 : Formula × Formula := cutLeft [false,false] index0208

private def index0830 : Formula × Formula := cutRight [false,false] index0208

private def index0831 : Formula × Formula := cutLeft [true] index0829

private def index0832 : Formula × Formula := cutRight [true] index0829

private theorem indexEq0831 : cutSame index0831 := by
  decide +kernel

private def index0833 : Formula × Formula := cutLeft [] index0832

private def index0834 : Formula × Formula := cutRight [] index0832

private def index0835 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0833

private def index0836 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0833

private theorem indexEq0835 : cutSame index0835 := by
  decide +kernel

private def index0837 : Formula × Formula := cutLeft [false,false] index0836

private def index0838 : Formula × Formula := cutRight [false,false] index0836

private def index0839 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0837

private def index0840 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0837

private theorem indexEq0839 : cutSame index0839 := by
  decide +kernel

private def index0841 : Formula × Formula := cutLeft [false,false] index0840

private def index0842 : Formula × Formula := cutRight [false,false] index0840

private theorem indexEq0841 : cutSame index0841 := by
  decide +kernel

private def index0843 : Formula × Formula := cutLeft [false,false] index0842

private def index0844 : Formula × Formula := cutRight [false,false] index0842

private theorem indexEq0843 : cutSame index0843 := by
  decide +kernel

private def index0845 : Formula × Formula := cutLeft [false,false] index0844

private def index0846 : Formula × Formula := cutRight [false,false] index0844

private theorem indexEq0845 : cutSame index0845 := by
  decide +kernel

private def index0847 : Formula × Formula := cutLeft [false,false,true,false,false] index0846

private def index0848 : Formula × Formula := cutRight [false,false,true,false,false] index0846

private theorem indexEq0847 : cutSame index0847 := by
  decide +kernel

private def index0849 : Formula × Formula := cutLeft [false,false] index0848

private def index0850 : Formula × Formula := cutRight [false,false] index0848

private theorem indexEq0849 : cutSame index0849 := by
  decide +kernel

private def index0851 : Formula × Formula := cutLeft [false,false] index0850

private def index0852 : Formula × Formula := cutRight [false,false] index0850

private theorem indexEq0851 : cutSame index0851 := by
  decide +kernel

private def index0853 : Formula × Formula := cutLeft [false,false] index0852

private def index0854 : Formula × Formula := cutRight [false,false] index0852

private def index0855 : Formula × Formula := cutLeft [true] index0853

private def index0856 : Formula × Formula := cutRight [true] index0853

private theorem indexEq0855 : cutSame index0855 := by
  decide +kernel

private def index0857 : Formula × Formula := cutLeft [true] index0856

private def index0858 : Formula × Formula := cutRight [true] index0856

private theorem indexEq0857 : cutSame index0857 := by
  decide +kernel

private def index0859 : Formula × Formula := cutLeft [true] index0858

private def index0860 : Formula × Formula := cutRight [true] index0858

private theorem indexEq0859 : cutSame index0859 := by
  decide +kernel

private def index0861 : Formula × Formula := cutLeft [true] index0860

private def index0862 : Formula × Formula := cutRight [true] index0860

private theorem indexEq0861 : cutSame index0861 := by
  decide +kernel

private def index0863 : Formula × Formula := cutLeft [false] index0862

private def index0864 : Formula × Formula := cutRight [false] index0862

private theorem indexEq0863 : cutSame index0863 := by
  decide +kernel

private def index0865 : Formula × Formula := cutLeft [false,false] index0864

private def index0866 : Formula × Formula := cutRight [false,false] index0864

private theorem indexEq0865 : cutSame index0865 := by
  decide +kernel

private def index0867 : Formula × Formula := cutLeft [false,false,true,false,false] index0866

private def index0868 : Formula × Formula := cutRight [false,false,true,false,false] index0866

private theorem indexEq0867 : cutSame index0867 := by
  decide +kernel

private def index0869 : Formula × Formula := cutLeft [false,false] index0868

private def index0870 : Formula × Formula := cutRight [false,false] index0868

private theorem indexEq0869 : cutSame index0869 := by
  decide +kernel

private def index0871 : Formula × Formula := cutLeft [false,false] index0870

private def index0872 : Formula × Formula := cutRight [false,false] index0870

private theorem indexEq0871 : cutSame index0871 := by
  decide +kernel

private def index0873 : Formula × Formula := cutLeft [false,false] index0872

private def index0874 : Formula × Formula := cutRight [false,false] index0872

private def index0875 : Formula × Formula := cutLeft [true] index0873

private def index0876 : Formula × Formula := cutRight [true] index0873

private theorem indexEq0875 : cutSame index0875 := by
  decide +kernel

private def index0877 : Formula × Formula := cutLeft [true] index0876

private def index0878 : Formula × Formula := cutRight [true] index0876

private theorem indexEq0877 : cutSame index0877 := by
  decide +kernel

private def index0879 : Formula × Formula := cutLeft [true] index0878

private def index0880 : Formula × Formula := cutRight [true] index0878

private theorem indexEq0879 : cutSame index0879 := by
  decide +kernel

private theorem indexEq0880 : cutSame index0880 := by
  decide +kernel

private theorem indexEq0878 : cutSame index0878 :=
  cutJoin [true] index0878 (by rfl) (by rfl) indexEq0879 indexEq0880

private theorem indexEq0876 : cutSame index0876 :=
  cutJoin [true] index0876 (by rfl) (by rfl) indexEq0877 indexEq0878

private theorem indexEq0873 : cutSame index0873 :=
  cutJoin [true] index0873 (by rfl) (by rfl) indexEq0875 indexEq0876

private theorem indexEq0874 : cutSame index0874 := by
  decide +kernel

private theorem indexEq0872 : cutSame index0872 :=
  cutJoin [false,false] index0872 (by rfl) (by rfl) indexEq0873 indexEq0874

private theorem indexEq0870 : cutSame index0870 :=
  cutJoin [false,false] index0870 (by rfl) (by rfl) indexEq0871 indexEq0872

private theorem indexEq0868 : cutSame index0868 :=
  cutJoin [false,false] index0868 (by rfl) (by rfl) indexEq0869 indexEq0870

private theorem indexEq0866 : cutSame index0866 :=
  cutJoin [false,false,true,false,false] index0866 (by rfl) (by rfl) indexEq0867 indexEq0868

private theorem indexEq0864 : cutSame index0864 :=
  cutJoin [false,false] index0864 (by rfl) (by rfl) indexEq0865 indexEq0866

private theorem indexEq0862 : cutSame index0862 :=
  cutJoin [false] index0862 (by rfl) (by rfl) indexEq0863 indexEq0864

private theorem indexEq0860 : cutSame index0860 :=
  cutJoin [true] index0860 (by rfl) (by rfl) indexEq0861 indexEq0862

private theorem indexEq0858 : cutSame index0858 :=
  cutJoin [true] index0858 (by rfl) (by rfl) indexEq0859 indexEq0860

private theorem indexEq0856 : cutSame index0856 :=
  cutJoin [true] index0856 (by rfl) (by rfl) indexEq0857 indexEq0858

private theorem indexEq0853 : cutSame index0853 :=
  cutJoin [true] index0853 (by rfl) (by rfl) indexEq0855 indexEq0856

private theorem indexEq0854 : cutSame index0854 := by
  decide +kernel

private theorem indexEq0852 : cutSame index0852 :=
  cutJoin [false,false] index0852 (by rfl) (by rfl) indexEq0853 indexEq0854

private theorem indexEq0850 : cutSame index0850 :=
  cutJoin [false,false] index0850 (by rfl) (by rfl) indexEq0851 indexEq0852

private theorem indexEq0848 : cutSame index0848 :=
  cutJoin [false,false] index0848 (by rfl) (by rfl) indexEq0849 indexEq0850

private theorem indexEq0846 : cutSame index0846 :=
  cutJoin [false,false,true,false,false] index0846 (by rfl) (by rfl) indexEq0847 indexEq0848

private theorem indexEq0844 : cutSame index0844 :=
  cutJoin [false,false] index0844 (by rfl) (by rfl) indexEq0845 indexEq0846

private theorem indexEq0842 : cutSame index0842 :=
  cutJoin [false,false] index0842 (by rfl) (by rfl) indexEq0843 indexEq0844

private theorem indexEq0840 : cutSame index0840 :=
  cutJoin [false,false] index0840 (by rfl) (by rfl) indexEq0841 indexEq0842

private theorem indexEq0837 : cutSame index0837 :=
  cutJoin [false,true,false,false,true,false,false] index0837 (by rfl) (by rfl) indexEq0839 indexEq0840

private theorem indexEq0838 : cutSame index0838 := by
  decide +kernel

private theorem indexEq0836 : cutSame index0836 :=
  cutJoin [false,false] index0836 (by rfl) (by rfl) indexEq0837 indexEq0838

private theorem indexEq0833 : cutSame index0833 :=
  cutJoin [false,true,false,false,true,false,false] index0833 (by rfl) (by rfl) indexEq0835 indexEq0836

private def index0881 : Formula × Formula := cutLeft [false] index0834

private def index0882 : Formula × Formula := cutRight [false] index0834

private def index0883 : Formula × Formula := cutLeft [] index0881

private def index0884 : Formula × Formula := cutRight [] index0881

private def index0885 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0883

private def index0886 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0883

private theorem indexEq0885 : cutSame index0885 := by
  decide +kernel

private def index0887 : Formula × Formula := cutLeft [false,false] index0886

private def index0888 : Formula × Formula := cutRight [false,false] index0886

private def index0889 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0887

private def index0890 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0887

private theorem indexEq0889 : cutSame index0889 := by
  decide +kernel

private def index0891 : Formula × Formula := cutLeft [false,false] index0890

private def index0892 : Formula × Formula := cutRight [false,false] index0890

private theorem indexEq0891 : cutSame index0891 := by
  decide +kernel

private def index0893 : Formula × Formula := cutLeft [false,false] index0892

private def index0894 : Formula × Formula := cutRight [false,false] index0892

private theorem indexEq0893 : cutSame index0893 := by
  decide +kernel

private def index0895 : Formula × Formula := cutLeft [false,false] index0894

private def index0896 : Formula × Formula := cutRight [false,false] index0894

private theorem indexEq0895 : cutSame index0895 := by
  decide +kernel

private def index0897 : Formula × Formula := cutLeft [false,false,true,false,false] index0896

private def index0898 : Formula × Formula := cutRight [false,false,true,false,false] index0896

private theorem indexEq0897 : cutSame index0897 := by
  decide +kernel

private def index0899 : Formula × Formula := cutLeft [false,false] index0898

private def index0900 : Formula × Formula := cutRight [false,false] index0898

private theorem indexEq0899 : cutSame index0899 := by
  decide +kernel

private def index0901 : Formula × Formula := cutLeft [false,false] index0900

private def index0902 : Formula × Formula := cutRight [false,false] index0900

private theorem indexEq0901 : cutSame index0901 := by
  decide +kernel

private def index0903 : Formula × Formula := cutLeft [false,false] index0902

private def index0904 : Formula × Formula := cutRight [false,false] index0902

private def index0905 : Formula × Formula := cutLeft [true] index0903

private def index0906 : Formula × Formula := cutRight [true] index0903

private theorem indexEq0905 : cutSame index0905 := by
  decide +kernel

private def index0907 : Formula × Formula := cutLeft [true] index0906

private def index0908 : Formula × Formula := cutRight [true] index0906

private theorem indexEq0907 : cutSame index0907 := by
  decide +kernel

private def index0909 : Formula × Formula := cutLeft [true] index0908

private def index0910 : Formula × Formula := cutRight [true] index0908

private theorem indexEq0909 : cutSame index0909 := by
  decide +kernel

private def index0911 : Formula × Formula := cutLeft [true] index0910

private def index0912 : Formula × Formula := cutRight [true] index0910

private theorem indexEq0911 : cutSame index0911 := by
  decide +kernel

private def index0913 : Formula × Formula := cutLeft [false] index0912

private def index0914 : Formula × Formula := cutRight [false] index0912

private theorem indexEq0913 : cutSame index0913 := by
  decide +kernel

private def index0915 : Formula × Formula := cutLeft [false,false] index0914

private def index0916 : Formula × Formula := cutRight [false,false] index0914

private theorem indexEq0915 : cutSame index0915 := by
  decide +kernel

private def index0917 : Formula × Formula := cutLeft [false,false,true,false,false] index0916

private def index0918 : Formula × Formula := cutRight [false,false,true,false,false] index0916

private theorem indexEq0917 : cutSame index0917 := by
  decide +kernel

private def index0919 : Formula × Formula := cutLeft [false,false] index0918

private def index0920 : Formula × Formula := cutRight [false,false] index0918

private theorem indexEq0919 : cutSame index0919 := by
  decide +kernel

private def index0921 : Formula × Formula := cutLeft [false,false] index0920

private def index0922 : Formula × Formula := cutRight [false,false] index0920

private theorem indexEq0921 : cutSame index0921 := by
  decide +kernel

private def index0923 : Formula × Formula := cutLeft [false,false] index0922

private def index0924 : Formula × Formula := cutRight [false,false] index0922

private def index0925 : Formula × Formula := cutLeft [true] index0923

private def index0926 : Formula × Formula := cutRight [true] index0923

private theorem indexEq0925 : cutSame index0925 := by
  decide +kernel

private def index0927 : Formula × Formula := cutLeft [true] index0926

private def index0928 : Formula × Formula := cutRight [true] index0926

private theorem indexEq0927 : cutSame index0927 := by
  decide +kernel

private def index0929 : Formula × Formula := cutLeft [true] index0928

private def index0930 : Formula × Formula := cutRight [true] index0928

private theorem indexEq0929 : cutSame index0929 := by
  decide +kernel

private theorem indexEq0930 : cutSame index0930 := by
  decide +kernel

private theorem indexEq0928 : cutSame index0928 :=
  cutJoin [true] index0928 (by rfl) (by rfl) indexEq0929 indexEq0930

private theorem indexEq0926 : cutSame index0926 :=
  cutJoin [true] index0926 (by rfl) (by rfl) indexEq0927 indexEq0928

private theorem indexEq0923 : cutSame index0923 :=
  cutJoin [true] index0923 (by rfl) (by rfl) indexEq0925 indexEq0926

private theorem indexEq0924 : cutSame index0924 := by
  decide +kernel

private theorem indexEq0922 : cutSame index0922 :=
  cutJoin [false,false] index0922 (by rfl) (by rfl) indexEq0923 indexEq0924

private theorem indexEq0920 : cutSame index0920 :=
  cutJoin [false,false] index0920 (by rfl) (by rfl) indexEq0921 indexEq0922

private theorem indexEq0918 : cutSame index0918 :=
  cutJoin [false,false] index0918 (by rfl) (by rfl) indexEq0919 indexEq0920

private theorem indexEq0916 : cutSame index0916 :=
  cutJoin [false,false,true,false,false] index0916 (by rfl) (by rfl) indexEq0917 indexEq0918

private theorem indexEq0914 : cutSame index0914 :=
  cutJoin [false,false] index0914 (by rfl) (by rfl) indexEq0915 indexEq0916

private theorem indexEq0912 : cutSame index0912 :=
  cutJoin [false] index0912 (by rfl) (by rfl) indexEq0913 indexEq0914

private theorem indexEq0910 : cutSame index0910 :=
  cutJoin [true] index0910 (by rfl) (by rfl) indexEq0911 indexEq0912

private theorem indexEq0908 : cutSame index0908 :=
  cutJoin [true] index0908 (by rfl) (by rfl) indexEq0909 indexEq0910

private theorem indexEq0906 : cutSame index0906 :=
  cutJoin [true] index0906 (by rfl) (by rfl) indexEq0907 indexEq0908

private theorem indexEq0903 : cutSame index0903 :=
  cutJoin [true] index0903 (by rfl) (by rfl) indexEq0905 indexEq0906

private theorem indexEq0904 : cutSame index0904 := by
  decide +kernel

private theorem indexEq0902 : cutSame index0902 :=
  cutJoin [false,false] index0902 (by rfl) (by rfl) indexEq0903 indexEq0904

private theorem indexEq0900 : cutSame index0900 :=
  cutJoin [false,false] index0900 (by rfl) (by rfl) indexEq0901 indexEq0902

private theorem indexEq0898 : cutSame index0898 :=
  cutJoin [false,false] index0898 (by rfl) (by rfl) indexEq0899 indexEq0900

private theorem indexEq0896 : cutSame index0896 :=
  cutJoin [false,false,true,false,false] index0896 (by rfl) (by rfl) indexEq0897 indexEq0898

private theorem indexEq0894 : cutSame index0894 :=
  cutJoin [false,false] index0894 (by rfl) (by rfl) indexEq0895 indexEq0896

private theorem indexEq0892 : cutSame index0892 :=
  cutJoin [false,false] index0892 (by rfl) (by rfl) indexEq0893 indexEq0894

private theorem indexEq0890 : cutSame index0890 :=
  cutJoin [false,false] index0890 (by rfl) (by rfl) indexEq0891 indexEq0892

private theorem indexEq0887 : cutSame index0887 :=
  cutJoin [false,true,false,false,true,false,false] index0887 (by rfl) (by rfl) indexEq0889 indexEq0890

private theorem indexEq0888 : cutSame index0888 := by
  decide +kernel

private theorem indexEq0886 : cutSame index0886 :=
  cutJoin [false,false] index0886 (by rfl) (by rfl) indexEq0887 indexEq0888

private theorem indexEq0883 : cutSame index0883 :=
  cutJoin [false,true,false,false,true,false,false] index0883 (by rfl) (by rfl) indexEq0885 indexEq0886

private def index0931 : Formula × Formula := cutLeft [false] index0884

private def index0932 : Formula × Formula := cutRight [false] index0884

private def index0933 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0931

private def index0934 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0931

private theorem indexEq0933 : cutSame index0933 := by
  decide +kernel

private def index0935 : Formula × Formula := cutLeft [false,false] index0934

private def index0936 : Formula × Formula := cutRight [false,false] index0934

private def index0937 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0935

private def index0938 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0935

private def index0939 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0937

private def index0940 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0937

private theorem indexEq0939 : cutSame index0939 := by
  decide +kernel

private def index0941 : Formula × Formula := cutLeft [false,false] index0940

private def index0942 : Formula × Formula := cutRight [false,false] index0940

private theorem indexEq0941 : cutSame index0941 := by
  decide +kernel

private def index0943 : Formula × Formula := cutLeft [false,false] index0942

private def index0944 : Formula × Formula := cutRight [false,false] index0942

private theorem indexEq0943 : cutSame index0943 := by
  decide +kernel

private def index0945 : Formula × Formula := cutLeft [false,false] index0944

private def index0946 : Formula × Formula := cutRight [false,false] index0944

private theorem indexEq0945 : cutSame index0945 := by
  decide +kernel

private def index0947 : Formula × Formula := cutLeft [false,false,true,false,false] index0946

private def index0948 : Formula × Formula := cutRight [false,false,true,false,false] index0946

private theorem indexEq0947 : cutSame index0947 := by
  decide +kernel

private def index0949 : Formula × Formula := cutLeft [false,false] index0948

private def index0950 : Formula × Formula := cutRight [false,false] index0948

private theorem indexEq0949 : cutSame index0949 := by
  decide +kernel

private def index0951 : Formula × Formula := cutLeft [false,false] index0950

private def index0952 : Formula × Formula := cutRight [false,false] index0950

private theorem indexEq0951 : cutSame index0951 := by
  decide +kernel

private def index0953 : Formula × Formula := cutLeft [false,false] index0952

private def index0954 : Formula × Formula := cutRight [false,false] index0952

private def index0955 : Formula × Formula := cutLeft [true] index0953

private def index0956 : Formula × Formula := cutRight [true] index0953

private theorem indexEq0955 : cutSame index0955 := by
  decide +kernel

private def index0957 : Formula × Formula := cutLeft [true] index0956

private def index0958 : Formula × Formula := cutRight [true] index0956

private theorem indexEq0957 : cutSame index0957 := by
  decide +kernel

private def index0959 : Formula × Formula := cutLeft [true] index0958

private def index0960 : Formula × Formula := cutRight [true] index0958

private theorem indexEq0959 : cutSame index0959 := by
  decide +kernel

private def index0961 : Formula × Formula := cutLeft [true] index0960

private def index0962 : Formula × Formula := cutRight [true] index0960

private theorem indexEq0961 : cutSame index0961 := by
  decide +kernel

private def index0963 : Formula × Formula := cutLeft [false] index0962

private def index0964 : Formula × Formula := cutRight [false] index0962

private theorem indexEq0963 : cutSame index0963 := by
  decide +kernel

private def index0965 : Formula × Formula := cutLeft [false,false] index0964

private def index0966 : Formula × Formula := cutRight [false,false] index0964

private theorem indexEq0965 : cutSame index0965 := by
  decide +kernel

private def index0967 : Formula × Formula := cutLeft [false,false,true,false,false] index0966

private def index0968 : Formula × Formula := cutRight [false,false,true,false,false] index0966

private theorem indexEq0967 : cutSame index0967 := by
  decide +kernel

private def index0969 : Formula × Formula := cutLeft [false,false] index0968

private def index0970 : Formula × Formula := cutRight [false,false] index0968

private theorem indexEq0969 : cutSame index0969 := by
  decide +kernel

private def index0971 : Formula × Formula := cutLeft [false,false] index0970

private def index0972 : Formula × Formula := cutRight [false,false] index0970

private theorem indexEq0971 : cutSame index0971 := by
  decide +kernel

private def index0973 : Formula × Formula := cutLeft [false,false] index0972

private def index0974 : Formula × Formula := cutRight [false,false] index0972

private def index0975 : Formula × Formula := cutLeft [true] index0973

private def index0976 : Formula × Formula := cutRight [true] index0973

private theorem indexEq0975 : cutSame index0975 := by
  decide +kernel

private def index0977 : Formula × Formula := cutLeft [true] index0976

private def index0978 : Formula × Formula := cutRight [true] index0976

private theorem indexEq0977 : cutSame index0977 := by
  decide +kernel

private def index0979 : Formula × Formula := cutLeft [true] index0978

private def index0980 : Formula × Formula := cutRight [true] index0978

private theorem indexEq0979 : cutSame index0979 := by
  decide +kernel

private theorem indexEq0980 : cutSame index0980 := by
  decide +kernel

private theorem indexEq0978 : cutSame index0978 :=
  cutJoin [true] index0978 (by rfl) (by rfl) indexEq0979 indexEq0980

private theorem indexEq0976 : cutSame index0976 :=
  cutJoin [true] index0976 (by rfl) (by rfl) indexEq0977 indexEq0978

private theorem indexEq0973 : cutSame index0973 :=
  cutJoin [true] index0973 (by rfl) (by rfl) indexEq0975 indexEq0976

private theorem indexEq0974 : cutSame index0974 := by
  decide +kernel

private theorem indexEq0972 : cutSame index0972 :=
  cutJoin [false,false] index0972 (by rfl) (by rfl) indexEq0973 indexEq0974

private theorem indexEq0970 : cutSame index0970 :=
  cutJoin [false,false] index0970 (by rfl) (by rfl) indexEq0971 indexEq0972

private theorem indexEq0968 : cutSame index0968 :=
  cutJoin [false,false] index0968 (by rfl) (by rfl) indexEq0969 indexEq0970

private theorem indexEq0966 : cutSame index0966 :=
  cutJoin [false,false,true,false,false] index0966 (by rfl) (by rfl) indexEq0967 indexEq0968

private theorem indexEq0964 : cutSame index0964 :=
  cutJoin [false,false] index0964 (by rfl) (by rfl) indexEq0965 indexEq0966

private theorem indexEq0962 : cutSame index0962 :=
  cutJoin [false] index0962 (by rfl) (by rfl) indexEq0963 indexEq0964

private theorem indexEq0960 : cutSame index0960 :=
  cutJoin [true] index0960 (by rfl) (by rfl) indexEq0961 indexEq0962

private theorem indexEq0958 : cutSame index0958 :=
  cutJoin [true] index0958 (by rfl) (by rfl) indexEq0959 indexEq0960

private theorem indexEq0956 : cutSame index0956 :=
  cutJoin [true] index0956 (by rfl) (by rfl) indexEq0957 indexEq0958

private theorem indexEq0953 : cutSame index0953 :=
  cutJoin [true] index0953 (by rfl) (by rfl) indexEq0955 indexEq0956

private theorem indexEq0954 : cutSame index0954 := by
  decide +kernel

private theorem indexEq0952 : cutSame index0952 :=
  cutJoin [false,false] index0952 (by rfl) (by rfl) indexEq0953 indexEq0954

private theorem indexEq0950 : cutSame index0950 :=
  cutJoin [false,false] index0950 (by rfl) (by rfl) indexEq0951 indexEq0952

private theorem indexEq0948 : cutSame index0948 :=
  cutJoin [false,false] index0948 (by rfl) (by rfl) indexEq0949 indexEq0950

private theorem indexEq0946 : cutSame index0946 :=
  cutJoin [false,false,true,false,false] index0946 (by rfl) (by rfl) indexEq0947 indexEq0948

private theorem indexEq0944 : cutSame index0944 :=
  cutJoin [false,false] index0944 (by rfl) (by rfl) indexEq0945 indexEq0946

private theorem indexEq0942 : cutSame index0942 :=
  cutJoin [false,false] index0942 (by rfl) (by rfl) indexEq0943 indexEq0944

private theorem indexEq0940 : cutSame index0940 :=
  cutJoin [false,false] index0940 (by rfl) (by rfl) indexEq0941 indexEq0942

private theorem indexEq0937 : cutSame index0937 :=
  cutJoin [false,true,false,false,true,false,false] index0937 (by rfl) (by rfl) indexEq0939 indexEq0940

private theorem indexEq0938 : cutSame index0938 := by
  decide +kernel

private theorem indexEq0935 : cutSame index0935 :=
  cutJoin [false,true,false,false,true,false,false] index0935 (by rfl) (by rfl) indexEq0937 indexEq0938

private theorem indexEq0936 : cutSame index0936 := by
  decide +kernel

private theorem indexEq0934 : cutSame index0934 :=
  cutJoin [false,false] index0934 (by rfl) (by rfl) indexEq0935 indexEq0936

private theorem indexEq0931 : cutSame index0931 :=
  cutJoin [false,true,false,false,true,false,false] index0931 (by rfl) (by rfl) indexEq0933 indexEq0934

private def index0981 : Formula × Formula := cutLeft [false,false,true] index0932

private def index0982 : Formula × Formula := cutRight [false,false,true] index0932

private theorem indexEq0981 : cutSame index0981 := by
  decide +kernel

private def index0983 : Formula × Formula := cutLeft [false,false] index0982

private def index0984 : Formula × Formula := cutRight [false,false] index0982

private theorem indexEq0983 : cutSame index0983 := by
  decide +kernel

private def index0985 : Formula × Formula := cutLeft [false,false,true] index0984

private def index0986 : Formula × Formula := cutRight [false,false,true] index0984

private theorem indexEq0985 : cutSame index0985 := by
  decide +kernel

private def index0987 : Formula × Formula := cutLeft [false,false] index0986

private def index0988 : Formula × Formula := cutRight [false,false] index0986

private def index0989 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0987

private def index0990 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0987

private theorem indexEq0989 : cutSame index0989 := by
  decide +kernel

private def index0991 : Formula × Formula := cutLeft [false,false] index0990

private def index0992 : Formula × Formula := cutRight [false,false] index0990

private def index0993 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0991

private def index0994 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0991

private def index0995 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0993

private def index0996 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0993

private def index0997 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index0995

private def index0998 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index0995

private theorem indexEq0997 : cutSame index0997 := by
  decide +kernel

private def index0999 : Formula × Formula := cutLeft [false,false] index0998

private def index1000 : Formula × Formula := cutRight [false,false] index0998

private theorem indexEq0999 : cutSame index0999 := by
  decide +kernel

private def index1001 : Formula × Formula := cutLeft [false,false] index1000

private def index1002 : Formula × Formula := cutRight [false,false] index1000

private theorem indexEq1001 : cutSame index1001 := by
  decide +kernel

private def index1003 : Formula × Formula := cutLeft [false,false] index1002

private def index1004 : Formula × Formula := cutRight [false,false] index1002

private theorem indexEq1003 : cutSame index1003 := by
  decide +kernel

private def index1005 : Formula × Formula := cutLeft [false,false,true,false,false] index1004

private def index1006 : Formula × Formula := cutRight [false,false,true,false,false] index1004

private theorem indexEq1005 : cutSame index1005 := by
  decide +kernel

private def index1007 : Formula × Formula := cutLeft [false,false] index1006

private def index1008 : Formula × Formula := cutRight [false,false] index1006

private theorem indexEq1007 : cutSame index1007 := by
  decide +kernel

private def index1009 : Formula × Formula := cutLeft [false,false] index1008

private def index1010 : Formula × Formula := cutRight [false,false] index1008

private theorem indexEq1009 : cutSame index1009 := by
  decide +kernel

private def index1011 : Formula × Formula := cutLeft [false,false] index1010

private def index1012 : Formula × Formula := cutRight [false,false] index1010

private def index1013 : Formula × Formula := cutLeft [true] index1011

private def index1014 : Formula × Formula := cutRight [true] index1011

private theorem indexEq1013 : cutSame index1013 := by
  decide +kernel

private def index1015 : Formula × Formula := cutLeft [true] index1014

private def index1016 : Formula × Formula := cutRight [true] index1014

private theorem indexEq1015 : cutSame index1015 := by
  decide +kernel

private def index1017 : Formula × Formula := cutLeft [true] index1016

private def index1018 : Formula × Formula := cutRight [true] index1016

private theorem indexEq1017 : cutSame index1017 := by
  decide +kernel

private def index1019 : Formula × Formula := cutLeft [true] index1018

private def index1020 : Formula × Formula := cutRight [true] index1018

private theorem indexEq1019 : cutSame index1019 := by
  decide +kernel

private def index1021 : Formula × Formula := cutLeft [false] index1020

private def index1022 : Formula × Formula := cutRight [false] index1020

private theorem indexEq1021 : cutSame index1021 := by
  decide +kernel

private def index1023 : Formula × Formula := cutLeft [false,false] index1022

private def index1024 : Formula × Formula := cutRight [false,false] index1022

private theorem indexEq1023 : cutSame index1023 := by
  decide +kernel

private def index1025 : Formula × Formula := cutLeft [false,false,true,false,false] index1024

private def index1026 : Formula × Formula := cutRight [false,false,true,false,false] index1024

private theorem indexEq1025 : cutSame index1025 := by
  decide +kernel

private def index1027 : Formula × Formula := cutLeft [false,false] index1026

private def index1028 : Formula × Formula := cutRight [false,false] index1026

private theorem indexEq1027 : cutSame index1027 := by
  decide +kernel

private def index1029 : Formula × Formula := cutLeft [false,false] index1028

private def index1030 : Formula × Formula := cutRight [false,false] index1028

private theorem indexEq1029 : cutSame index1029 := by
  decide +kernel

private def index1031 : Formula × Formula := cutLeft [false,false] index1030

private def index1032 : Formula × Formula := cutRight [false,false] index1030

private def index1033 : Formula × Formula := cutLeft [true] index1031

private def index1034 : Formula × Formula := cutRight [true] index1031

private theorem indexEq1033 : cutSame index1033 := by
  decide +kernel

private def index1035 : Formula × Formula := cutLeft [true] index1034

private def index1036 : Formula × Formula := cutRight [true] index1034

private theorem indexEq1035 : cutSame index1035 := by
  decide +kernel

private def index1037 : Formula × Formula := cutLeft [true] index1036

private def index1038 : Formula × Formula := cutRight [true] index1036

private theorem indexEq1037 : cutSame index1037 := by
  decide +kernel

private theorem indexEq1038 : cutSame index1038 := by
  decide +kernel

private theorem indexEq1036 : cutSame index1036 :=
  cutJoin [true] index1036 (by rfl) (by rfl) indexEq1037 indexEq1038

private theorem indexEq1034 : cutSame index1034 :=
  cutJoin [true] index1034 (by rfl) (by rfl) indexEq1035 indexEq1036

private theorem indexEq1031 : cutSame index1031 :=
  cutJoin [true] index1031 (by rfl) (by rfl) indexEq1033 indexEq1034

private theorem indexEq1032 : cutSame index1032 := by
  decide +kernel

private theorem indexEq1030 : cutSame index1030 :=
  cutJoin [false,false] index1030 (by rfl) (by rfl) indexEq1031 indexEq1032

private theorem indexEq1028 : cutSame index1028 :=
  cutJoin [false,false] index1028 (by rfl) (by rfl) indexEq1029 indexEq1030

private theorem indexEq1026 : cutSame index1026 :=
  cutJoin [false,false] index1026 (by rfl) (by rfl) indexEq1027 indexEq1028

private theorem indexEq1024 : cutSame index1024 :=
  cutJoin [false,false,true,false,false] index1024 (by rfl) (by rfl) indexEq1025 indexEq1026

private theorem indexEq1022 : cutSame index1022 :=
  cutJoin [false,false] index1022 (by rfl) (by rfl) indexEq1023 indexEq1024

private theorem indexEq1020 : cutSame index1020 :=
  cutJoin [false] index1020 (by rfl) (by rfl) indexEq1021 indexEq1022

private theorem indexEq1018 : cutSame index1018 :=
  cutJoin [true] index1018 (by rfl) (by rfl) indexEq1019 indexEq1020

private theorem indexEq1016 : cutSame index1016 :=
  cutJoin [true] index1016 (by rfl) (by rfl) indexEq1017 indexEq1018

private theorem indexEq1014 : cutSame index1014 :=
  cutJoin [true] index1014 (by rfl) (by rfl) indexEq1015 indexEq1016

private theorem indexEq1011 : cutSame index1011 :=
  cutJoin [true] index1011 (by rfl) (by rfl) indexEq1013 indexEq1014

private theorem indexEq1012 : cutSame index1012 := by
  decide +kernel

private theorem indexEq1010 : cutSame index1010 :=
  cutJoin [false,false] index1010 (by rfl) (by rfl) indexEq1011 indexEq1012

private theorem indexEq1008 : cutSame index1008 :=
  cutJoin [false,false] index1008 (by rfl) (by rfl) indexEq1009 indexEq1010

private theorem indexEq1006 : cutSame index1006 :=
  cutJoin [false,false] index1006 (by rfl) (by rfl) indexEq1007 indexEq1008

private theorem indexEq1004 : cutSame index1004 :=
  cutJoin [false,false,true,false,false] index1004 (by rfl) (by rfl) indexEq1005 indexEq1006

private theorem indexEq1002 : cutSame index1002 :=
  cutJoin [false,false] index1002 (by rfl) (by rfl) indexEq1003 indexEq1004

private theorem indexEq1000 : cutSame index1000 :=
  cutJoin [false,false] index1000 (by rfl) (by rfl) indexEq1001 indexEq1002

private theorem indexEq0998 : cutSame index0998 :=
  cutJoin [false,false] index0998 (by rfl) (by rfl) indexEq0999 indexEq1000

private theorem indexEq0995 : cutSame index0995 :=
  cutJoin [false,true,false,false,true,false,false] index0995 (by rfl) (by rfl) indexEq0997 indexEq0998

private theorem indexEq0996 : cutSame index0996 := by
  decide +kernel

private theorem indexEq0993 : cutSame index0993 :=
  cutJoin [false,true,false,false,true,false,false] index0993 (by rfl) (by rfl) indexEq0995 indexEq0996

private def index1039 : Formula × Formula := cutLeft [false,false] index0994

private def index1040 : Formula × Formula := cutRight [false,false] index0994

private def index1041 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1039

private def index1042 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1039

private theorem indexEq1041 : cutSame index1041 := by
  decide +kernel

private def index1043 : Formula × Formula := cutLeft [false,false] index1042

private def index1044 : Formula × Formula := cutRight [false,false] index1042

private def index1045 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1043

private def index1046 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1043

private def index1047 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1045

private def index1048 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1045

private theorem indexEq1047 : cutSame index1047 := by
  decide +kernel

private def index1049 : Formula × Formula := cutLeft [false,false] index1048

private def index1050 : Formula × Formula := cutRight [false,false] index1048

private theorem indexEq1049 : cutSame index1049 := by
  decide +kernel

private def index1051 : Formula × Formula := cutLeft [false,false] index1050

private def index1052 : Formula × Formula := cutRight [false,false] index1050

private theorem indexEq1051 : cutSame index1051 := by
  decide +kernel

private def index1053 : Formula × Formula := cutLeft [false,false] index1052

private def index1054 : Formula × Formula := cutRight [false,false] index1052

private theorem indexEq1053 : cutSame index1053 := by
  decide +kernel

private def index1055 : Formula × Formula := cutLeft [false,false,true,false,false] index1054

private def index1056 : Formula × Formula := cutRight [false,false,true,false,false] index1054

private theorem indexEq1055 : cutSame index1055 := by
  decide +kernel

private def index1057 : Formula × Formula := cutLeft [false,false] index1056

private def index1058 : Formula × Formula := cutRight [false,false] index1056

private theorem indexEq1057 : cutSame index1057 := by
  decide +kernel

private def index1059 : Formula × Formula := cutLeft [false,false] index1058

private def index1060 : Formula × Formula := cutRight [false,false] index1058

private theorem indexEq1059 : cutSame index1059 := by
  decide +kernel

private def index1061 : Formula × Formula := cutLeft [false,false] index1060

private def index1062 : Formula × Formula := cutRight [false,false] index1060

private def index1063 : Formula × Formula := cutLeft [true] index1061

private def index1064 : Formula × Formula := cutRight [true] index1061

private theorem indexEq1063 : cutSame index1063 := by
  decide +kernel

private def index1065 : Formula × Formula := cutLeft [true] index1064

private def index1066 : Formula × Formula := cutRight [true] index1064

private theorem indexEq1065 : cutSame index1065 := by
  decide +kernel

private def index1067 : Formula × Formula := cutLeft [true] index1066

private def index1068 : Formula × Formula := cutRight [true] index1066

private theorem indexEq1067 : cutSame index1067 := by
  decide +kernel

private def index1069 : Formula × Formula := cutLeft [true] index1068

private def index1070 : Formula × Formula := cutRight [true] index1068

private theorem indexEq1069 : cutSame index1069 := by
  decide +kernel

private def index1071 : Formula × Formula := cutLeft [false] index1070

private def index1072 : Formula × Formula := cutRight [false] index1070

private theorem indexEq1071 : cutSame index1071 := by
  decide +kernel

private def index1073 : Formula × Formula := cutLeft [false,false] index1072

private def index1074 : Formula × Formula := cutRight [false,false] index1072

private theorem indexEq1073 : cutSame index1073 := by
  decide +kernel

private def index1075 : Formula × Formula := cutLeft [false,false,true,false,false] index1074

private def index1076 : Formula × Formula := cutRight [false,false,true,false,false] index1074

private theorem indexEq1075 : cutSame index1075 := by
  decide +kernel

private def index1077 : Formula × Formula := cutLeft [false,false] index1076

private def index1078 : Formula × Formula := cutRight [false,false] index1076

private theorem indexEq1077 : cutSame index1077 := by
  decide +kernel

private def index1079 : Formula × Formula := cutLeft [false,false] index1078

private def index1080 : Formula × Formula := cutRight [false,false] index1078

private theorem indexEq1079 : cutSame index1079 := by
  decide +kernel

private def index1081 : Formula × Formula := cutLeft [false,false] index1080

private def index1082 : Formula × Formula := cutRight [false,false] index1080

private def index1083 : Formula × Formula := cutLeft [true] index1081

private def index1084 : Formula × Formula := cutRight [true] index1081

private theorem indexEq1083 : cutSame index1083 := by
  decide +kernel

private def index1085 : Formula × Formula := cutLeft [true] index1084

private def index1086 : Formula × Formula := cutRight [true] index1084

private theorem indexEq1085 : cutSame index1085 := by
  decide +kernel

private def index1087 : Formula × Formula := cutLeft [true] index1086

private def index1088 : Formula × Formula := cutRight [true] index1086

private theorem indexEq1087 : cutSame index1087 := by
  decide +kernel

private theorem indexEq1088 : cutSame index1088 := by
  decide +kernel

private theorem indexEq1086 : cutSame index1086 :=
  cutJoin [true] index1086 (by rfl) (by rfl) indexEq1087 indexEq1088

private theorem indexEq1084 : cutSame index1084 :=
  cutJoin [true] index1084 (by rfl) (by rfl) indexEq1085 indexEq1086

private theorem indexEq1081 : cutSame index1081 :=
  cutJoin [true] index1081 (by rfl) (by rfl) indexEq1083 indexEq1084

private theorem indexEq1082 : cutSame index1082 := by
  decide +kernel

private theorem indexEq1080 : cutSame index1080 :=
  cutJoin [false,false] index1080 (by rfl) (by rfl) indexEq1081 indexEq1082

private theorem indexEq1078 : cutSame index1078 :=
  cutJoin [false,false] index1078 (by rfl) (by rfl) indexEq1079 indexEq1080

private theorem indexEq1076 : cutSame index1076 :=
  cutJoin [false,false] index1076 (by rfl) (by rfl) indexEq1077 indexEq1078

private theorem indexEq1074 : cutSame index1074 :=
  cutJoin [false,false,true,false,false] index1074 (by rfl) (by rfl) indexEq1075 indexEq1076

private theorem indexEq1072 : cutSame index1072 :=
  cutJoin [false,false] index1072 (by rfl) (by rfl) indexEq1073 indexEq1074

private theorem indexEq1070 : cutSame index1070 :=
  cutJoin [false] index1070 (by rfl) (by rfl) indexEq1071 indexEq1072

private theorem indexEq1068 : cutSame index1068 :=
  cutJoin [true] index1068 (by rfl) (by rfl) indexEq1069 indexEq1070

private theorem indexEq1066 : cutSame index1066 :=
  cutJoin [true] index1066 (by rfl) (by rfl) indexEq1067 indexEq1068

private theorem indexEq1064 : cutSame index1064 :=
  cutJoin [true] index1064 (by rfl) (by rfl) indexEq1065 indexEq1066

private theorem indexEq1061 : cutSame index1061 :=
  cutJoin [true] index1061 (by rfl) (by rfl) indexEq1063 indexEq1064

private theorem indexEq1062 : cutSame index1062 := by
  decide +kernel

private theorem indexEq1060 : cutSame index1060 :=
  cutJoin [false,false] index1060 (by rfl) (by rfl) indexEq1061 indexEq1062

private theorem indexEq1058 : cutSame index1058 :=
  cutJoin [false,false] index1058 (by rfl) (by rfl) indexEq1059 indexEq1060

private theorem indexEq1056 : cutSame index1056 :=
  cutJoin [false,false] index1056 (by rfl) (by rfl) indexEq1057 indexEq1058

private theorem indexEq1054 : cutSame index1054 :=
  cutJoin [false,false,true,false,false] index1054 (by rfl) (by rfl) indexEq1055 indexEq1056

private theorem indexEq1052 : cutSame index1052 :=
  cutJoin [false,false] index1052 (by rfl) (by rfl) indexEq1053 indexEq1054

private theorem indexEq1050 : cutSame index1050 :=
  cutJoin [false,false] index1050 (by rfl) (by rfl) indexEq1051 indexEq1052

private theorem indexEq1048 : cutSame index1048 :=
  cutJoin [false,false] index1048 (by rfl) (by rfl) indexEq1049 indexEq1050

private theorem indexEq1045 : cutSame index1045 :=
  cutJoin [false,true,false,false,true,false,false] index1045 (by rfl) (by rfl) indexEq1047 indexEq1048

private def index1089 : Formula × Formula := cutLeft [false,false] index1046

private def index1090 : Formula × Formula := cutRight [false,false] index1046

private theorem indexEq1089 : cutSame index1089 := by
  decide +kernel

private def index1091 : Formula × Formula := cutLeft [false,false] index1090

private def index1092 : Formula × Formula := cutRight [false,false] index1090

private theorem indexEq1091 : cutSame index1091 := by
  decide +kernel

private def index1093 : Formula × Formula := cutLeft [false,false] index1092

private def index1094 : Formula × Formula := cutRight [false,false] index1092

private theorem indexEq1093 : cutSame index1093 := by
  decide +kernel

private def index1095 : Formula × Formula := cutLeft [false,false,true,false,false] index1094

private def index1096 : Formula × Formula := cutRight [false,false,true,false,false] index1094

private theorem indexEq1095 : cutSame index1095 := by
  decide +kernel

private def index1097 : Formula × Formula := cutLeft [false,false] index1096

private def index1098 : Formula × Formula := cutRight [false,false] index1096

private theorem indexEq1097 : cutSame index1097 := by
  decide +kernel

private def index1099 : Formula × Formula := cutLeft [false,false] index1098

private def index1100 : Formula × Formula := cutRight [false,false] index1098

private theorem indexEq1099 : cutSame index1099 := by
  decide +kernel

private def index1101 : Formula × Formula := cutLeft [false,false] index1100

private def index1102 : Formula × Formula := cutRight [false,false] index1100

private def index1103 : Formula × Formula := cutLeft [true] index1101

private def index1104 : Formula × Formula := cutRight [true] index1101

private theorem indexEq1103 : cutSame index1103 := by
  decide +kernel

private def index1105 : Formula × Formula := cutLeft [true] index1104

private def index1106 : Formula × Formula := cutRight [true] index1104

private theorem indexEq1105 : cutSame index1105 := by
  decide +kernel

private def index1107 : Formula × Formula := cutLeft [true] index1106

private def index1108 : Formula × Formula := cutRight [true] index1106

private theorem indexEq1107 : cutSame index1107 := by
  decide +kernel

private theorem indexEq1108 : cutSame index1108 := by
  decide +kernel

private theorem indexEq1106 : cutSame index1106 :=
  cutJoin [true] index1106 (by rfl) (by rfl) indexEq1107 indexEq1108

private theorem indexEq1104 : cutSame index1104 :=
  cutJoin [true] index1104 (by rfl) (by rfl) indexEq1105 indexEq1106

private theorem indexEq1101 : cutSame index1101 :=
  cutJoin [true] index1101 (by rfl) (by rfl) indexEq1103 indexEq1104

private theorem indexEq1102 : cutSame index1102 := by
  decide +kernel

private theorem indexEq1100 : cutSame index1100 :=
  cutJoin [false,false] index1100 (by rfl) (by rfl) indexEq1101 indexEq1102

private theorem indexEq1098 : cutSame index1098 :=
  cutJoin [false,false] index1098 (by rfl) (by rfl) indexEq1099 indexEq1100

private theorem indexEq1096 : cutSame index1096 :=
  cutJoin [false,false] index1096 (by rfl) (by rfl) indexEq1097 indexEq1098

private theorem indexEq1094 : cutSame index1094 :=
  cutJoin [false,false,true,false,false] index1094 (by rfl) (by rfl) indexEq1095 indexEq1096

private theorem indexEq1092 : cutSame index1092 :=
  cutJoin [false,false] index1092 (by rfl) (by rfl) indexEq1093 indexEq1094

private theorem indexEq1090 : cutSame index1090 :=
  cutJoin [false,false] index1090 (by rfl) (by rfl) indexEq1091 indexEq1092

private theorem indexEq1046 : cutSame index1046 :=
  cutJoin [false,false] index1046 (by rfl) (by rfl) indexEq1089 indexEq1090

private theorem indexEq1043 : cutSame index1043 :=
  cutJoin [false,true,false,false,true,false,false] index1043 (by rfl) (by rfl) indexEq1045 indexEq1046

private theorem indexEq1044 : cutSame index1044 := by
  decide +kernel

private theorem indexEq1042 : cutSame index1042 :=
  cutJoin [false,false] index1042 (by rfl) (by rfl) indexEq1043 indexEq1044

private theorem indexEq1039 : cutSame index1039 :=
  cutJoin [false,true,false,false,true,false,false] index1039 (by rfl) (by rfl) indexEq1041 indexEq1042

private def index1109 : Formula × Formula := cutLeft [false,false] index1040

private def index1110 : Formula × Formula := cutRight [false,false] index1040

private theorem indexEq1109 : cutSame index1109 := by
  decide +kernel

private def index1111 : Formula × Formula := cutLeft [false,false] index1110

private def index1112 : Formula × Formula := cutRight [false,false] index1110

private theorem indexEq1111 : cutSame index1111 := by
  decide +kernel

private def index1113 : Formula × Formula := cutLeft [false,false,true,false,false] index1112

private def index1114 : Formula × Formula := cutRight [false,false,true,false,false] index1112

private theorem indexEq1113 : cutSame index1113 := by
  decide +kernel

private def index1115 : Formula × Formula := cutLeft [false,false] index1114

private def index1116 : Formula × Formula := cutRight [false,false] index1114

private theorem indexEq1115 : cutSame index1115 := by
  decide +kernel

private def index1117 : Formula × Formula := cutLeft [false,false] index1116

private def index1118 : Formula × Formula := cutRight [false,false] index1116

private theorem indexEq1117 : cutSame index1117 := by
  decide +kernel

private def index1119 : Formula × Formula := cutLeft [false,false] index1118

private def index1120 : Formula × Formula := cutRight [false,false] index1118

private def index1121 : Formula × Formula := cutLeft [true] index1119

private def index1122 : Formula × Formula := cutRight [true] index1119

private theorem indexEq1121 : cutSame index1121 := by
  decide +kernel

private def index1123 : Formula × Formula := cutLeft [true] index1122

private def index1124 : Formula × Formula := cutRight [true] index1122

private theorem indexEq1123 : cutSame index1123 := by
  decide +kernel

private def index1125 : Formula × Formula := cutLeft [true] index1124

private def index1126 : Formula × Formula := cutRight [true] index1124

private theorem indexEq1125 : cutSame index1125 := by
  decide +kernel

private def index1127 : Formula × Formula := cutLeft [true] index1126

private def index1128 : Formula × Formula := cutRight [true] index1126

private theorem indexEq1127 : cutSame index1127 := by
  decide +kernel

private def index1129 : Formula × Formula := cutLeft [false] index1128

private def index1130 : Formula × Formula := cutRight [false] index1128

private theorem indexEq1129 : cutSame index1129 := by
  decide +kernel

private def index1131 : Formula × Formula := cutLeft [false,false] index1130

private def index1132 : Formula × Formula := cutRight [false,false] index1130

private theorem indexEq1131 : cutSame index1131 := by
  decide +kernel

private def index1133 : Formula × Formula := cutLeft [false,false,true,false,false] index1132

private def index1134 : Formula × Formula := cutRight [false,false,true,false,false] index1132

private theorem indexEq1133 : cutSame index1133 := by
  decide +kernel

private def index1135 : Formula × Formula := cutLeft [false,false] index1134

private def index1136 : Formula × Formula := cutRight [false,false] index1134

private theorem indexEq1135 : cutSame index1135 := by
  decide +kernel

private def index1137 : Formula × Formula := cutLeft [false,false] index1136

private def index1138 : Formula × Formula := cutRight [false,false] index1136

private theorem indexEq1137 : cutSame index1137 := by
  decide +kernel

private def index1139 : Formula × Formula := cutLeft [false,false] index1138

private def index1140 : Formula × Formula := cutRight [false,false] index1138

private def index1141 : Formula × Formula := cutLeft [true] index1139

private def index1142 : Formula × Formula := cutRight [true] index1139

private theorem indexEq1141 : cutSame index1141 := by
  decide +kernel

private def index1143 : Formula × Formula := cutLeft [true] index1142

private def index1144 : Formula × Formula := cutRight [true] index1142

private theorem indexEq1143 : cutSame index1143 := by
  decide +kernel

private def index1145 : Formula × Formula := cutLeft [true] index1144

private def index1146 : Formula × Formula := cutRight [true] index1144

private theorem indexEq1145 : cutSame index1145 := by
  decide +kernel

private theorem indexEq1146 : cutSame index1146 := by
  decide +kernel

private theorem indexEq1144 : cutSame index1144 :=
  cutJoin [true] index1144 (by rfl) (by rfl) indexEq1145 indexEq1146

private theorem indexEq1142 : cutSame index1142 :=
  cutJoin [true] index1142 (by rfl) (by rfl) indexEq1143 indexEq1144

private theorem indexEq1139 : cutSame index1139 :=
  cutJoin [true] index1139 (by rfl) (by rfl) indexEq1141 indexEq1142

private theorem indexEq1140 : cutSame index1140 := by
  decide +kernel

private theorem indexEq1138 : cutSame index1138 :=
  cutJoin [false,false] index1138 (by rfl) (by rfl) indexEq1139 indexEq1140

private theorem indexEq1136 : cutSame index1136 :=
  cutJoin [false,false] index1136 (by rfl) (by rfl) indexEq1137 indexEq1138

private theorem indexEq1134 : cutSame index1134 :=
  cutJoin [false,false] index1134 (by rfl) (by rfl) indexEq1135 indexEq1136

private theorem indexEq1132 : cutSame index1132 :=
  cutJoin [false,false,true,false,false] index1132 (by rfl) (by rfl) indexEq1133 indexEq1134

private theorem indexEq1130 : cutSame index1130 :=
  cutJoin [false,false] index1130 (by rfl) (by rfl) indexEq1131 indexEq1132

private theorem indexEq1128 : cutSame index1128 :=
  cutJoin [false] index1128 (by rfl) (by rfl) indexEq1129 indexEq1130

private theorem indexEq1126 : cutSame index1126 :=
  cutJoin [true] index1126 (by rfl) (by rfl) indexEq1127 indexEq1128

private theorem indexEq1124 : cutSame index1124 :=
  cutJoin [true] index1124 (by rfl) (by rfl) indexEq1125 indexEq1126

private theorem indexEq1122 : cutSame index1122 :=
  cutJoin [true] index1122 (by rfl) (by rfl) indexEq1123 indexEq1124

private theorem indexEq1119 : cutSame index1119 :=
  cutJoin [true] index1119 (by rfl) (by rfl) indexEq1121 indexEq1122

private theorem indexEq1120 : cutSame index1120 := by
  decide +kernel

private theorem indexEq1118 : cutSame index1118 :=
  cutJoin [false,false] index1118 (by rfl) (by rfl) indexEq1119 indexEq1120

private theorem indexEq1116 : cutSame index1116 :=
  cutJoin [false,false] index1116 (by rfl) (by rfl) indexEq1117 indexEq1118

private theorem indexEq1114 : cutSame index1114 :=
  cutJoin [false,false] index1114 (by rfl) (by rfl) indexEq1115 indexEq1116

private theorem indexEq1112 : cutSame index1112 :=
  cutJoin [false,false,true,false,false] index1112 (by rfl) (by rfl) indexEq1113 indexEq1114

private theorem indexEq1110 : cutSame index1110 :=
  cutJoin [false,false] index1110 (by rfl) (by rfl) indexEq1111 indexEq1112

private theorem indexEq1040 : cutSame index1040 :=
  cutJoin [false,false] index1040 (by rfl) (by rfl) indexEq1109 indexEq1110

private theorem indexEq0994 : cutSame index0994 :=
  cutJoin [false,false] index0994 (by rfl) (by rfl) indexEq1039 indexEq1040

private theorem indexEq0991 : cutSame index0991 :=
  cutJoin [false,true,false,false,true,false,false] index0991 (by rfl) (by rfl) indexEq0993 indexEq0994

private theorem indexEq0992 : cutSame index0992 := by
  decide +kernel

private theorem indexEq0990 : cutSame index0990 :=
  cutJoin [false,false] index0990 (by rfl) (by rfl) indexEq0991 indexEq0992

private theorem indexEq0987 : cutSame index0987 :=
  cutJoin [false,true,false,false,true,false,false] index0987 (by rfl) (by rfl) indexEq0989 indexEq0990

private def index1147 : Formula × Formula := cutLeft [false,false,true,false,false,true,false,false] index0988

private def index1148 : Formula × Formula := cutRight [false,false,true,false,false,true,false,false] index0988

private theorem indexEq1147 : cutSame index1147 := by
  decide +kernel

private def index1149 : Formula × Formula := cutLeft [false,false] index1148

private def index1150 : Formula × Formula := cutRight [false,false] index1148

private def index1151 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1149

private def index1152 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1149

private theorem indexEq1151 : cutSame index1151 := by
  decide +kernel

private def index1153 : Formula × Formula := cutLeft [false,false] index1152

private def index1154 : Formula × Formula := cutRight [false,false] index1152

private def index1155 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1153

private def index1156 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1153

private def index1157 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1155

private def index1158 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1155

private def index1159 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1157

private def index1160 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1157

private def index1161 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1159

private def index1162 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1159

private theorem indexEq1161 : cutSame index1161 := by
  decide +kernel

private def index1163 : Formula × Formula := cutLeft [false,false] index1162

private def index1164 : Formula × Formula := cutRight [false,false] index1162

private theorem indexEq1163 : cutSame index1163 := by
  decide +kernel

private def index1165 : Formula × Formula := cutLeft [false,false] index1164

private def index1166 : Formula × Formula := cutRight [false,false] index1164

private theorem indexEq1165 : cutSame index1165 := by
  decide +kernel

private def index1167 : Formula × Formula := cutLeft [false,false] index1166

private def index1168 : Formula × Formula := cutRight [false,false] index1166

private theorem indexEq1167 : cutSame index1167 := by
  decide +kernel

private def index1169 : Formula × Formula := cutLeft [false,false,true,false,false] index1168

private def index1170 : Formula × Formula := cutRight [false,false,true,false,false] index1168

private theorem indexEq1169 : cutSame index1169 := by
  decide +kernel

private def index1171 : Formula × Formula := cutLeft [false,false] index1170

private def index1172 : Formula × Formula := cutRight [false,false] index1170

private theorem indexEq1171 : cutSame index1171 := by
  decide +kernel

private def index1173 : Formula × Formula := cutLeft [false,false] index1172

private def index1174 : Formula × Formula := cutRight [false,false] index1172

private theorem indexEq1173 : cutSame index1173 := by
  decide +kernel

private def index1175 : Formula × Formula := cutLeft [false,false] index1174

private def index1176 : Formula × Formula := cutRight [false,false] index1174

private def index1177 : Formula × Formula := cutLeft [true] index1175

private def index1178 : Formula × Formula := cutRight [true] index1175

private theorem indexEq1177 : cutSame index1177 := by
  decide +kernel

private def index1179 : Formula × Formula := cutLeft [true] index1178

private def index1180 : Formula × Formula := cutRight [true] index1178

private theorem indexEq1179 : cutSame index1179 := by
  decide +kernel

private def index1181 : Formula × Formula := cutLeft [true] index1180

private def index1182 : Formula × Formula := cutRight [true] index1180

private theorem indexEq1181 : cutSame index1181 := by
  decide +kernel

private def index1183 : Formula × Formula := cutLeft [true] index1182

private def index1184 : Formula × Formula := cutRight [true] index1182

private theorem indexEq1183 : cutSame index1183 := by
  decide +kernel

private def index1185 : Formula × Formula := cutLeft [false] index1184

private def index1186 : Formula × Formula := cutRight [false] index1184

private theorem indexEq1185 : cutSame index1185 := by
  decide +kernel

private def index1187 : Formula × Formula := cutLeft [false,false] index1186

private def index1188 : Formula × Formula := cutRight [false,false] index1186

private theorem indexEq1187 : cutSame index1187 := by
  decide +kernel

private def index1189 : Formula × Formula := cutLeft [false,false,true,false,false] index1188

private def index1190 : Formula × Formula := cutRight [false,false,true,false,false] index1188

private theorem indexEq1189 : cutSame index1189 := by
  decide +kernel

private def index1191 : Formula × Formula := cutLeft [false,false] index1190

private def index1192 : Formula × Formula := cutRight [false,false] index1190

private theorem indexEq1191 : cutSame index1191 := by
  decide +kernel

private def index1193 : Formula × Formula := cutLeft [false,false] index1192

private def index1194 : Formula × Formula := cutRight [false,false] index1192

private theorem indexEq1193 : cutSame index1193 := by
  decide +kernel

private def index1195 : Formula × Formula := cutLeft [false,false] index1194

private def index1196 : Formula × Formula := cutRight [false,false] index1194

private def index1197 : Formula × Formula := cutLeft [true] index1195

private def index1198 : Formula × Formula := cutRight [true] index1195

private theorem indexEq1197 : cutSame index1197 := by
  decide +kernel

private def index1199 : Formula × Formula := cutLeft [true] index1198

private def index1200 : Formula × Formula := cutRight [true] index1198

private theorem indexEq1199 : cutSame index1199 := by
  decide +kernel

private def index1201 : Formula × Formula := cutLeft [true] index1200

private def index1202 : Formula × Formula := cutRight [true] index1200

private theorem indexEq1201 : cutSame index1201 := by
  decide +kernel

private theorem indexEq1202 : cutSame index1202 := by
  decide +kernel

private theorem indexEq1200 : cutSame index1200 :=
  cutJoin [true] index1200 (by rfl) (by rfl) indexEq1201 indexEq1202

private theorem indexEq1198 : cutSame index1198 :=
  cutJoin [true] index1198 (by rfl) (by rfl) indexEq1199 indexEq1200

private theorem indexEq1195 : cutSame index1195 :=
  cutJoin [true] index1195 (by rfl) (by rfl) indexEq1197 indexEq1198

private theorem indexEq1196 : cutSame index1196 := by
  decide +kernel

private theorem indexEq1194 : cutSame index1194 :=
  cutJoin [false,false] index1194 (by rfl) (by rfl) indexEq1195 indexEq1196

private theorem indexEq1192 : cutSame index1192 :=
  cutJoin [false,false] index1192 (by rfl) (by rfl) indexEq1193 indexEq1194

private theorem indexEq1190 : cutSame index1190 :=
  cutJoin [false,false] index1190 (by rfl) (by rfl) indexEq1191 indexEq1192

private theorem indexEq1188 : cutSame index1188 :=
  cutJoin [false,false,true,false,false] index1188 (by rfl) (by rfl) indexEq1189 indexEq1190

private theorem indexEq1186 : cutSame index1186 :=
  cutJoin [false,false] index1186 (by rfl) (by rfl) indexEq1187 indexEq1188

private theorem indexEq1184 : cutSame index1184 :=
  cutJoin [false] index1184 (by rfl) (by rfl) indexEq1185 indexEq1186

private theorem indexEq1182 : cutSame index1182 :=
  cutJoin [true] index1182 (by rfl) (by rfl) indexEq1183 indexEq1184

private theorem indexEq1180 : cutSame index1180 :=
  cutJoin [true] index1180 (by rfl) (by rfl) indexEq1181 indexEq1182

private theorem indexEq1178 : cutSame index1178 :=
  cutJoin [true] index1178 (by rfl) (by rfl) indexEq1179 indexEq1180

private theorem indexEq1175 : cutSame index1175 :=
  cutJoin [true] index1175 (by rfl) (by rfl) indexEq1177 indexEq1178

private theorem indexEq1176 : cutSame index1176 := by
  decide +kernel

private theorem indexEq1174 : cutSame index1174 :=
  cutJoin [false,false] index1174 (by rfl) (by rfl) indexEq1175 indexEq1176

private theorem indexEq1172 : cutSame index1172 :=
  cutJoin [false,false] index1172 (by rfl) (by rfl) indexEq1173 indexEq1174

private theorem indexEq1170 : cutSame index1170 :=
  cutJoin [false,false] index1170 (by rfl) (by rfl) indexEq1171 indexEq1172

private theorem indexEq1168 : cutSame index1168 :=
  cutJoin [false,false,true,false,false] index1168 (by rfl) (by rfl) indexEq1169 indexEq1170

private theorem indexEq1166 : cutSame index1166 :=
  cutJoin [false,false] index1166 (by rfl) (by rfl) indexEq1167 indexEq1168

private theorem indexEq1164 : cutSame index1164 :=
  cutJoin [false,false] index1164 (by rfl) (by rfl) indexEq1165 indexEq1166

private theorem indexEq1162 : cutSame index1162 :=
  cutJoin [false,false] index1162 (by rfl) (by rfl) indexEq1163 indexEq1164

private theorem indexEq1159 : cutSame index1159 :=
  cutJoin [false,true,false,false,true,false,false] index1159 (by rfl) (by rfl) indexEq1161 indexEq1162

private theorem indexEq1160 : cutSame index1160 := by
  decide +kernel

private theorem indexEq1157 : cutSame index1157 :=
  cutJoin [false,true,false,false,true,false,false] index1157 (by rfl) (by rfl) indexEq1159 indexEq1160

private def index1203 : Formula × Formula := cutLeft [false,false] index1158

private def index1204 : Formula × Formula := cutRight [false,false] index1158

private def index1205 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1203

private def index1206 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1203

private theorem indexEq1205 : cutSame index1205 := by
  decide +kernel

private def index1207 : Formula × Formula := cutLeft [false,false] index1206

private def index1208 : Formula × Formula := cutRight [false,false] index1206

private def index1209 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1207

private def index1210 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1207

private def index1211 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1209

private def index1212 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1209

private theorem indexEq1211 : cutSame index1211 := by
  decide +kernel

private def index1213 : Formula × Formula := cutLeft [false,false] index1212

private def index1214 : Formula × Formula := cutRight [false,false] index1212

private theorem indexEq1213 : cutSame index1213 := by
  decide +kernel

private def index1215 : Formula × Formula := cutLeft [false,false] index1214

private def index1216 : Formula × Formula := cutRight [false,false] index1214

private theorem indexEq1215 : cutSame index1215 := by
  decide +kernel

private def index1217 : Formula × Formula := cutLeft [false,false] index1216

private def index1218 : Formula × Formula := cutRight [false,false] index1216

private theorem indexEq1217 : cutSame index1217 := by
  decide +kernel

private def index1219 : Formula × Formula := cutLeft [false,false,true,false,false] index1218

private def index1220 : Formula × Formula := cutRight [false,false,true,false,false] index1218

private theorem indexEq1219 : cutSame index1219 := by
  decide +kernel

private def index1221 : Formula × Formula := cutLeft [false,false] index1220

private def index1222 : Formula × Formula := cutRight [false,false] index1220

private theorem indexEq1221 : cutSame index1221 := by
  decide +kernel

private def index1223 : Formula × Formula := cutLeft [false,false] index1222

private def index1224 : Formula × Formula := cutRight [false,false] index1222

private theorem indexEq1223 : cutSame index1223 := by
  decide +kernel

private def index1225 : Formula × Formula := cutLeft [false,false] index1224

private def index1226 : Formula × Formula := cutRight [false,false] index1224

private def index1227 : Formula × Formula := cutLeft [true] index1225

private def index1228 : Formula × Formula := cutRight [true] index1225

private theorem indexEq1227 : cutSame index1227 := by
  decide +kernel

private def index1229 : Formula × Formula := cutLeft [true] index1228

private def index1230 : Formula × Formula := cutRight [true] index1228

private theorem indexEq1229 : cutSame index1229 := by
  decide +kernel

private def index1231 : Formula × Formula := cutLeft [true] index1230

private def index1232 : Formula × Formula := cutRight [true] index1230

private theorem indexEq1231 : cutSame index1231 := by
  decide +kernel

private def index1233 : Formula × Formula := cutLeft [true] index1232

private def index1234 : Formula × Formula := cutRight [true] index1232

private theorem indexEq1233 : cutSame index1233 := by
  decide +kernel

private def index1235 : Formula × Formula := cutLeft [false] index1234

private def index1236 : Formula × Formula := cutRight [false] index1234

private theorem indexEq1235 : cutSame index1235 := by
  decide +kernel

private def index1237 : Formula × Formula := cutLeft [false,false] index1236

private def index1238 : Formula × Formula := cutRight [false,false] index1236

private theorem indexEq1237 : cutSame index1237 := by
  decide +kernel

private def index1239 : Formula × Formula := cutLeft [false,false,true,false,false] index1238

private def index1240 : Formula × Formula := cutRight [false,false,true,false,false] index1238

private theorem indexEq1239 : cutSame index1239 := by
  decide +kernel

private def index1241 : Formula × Formula := cutLeft [false,false] index1240

private def index1242 : Formula × Formula := cutRight [false,false] index1240

private theorem indexEq1241 : cutSame index1241 := by
  decide +kernel

private def index1243 : Formula × Formula := cutLeft [false,false] index1242

private def index1244 : Formula × Formula := cutRight [false,false] index1242

private theorem indexEq1243 : cutSame index1243 := by
  decide +kernel

private def index1245 : Formula × Formula := cutLeft [false,false] index1244

private def index1246 : Formula × Formula := cutRight [false,false] index1244

private def index1247 : Formula × Formula := cutLeft [true] index1245

private def index1248 : Formula × Formula := cutRight [true] index1245

private theorem indexEq1247 : cutSame index1247 := by
  decide +kernel

private def index1249 : Formula × Formula := cutLeft [true] index1248

private def index1250 : Formula × Formula := cutRight [true] index1248

private theorem indexEq1249 : cutSame index1249 := by
  decide +kernel

private def index1251 : Formula × Formula := cutLeft [true] index1250

private def index1252 : Formula × Formula := cutRight [true] index1250

private theorem indexEq1251 : cutSame index1251 := by
  decide +kernel

private theorem indexEq1252 : cutSame index1252 := by
  decide +kernel

private theorem indexEq1250 : cutSame index1250 :=
  cutJoin [true] index1250 (by rfl) (by rfl) indexEq1251 indexEq1252

private theorem indexEq1248 : cutSame index1248 :=
  cutJoin [true] index1248 (by rfl) (by rfl) indexEq1249 indexEq1250

private theorem indexEq1245 : cutSame index1245 :=
  cutJoin [true] index1245 (by rfl) (by rfl) indexEq1247 indexEq1248

private theorem indexEq1246 : cutSame index1246 := by
  decide +kernel

private theorem indexEq1244 : cutSame index1244 :=
  cutJoin [false,false] index1244 (by rfl) (by rfl) indexEq1245 indexEq1246

private theorem indexEq1242 : cutSame index1242 :=
  cutJoin [false,false] index1242 (by rfl) (by rfl) indexEq1243 indexEq1244

private theorem indexEq1240 : cutSame index1240 :=
  cutJoin [false,false] index1240 (by rfl) (by rfl) indexEq1241 indexEq1242

private theorem indexEq1238 : cutSame index1238 :=
  cutJoin [false,false,true,false,false] index1238 (by rfl) (by rfl) indexEq1239 indexEq1240

private theorem indexEq1236 : cutSame index1236 :=
  cutJoin [false,false] index1236 (by rfl) (by rfl) indexEq1237 indexEq1238

private theorem indexEq1234 : cutSame index1234 :=
  cutJoin [false] index1234 (by rfl) (by rfl) indexEq1235 indexEq1236

private theorem indexEq1232 : cutSame index1232 :=
  cutJoin [true] index1232 (by rfl) (by rfl) indexEq1233 indexEq1234

private theorem indexEq1230 : cutSame index1230 :=
  cutJoin [true] index1230 (by rfl) (by rfl) indexEq1231 indexEq1232

private theorem indexEq1228 : cutSame index1228 :=
  cutJoin [true] index1228 (by rfl) (by rfl) indexEq1229 indexEq1230

private theorem indexEq1225 : cutSame index1225 :=
  cutJoin [true] index1225 (by rfl) (by rfl) indexEq1227 indexEq1228

private theorem indexEq1226 : cutSame index1226 := by
  decide +kernel

private theorem indexEq1224 : cutSame index1224 :=
  cutJoin [false,false] index1224 (by rfl) (by rfl) indexEq1225 indexEq1226

private theorem indexEq1222 : cutSame index1222 :=
  cutJoin [false,false] index1222 (by rfl) (by rfl) indexEq1223 indexEq1224

private theorem indexEq1220 : cutSame index1220 :=
  cutJoin [false,false] index1220 (by rfl) (by rfl) indexEq1221 indexEq1222

private theorem indexEq1218 : cutSame index1218 :=
  cutJoin [false,false,true,false,false] index1218 (by rfl) (by rfl) indexEq1219 indexEq1220

private theorem indexEq1216 : cutSame index1216 :=
  cutJoin [false,false] index1216 (by rfl) (by rfl) indexEq1217 indexEq1218

private theorem indexEq1214 : cutSame index1214 :=
  cutJoin [false,false] index1214 (by rfl) (by rfl) indexEq1215 indexEq1216

private theorem indexEq1212 : cutSame index1212 :=
  cutJoin [false,false] index1212 (by rfl) (by rfl) indexEq1213 indexEq1214

private theorem indexEq1209 : cutSame index1209 :=
  cutJoin [false,true,false,false,true,false,false] index1209 (by rfl) (by rfl) indexEq1211 indexEq1212

private def index1253 : Formula × Formula := cutLeft [false,false] index1210

private def index1254 : Formula × Formula := cutRight [false,false] index1210

private theorem indexEq1253 : cutSame index1253 := by
  decide +kernel

private def index1255 : Formula × Formula := cutLeft [false,false] index1254

private def index1256 : Formula × Formula := cutRight [false,false] index1254

private theorem indexEq1255 : cutSame index1255 := by
  decide +kernel

private def index1257 : Formula × Formula := cutLeft [false,false] index1256

private def index1258 : Formula × Formula := cutRight [false,false] index1256

private theorem indexEq1257 : cutSame index1257 := by
  decide +kernel

private def index1259 : Formula × Formula := cutLeft [false,false,true,false,false] index1258

private def index1260 : Formula × Formula := cutRight [false,false,true,false,false] index1258

private theorem indexEq1259 : cutSame index1259 := by
  decide +kernel

private def index1261 : Formula × Formula := cutLeft [false,false] index1260

private def index1262 : Formula × Formula := cutRight [false,false] index1260

private theorem indexEq1261 : cutSame index1261 := by
  decide +kernel

private def index1263 : Formula × Formula := cutLeft [false,false] index1262

private def index1264 : Formula × Formula := cutRight [false,false] index1262

private theorem indexEq1263 : cutSame index1263 := by
  decide +kernel

private def index1265 : Formula × Formula := cutLeft [false,false] index1264

private def index1266 : Formula × Formula := cutRight [false,false] index1264

private def index1267 : Formula × Formula := cutLeft [true] index1265

private def index1268 : Formula × Formula := cutRight [true] index1265

private theorem indexEq1267 : cutSame index1267 := by
  decide +kernel

private def index1269 : Formula × Formula := cutLeft [true] index1268

private def index1270 : Formula × Formula := cutRight [true] index1268

private theorem indexEq1269 : cutSame index1269 := by
  decide +kernel

private def index1271 : Formula × Formula := cutLeft [true] index1270

private def index1272 : Formula × Formula := cutRight [true] index1270

private theorem indexEq1271 : cutSame index1271 := by
  decide +kernel

private theorem indexEq1272 : cutSame index1272 := by
  decide +kernel

private theorem indexEq1270 : cutSame index1270 :=
  cutJoin [true] index1270 (by rfl) (by rfl) indexEq1271 indexEq1272

private theorem indexEq1268 : cutSame index1268 :=
  cutJoin [true] index1268 (by rfl) (by rfl) indexEq1269 indexEq1270

private theorem indexEq1265 : cutSame index1265 :=
  cutJoin [true] index1265 (by rfl) (by rfl) indexEq1267 indexEq1268

private theorem indexEq1266 : cutSame index1266 := by
  decide +kernel

private theorem indexEq1264 : cutSame index1264 :=
  cutJoin [false,false] index1264 (by rfl) (by rfl) indexEq1265 indexEq1266

private theorem indexEq1262 : cutSame index1262 :=
  cutJoin [false,false] index1262 (by rfl) (by rfl) indexEq1263 indexEq1264

private theorem indexEq1260 : cutSame index1260 :=
  cutJoin [false,false] index1260 (by rfl) (by rfl) indexEq1261 indexEq1262

private theorem indexEq1258 : cutSame index1258 :=
  cutJoin [false,false,true,false,false] index1258 (by rfl) (by rfl) indexEq1259 indexEq1260

private theorem indexEq1256 : cutSame index1256 :=
  cutJoin [false,false] index1256 (by rfl) (by rfl) indexEq1257 indexEq1258

private theorem indexEq1254 : cutSame index1254 :=
  cutJoin [false,false] index1254 (by rfl) (by rfl) indexEq1255 indexEq1256

private theorem indexEq1210 : cutSame index1210 :=
  cutJoin [false,false] index1210 (by rfl) (by rfl) indexEq1253 indexEq1254

private theorem indexEq1207 : cutSame index1207 :=
  cutJoin [false,true,false,false,true,false,false] index1207 (by rfl) (by rfl) indexEq1209 indexEq1210

private theorem indexEq1208 : cutSame index1208 := by
  decide +kernel

private theorem indexEq1206 : cutSame index1206 :=
  cutJoin [false,false] index1206 (by rfl) (by rfl) indexEq1207 indexEq1208

private theorem indexEq1203 : cutSame index1203 :=
  cutJoin [false,true,false,false,true,false,false] index1203 (by rfl) (by rfl) indexEq1205 indexEq1206

private def index1273 : Formula × Formula := cutLeft [false,false] index1204

private def index1274 : Formula × Formula := cutRight [false,false] index1204

private theorem indexEq1273 : cutSame index1273 := by
  decide +kernel

private def index1275 : Formula × Formula := cutLeft [false,false] index1274

private def index1276 : Formula × Formula := cutRight [false,false] index1274

private theorem indexEq1275 : cutSame index1275 := by
  decide +kernel

private def index1277 : Formula × Formula := cutLeft [false,false,true,false,false] index1276

private def index1278 : Formula × Formula := cutRight [false,false,true,false,false] index1276

private theorem indexEq1277 : cutSame index1277 := by
  decide +kernel

private def index1279 : Formula × Formula := cutLeft [false,false] index1278

private def index1280 : Formula × Formula := cutRight [false,false] index1278

private theorem indexEq1279 : cutSame index1279 := by
  decide +kernel

private def index1281 : Formula × Formula := cutLeft [false,false] index1280

private def index1282 : Formula × Formula := cutRight [false,false] index1280

private theorem indexEq1281 : cutSame index1281 := by
  decide +kernel

private def index1283 : Formula × Formula := cutLeft [false,false] index1282

private def index1284 : Formula × Formula := cutRight [false,false] index1282

private def index1285 : Formula × Formula := cutLeft [true] index1283

private def index1286 : Formula × Formula := cutRight [true] index1283

private theorem indexEq1285 : cutSame index1285 := by
  decide +kernel

private def index1287 : Formula × Formula := cutLeft [true] index1286

private def index1288 : Formula × Formula := cutRight [true] index1286

private theorem indexEq1287 : cutSame index1287 := by
  decide +kernel

private def index1289 : Formula × Formula := cutLeft [true] index1288

private def index1290 : Formula × Formula := cutRight [true] index1288

private theorem indexEq1289 : cutSame index1289 := by
  decide +kernel

private def index1291 : Formula × Formula := cutLeft [true] index1290

private def index1292 : Formula × Formula := cutRight [true] index1290

private theorem indexEq1291 : cutSame index1291 := by
  decide +kernel

private def index1293 : Formula × Formula := cutLeft [false] index1292

private def index1294 : Formula × Formula := cutRight [false] index1292

private theorem indexEq1293 : cutSame index1293 := by
  decide +kernel

private def index1295 : Formula × Formula := cutLeft [false,false] index1294

private def index1296 : Formula × Formula := cutRight [false,false] index1294

private theorem indexEq1295 : cutSame index1295 := by
  decide +kernel

private def index1297 : Formula × Formula := cutLeft [false,false,true,false,false] index1296

private def index1298 : Formula × Formula := cutRight [false,false,true,false,false] index1296

private theorem indexEq1297 : cutSame index1297 := by
  decide +kernel

private def index1299 : Formula × Formula := cutLeft [false,false] index1298

private def index1300 : Formula × Formula := cutRight [false,false] index1298

private theorem indexEq1299 : cutSame index1299 := by
  decide +kernel

private def index1301 : Formula × Formula := cutLeft [false,false] index1300

private def index1302 : Formula × Formula := cutRight [false,false] index1300

private theorem indexEq1301 : cutSame index1301 := by
  decide +kernel

private def index1303 : Formula × Formula := cutLeft [false,false] index1302

private def index1304 : Formula × Formula := cutRight [false,false] index1302

private def index1305 : Formula × Formula := cutLeft [true] index1303

private def index1306 : Formula × Formula := cutRight [true] index1303

private theorem indexEq1305 : cutSame index1305 := by
  decide +kernel

private def index1307 : Formula × Formula := cutLeft [true] index1306

private def index1308 : Formula × Formula := cutRight [true] index1306

private theorem indexEq1307 : cutSame index1307 := by
  decide +kernel

private def index1309 : Formula × Formula := cutLeft [true] index1308

private def index1310 : Formula × Formula := cutRight [true] index1308

private theorem indexEq1309 : cutSame index1309 := by
  decide +kernel

private theorem indexEq1310 : cutSame index1310 := by
  decide +kernel

private theorem indexEq1308 : cutSame index1308 :=
  cutJoin [true] index1308 (by rfl) (by rfl) indexEq1309 indexEq1310

private theorem indexEq1306 : cutSame index1306 :=
  cutJoin [true] index1306 (by rfl) (by rfl) indexEq1307 indexEq1308

private theorem indexEq1303 : cutSame index1303 :=
  cutJoin [true] index1303 (by rfl) (by rfl) indexEq1305 indexEq1306

private theorem indexEq1304 : cutSame index1304 := by
  decide +kernel

private theorem indexEq1302 : cutSame index1302 :=
  cutJoin [false,false] index1302 (by rfl) (by rfl) indexEq1303 indexEq1304

private theorem indexEq1300 : cutSame index1300 :=
  cutJoin [false,false] index1300 (by rfl) (by rfl) indexEq1301 indexEq1302

private theorem indexEq1298 : cutSame index1298 :=
  cutJoin [false,false] index1298 (by rfl) (by rfl) indexEq1299 indexEq1300

private theorem indexEq1296 : cutSame index1296 :=
  cutJoin [false,false,true,false,false] index1296 (by rfl) (by rfl) indexEq1297 indexEq1298

private theorem indexEq1294 : cutSame index1294 :=
  cutJoin [false,false] index1294 (by rfl) (by rfl) indexEq1295 indexEq1296

private theorem indexEq1292 : cutSame index1292 :=
  cutJoin [false] index1292 (by rfl) (by rfl) indexEq1293 indexEq1294

private theorem indexEq1290 : cutSame index1290 :=
  cutJoin [true] index1290 (by rfl) (by rfl) indexEq1291 indexEq1292

private theorem indexEq1288 : cutSame index1288 :=
  cutJoin [true] index1288 (by rfl) (by rfl) indexEq1289 indexEq1290

private theorem indexEq1286 : cutSame index1286 :=
  cutJoin [true] index1286 (by rfl) (by rfl) indexEq1287 indexEq1288

private theorem indexEq1283 : cutSame index1283 :=
  cutJoin [true] index1283 (by rfl) (by rfl) indexEq1285 indexEq1286

private theorem indexEq1284 : cutSame index1284 := by
  decide +kernel

private theorem indexEq1282 : cutSame index1282 :=
  cutJoin [false,false] index1282 (by rfl) (by rfl) indexEq1283 indexEq1284

private theorem indexEq1280 : cutSame index1280 :=
  cutJoin [false,false] index1280 (by rfl) (by rfl) indexEq1281 indexEq1282

private theorem indexEq1278 : cutSame index1278 :=
  cutJoin [false,false] index1278 (by rfl) (by rfl) indexEq1279 indexEq1280

private theorem indexEq1276 : cutSame index1276 :=
  cutJoin [false,false,true,false,false] index1276 (by rfl) (by rfl) indexEq1277 indexEq1278

private theorem indexEq1274 : cutSame index1274 :=
  cutJoin [false,false] index1274 (by rfl) (by rfl) indexEq1275 indexEq1276

private theorem indexEq1204 : cutSame index1204 :=
  cutJoin [false,false] index1204 (by rfl) (by rfl) indexEq1273 indexEq1274

private theorem indexEq1158 : cutSame index1158 :=
  cutJoin [false,false] index1158 (by rfl) (by rfl) indexEq1203 indexEq1204

private theorem indexEq1155 : cutSame index1155 :=
  cutJoin [false,true,false,false,true,false,false] index1155 (by rfl) (by rfl) indexEq1157 indexEq1158

private def index1311 : Formula × Formula := cutLeft [false,false] index1156

private def index1312 : Formula × Formula := cutRight [false,false] index1156

private def index1313 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1311

private def index1314 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1311

private theorem indexEq1313 : cutSame index1313 := by
  decide +kernel

private def index1315 : Formula × Formula := cutLeft [false,false] index1314

private def index1316 : Formula × Formula := cutRight [false,false] index1314

private def index1317 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1315

private def index1318 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1315

private def index1319 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1317

private def index1320 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1317

private def index1321 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1319

private def index1322 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1319

private theorem indexEq1321 : cutSame index1321 := by
  decide +kernel

private def index1323 : Formula × Formula := cutLeft [false,false] index1322

private def index1324 : Formula × Formula := cutRight [false,false] index1322

private theorem indexEq1323 : cutSame index1323 := by
  decide +kernel

private def index1325 : Formula × Formula := cutLeft [false,false] index1324

private def index1326 : Formula × Formula := cutRight [false,false] index1324

private theorem indexEq1325 : cutSame index1325 := by
  decide +kernel

private def index1327 : Formula × Formula := cutLeft [false,false] index1326

private def index1328 : Formula × Formula := cutRight [false,false] index1326

private theorem indexEq1327 : cutSame index1327 := by
  decide +kernel

private def index1329 : Formula × Formula := cutLeft [false,false,true,false,false] index1328

private def index1330 : Formula × Formula := cutRight [false,false,true,false,false] index1328

private theorem indexEq1329 : cutSame index1329 := by
  decide +kernel

private def index1331 : Formula × Formula := cutLeft [false,false] index1330

private def index1332 : Formula × Formula := cutRight [false,false] index1330

private theorem indexEq1331 : cutSame index1331 := by
  decide +kernel

private def index1333 : Formula × Formula := cutLeft [false,false] index1332

private def index1334 : Formula × Formula := cutRight [false,false] index1332

private theorem indexEq1333 : cutSame index1333 := by
  decide +kernel

private def index1335 : Formula × Formula := cutLeft [false,false] index1334

private def index1336 : Formula × Formula := cutRight [false,false] index1334

private def index1337 : Formula × Formula := cutLeft [true] index1335

private def index1338 : Formula × Formula := cutRight [true] index1335

private theorem indexEq1337 : cutSame index1337 := by
  decide +kernel

private def index1339 : Formula × Formula := cutLeft [true] index1338

private def index1340 : Formula × Formula := cutRight [true] index1338

private theorem indexEq1339 : cutSame index1339 := by
  decide +kernel

private def index1341 : Formula × Formula := cutLeft [true] index1340

private def index1342 : Formula × Formula := cutRight [true] index1340

private theorem indexEq1341 : cutSame index1341 := by
  decide +kernel

private def index1343 : Formula × Formula := cutLeft [true] index1342

private def index1344 : Formula × Formula := cutRight [true] index1342

private theorem indexEq1343 : cutSame index1343 := by
  decide +kernel

private def index1345 : Formula × Formula := cutLeft [false] index1344

private def index1346 : Formula × Formula := cutRight [false] index1344

private theorem indexEq1345 : cutSame index1345 := by
  decide +kernel

private def index1347 : Formula × Formula := cutLeft [false,false] index1346

private def index1348 : Formula × Formula := cutRight [false,false] index1346

private theorem indexEq1347 : cutSame index1347 := by
  decide +kernel

private def index1349 : Formula × Formula := cutLeft [false,false,true,false,false] index1348

private def index1350 : Formula × Formula := cutRight [false,false,true,false,false] index1348

private theorem indexEq1349 : cutSame index1349 := by
  decide +kernel

private def index1351 : Formula × Formula := cutLeft [false,false] index1350

private def index1352 : Formula × Formula := cutRight [false,false] index1350

private theorem indexEq1351 : cutSame index1351 := by
  decide +kernel

private def index1353 : Formula × Formula := cutLeft [false,false] index1352

private def index1354 : Formula × Formula := cutRight [false,false] index1352

private theorem indexEq1353 : cutSame index1353 := by
  decide +kernel

private def index1355 : Formula × Formula := cutLeft [false,false] index1354

private def index1356 : Formula × Formula := cutRight [false,false] index1354

private def index1357 : Formula × Formula := cutLeft [true] index1355

private def index1358 : Formula × Formula := cutRight [true] index1355

private theorem indexEq1357 : cutSame index1357 := by
  decide +kernel

private def index1359 : Formula × Formula := cutLeft [true] index1358

private def index1360 : Formula × Formula := cutRight [true] index1358

private theorem indexEq1359 : cutSame index1359 := by
  decide +kernel

private def index1361 : Formula × Formula := cutLeft [true] index1360

private def index1362 : Formula × Formula := cutRight [true] index1360

private theorem indexEq1361 : cutSame index1361 := by
  decide +kernel

private theorem indexEq1362 : cutSame index1362 := by
  decide +kernel

private theorem indexEq1360 : cutSame index1360 :=
  cutJoin [true] index1360 (by rfl) (by rfl) indexEq1361 indexEq1362

private theorem indexEq1358 : cutSame index1358 :=
  cutJoin [true] index1358 (by rfl) (by rfl) indexEq1359 indexEq1360

private theorem indexEq1355 : cutSame index1355 :=
  cutJoin [true] index1355 (by rfl) (by rfl) indexEq1357 indexEq1358

private theorem indexEq1356 : cutSame index1356 := by
  decide +kernel

private theorem indexEq1354 : cutSame index1354 :=
  cutJoin [false,false] index1354 (by rfl) (by rfl) indexEq1355 indexEq1356

private theorem indexEq1352 : cutSame index1352 :=
  cutJoin [false,false] index1352 (by rfl) (by rfl) indexEq1353 indexEq1354

private theorem indexEq1350 : cutSame index1350 :=
  cutJoin [false,false] index1350 (by rfl) (by rfl) indexEq1351 indexEq1352

private theorem indexEq1348 : cutSame index1348 :=
  cutJoin [false,false,true,false,false] index1348 (by rfl) (by rfl) indexEq1349 indexEq1350

private theorem indexEq1346 : cutSame index1346 :=
  cutJoin [false,false] index1346 (by rfl) (by rfl) indexEq1347 indexEq1348

private theorem indexEq1344 : cutSame index1344 :=
  cutJoin [false] index1344 (by rfl) (by rfl) indexEq1345 indexEq1346

private theorem indexEq1342 : cutSame index1342 :=
  cutJoin [true] index1342 (by rfl) (by rfl) indexEq1343 indexEq1344

private theorem indexEq1340 : cutSame index1340 :=
  cutJoin [true] index1340 (by rfl) (by rfl) indexEq1341 indexEq1342

private theorem indexEq1338 : cutSame index1338 :=
  cutJoin [true] index1338 (by rfl) (by rfl) indexEq1339 indexEq1340

private theorem indexEq1335 : cutSame index1335 :=
  cutJoin [true] index1335 (by rfl) (by rfl) indexEq1337 indexEq1338

private theorem indexEq1336 : cutSame index1336 := by
  decide +kernel

private theorem indexEq1334 : cutSame index1334 :=
  cutJoin [false,false] index1334 (by rfl) (by rfl) indexEq1335 indexEq1336

private theorem indexEq1332 : cutSame index1332 :=
  cutJoin [false,false] index1332 (by rfl) (by rfl) indexEq1333 indexEq1334

private theorem indexEq1330 : cutSame index1330 :=
  cutJoin [false,false] index1330 (by rfl) (by rfl) indexEq1331 indexEq1332

private theorem indexEq1328 : cutSame index1328 :=
  cutJoin [false,false,true,false,false] index1328 (by rfl) (by rfl) indexEq1329 indexEq1330

private theorem indexEq1326 : cutSame index1326 :=
  cutJoin [false,false] index1326 (by rfl) (by rfl) indexEq1327 indexEq1328

private theorem indexEq1324 : cutSame index1324 :=
  cutJoin [false,false] index1324 (by rfl) (by rfl) indexEq1325 indexEq1326

private theorem indexEq1322 : cutSame index1322 :=
  cutJoin [false,false] index1322 (by rfl) (by rfl) indexEq1323 indexEq1324

private theorem indexEq1319 : cutSame index1319 :=
  cutJoin [false,true,false,false,true,false,false] index1319 (by rfl) (by rfl) indexEq1321 indexEq1322

private theorem indexEq1320 : cutSame index1320 := by
  decide +kernel

private theorem indexEq1317 : cutSame index1317 :=
  cutJoin [false,true,false,false,true,false,false] index1317 (by rfl) (by rfl) indexEq1319 indexEq1320

private def index1363 : Formula × Formula := cutLeft [false,false] index1318

private def index1364 : Formula × Formula := cutRight [false,false] index1318

private theorem indexEq1363 : cutSame index1363 := by
  decide +kernel

private def index1365 : Formula × Formula := cutLeft [false,false] index1364

private def index1366 : Formula × Formula := cutRight [false,false] index1364

private theorem indexEq1365 : cutSame index1365 := by
  decide +kernel

private def index1367 : Formula × Formula := cutLeft [false,false] index1366

private def index1368 : Formula × Formula := cutRight [false,false] index1366

private theorem indexEq1367 : cutSame index1367 := by
  decide +kernel

private def index1369 : Formula × Formula := cutLeft [false,false,true,false,false] index1368

private def index1370 : Formula × Formula := cutRight [false,false,true,false,false] index1368

private theorem indexEq1369 : cutSame index1369 := by
  decide +kernel

private def index1371 : Formula × Formula := cutLeft [false,false] index1370

private def index1372 : Formula × Formula := cutRight [false,false] index1370

private theorem indexEq1371 : cutSame index1371 := by
  decide +kernel

private def index1373 : Formula × Formula := cutLeft [false,false] index1372

private def index1374 : Formula × Formula := cutRight [false,false] index1372

private theorem indexEq1373 : cutSame index1373 := by
  decide +kernel

private def index1375 : Formula × Formula := cutLeft [false,false] index1374

private def index1376 : Formula × Formula := cutRight [false,false] index1374

private def index1377 : Formula × Formula := cutLeft [true] index1375

private def index1378 : Formula × Formula := cutRight [true] index1375

private theorem indexEq1377 : cutSame index1377 := by
  decide +kernel

private def index1379 : Formula × Formula := cutLeft [true] index1378

private def index1380 : Formula × Formula := cutRight [true] index1378

private theorem indexEq1379 : cutSame index1379 := by
  decide +kernel

private def index1381 : Formula × Formula := cutLeft [true] index1380

private def index1382 : Formula × Formula := cutRight [true] index1380

private theorem indexEq1381 : cutSame index1381 := by
  decide +kernel

private theorem indexEq1382 : cutSame index1382 := by
  decide +kernel

private theorem indexEq1380 : cutSame index1380 :=
  cutJoin [true] index1380 (by rfl) (by rfl) indexEq1381 indexEq1382

private theorem indexEq1378 : cutSame index1378 :=
  cutJoin [true] index1378 (by rfl) (by rfl) indexEq1379 indexEq1380

private theorem indexEq1375 : cutSame index1375 :=
  cutJoin [true] index1375 (by rfl) (by rfl) indexEq1377 indexEq1378

private theorem indexEq1376 : cutSame index1376 := by
  decide +kernel

private theorem indexEq1374 : cutSame index1374 :=
  cutJoin [false,false] index1374 (by rfl) (by rfl) indexEq1375 indexEq1376

private theorem indexEq1372 : cutSame index1372 :=
  cutJoin [false,false] index1372 (by rfl) (by rfl) indexEq1373 indexEq1374

private theorem indexEq1370 : cutSame index1370 :=
  cutJoin [false,false] index1370 (by rfl) (by rfl) indexEq1371 indexEq1372

private theorem indexEq1368 : cutSame index1368 :=
  cutJoin [false,false,true,false,false] index1368 (by rfl) (by rfl) indexEq1369 indexEq1370

private theorem indexEq1366 : cutSame index1366 :=
  cutJoin [false,false] index1366 (by rfl) (by rfl) indexEq1367 indexEq1368

private theorem indexEq1364 : cutSame index1364 :=
  cutJoin [false,false] index1364 (by rfl) (by rfl) indexEq1365 indexEq1366

private theorem indexEq1318 : cutSame index1318 :=
  cutJoin [false,false] index1318 (by rfl) (by rfl) indexEq1363 indexEq1364

private theorem indexEq1315 : cutSame index1315 :=
  cutJoin [false,true,false,false,true,false,false] index1315 (by rfl) (by rfl) indexEq1317 indexEq1318

private theorem indexEq1316 : cutSame index1316 := by
  decide +kernel

private theorem indexEq1314 : cutSame index1314 :=
  cutJoin [false,false] index1314 (by rfl) (by rfl) indexEq1315 indexEq1316

private theorem indexEq1311 : cutSame index1311 :=
  cutJoin [false,true,false,false,true,false,false] index1311 (by rfl) (by rfl) indexEq1313 indexEq1314

private def index1383 : Formula × Formula := cutLeft [false,false] index1312

private def index1384 : Formula × Formula := cutRight [false,false] index1312

private theorem indexEq1383 : cutSame index1383 := by
  decide +kernel

private def index1385 : Formula × Formula := cutLeft [false,false] index1384

private def index1386 : Formula × Formula := cutRight [false,false] index1384

private theorem indexEq1385 : cutSame index1385 := by
  decide +kernel

private def index1387 : Formula × Formula := cutLeft [false,false,true,false,false] index1386

private def index1388 : Formula × Formula := cutRight [false,false,true,false,false] index1386

private theorem indexEq1387 : cutSame index1387 := by
  decide +kernel

private def index1389 : Formula × Formula := cutLeft [false,false] index1388

private def index1390 : Formula × Formula := cutRight [false,false] index1388

private theorem indexEq1389 : cutSame index1389 := by
  decide +kernel

private def index1391 : Formula × Formula := cutLeft [false,false] index1390

private def index1392 : Formula × Formula := cutRight [false,false] index1390

private theorem indexEq1391 : cutSame index1391 := by
  decide +kernel

private def index1393 : Formula × Formula := cutLeft [false,false] index1392

private def index1394 : Formula × Formula := cutRight [false,false] index1392

private def index1395 : Formula × Formula := cutLeft [true] index1393

private def index1396 : Formula × Formula := cutRight [true] index1393

private theorem indexEq1395 : cutSame index1395 := by
  decide +kernel

private def index1397 : Formula × Formula := cutLeft [true] index1396

private def index1398 : Formula × Formula := cutRight [true] index1396

private theorem indexEq1397 : cutSame index1397 := by
  decide +kernel

private def index1399 : Formula × Formula := cutLeft [true] index1398

private def index1400 : Formula × Formula := cutRight [true] index1398

private theorem indexEq1399 : cutSame index1399 := by
  decide +kernel

private theorem indexEq1400 : cutSame index1400 := by
  decide +kernel

private theorem indexEq1398 : cutSame index1398 :=
  cutJoin [true] index1398 (by rfl) (by rfl) indexEq1399 indexEq1400

private theorem indexEq1396 : cutSame index1396 :=
  cutJoin [true] index1396 (by rfl) (by rfl) indexEq1397 indexEq1398

private theorem indexEq1393 : cutSame index1393 :=
  cutJoin [true] index1393 (by rfl) (by rfl) indexEq1395 indexEq1396

private theorem indexEq1394 : cutSame index1394 := by
  decide +kernel

private theorem indexEq1392 : cutSame index1392 :=
  cutJoin [false,false] index1392 (by rfl) (by rfl) indexEq1393 indexEq1394

private theorem indexEq1390 : cutSame index1390 :=
  cutJoin [false,false] index1390 (by rfl) (by rfl) indexEq1391 indexEq1392

private theorem indexEq1388 : cutSame index1388 :=
  cutJoin [false,false] index1388 (by rfl) (by rfl) indexEq1389 indexEq1390

private theorem indexEq1386 : cutSame index1386 :=
  cutJoin [false,false,true,false,false] index1386 (by rfl) (by rfl) indexEq1387 indexEq1388

private theorem indexEq1384 : cutSame index1384 :=
  cutJoin [false,false] index1384 (by rfl) (by rfl) indexEq1385 indexEq1386

private theorem indexEq1312 : cutSame index1312 :=
  cutJoin [false,false] index1312 (by rfl) (by rfl) indexEq1383 indexEq1384

private theorem indexEq1156 : cutSame index1156 :=
  cutJoin [false,false] index1156 (by rfl) (by rfl) indexEq1311 indexEq1312

private theorem indexEq1153 : cutSame index1153 :=
  cutJoin [false,true,false,false,true,false,false] index1153 (by rfl) (by rfl) indexEq1155 indexEq1156

private theorem indexEq1154 : cutSame index1154 := by
  decide +kernel

private theorem indexEq1152 : cutSame index1152 :=
  cutJoin [false,false] index1152 (by rfl) (by rfl) indexEq1153 indexEq1154

private theorem indexEq1149 : cutSame index1149 :=
  cutJoin [false,true,false,false,true,false,false] index1149 (by rfl) (by rfl) indexEq1151 indexEq1152

private theorem indexEq1150 : cutSame index1150 := by
  decide +kernel

private theorem indexEq1148 : cutSame index1148 :=
  cutJoin [false,false] index1148 (by rfl) (by rfl) indexEq1149 indexEq1150

private theorem indexEq0988 : cutSame index0988 :=
  cutJoin [false,false,true,false,false,true,false,false] index0988 (by rfl) (by rfl) indexEq1147 indexEq1148

private theorem indexEq0986 : cutSame index0986 :=
  cutJoin [false,false] index0986 (by rfl) (by rfl) indexEq0987 indexEq0988

private theorem indexEq0984 : cutSame index0984 :=
  cutJoin [false,false,true] index0984 (by rfl) (by rfl) indexEq0985 indexEq0986

private theorem indexEq0982 : cutSame index0982 :=
  cutJoin [false,false] index0982 (by rfl) (by rfl) indexEq0983 indexEq0984

private theorem indexEq0932 : cutSame index0932 :=
  cutJoin [false,false,true] index0932 (by rfl) (by rfl) indexEq0981 indexEq0982

private theorem indexEq0884 : cutSame index0884 :=
  cutJoin [false] index0884 (by rfl) (by rfl) indexEq0931 indexEq0932

private theorem indexEq0881 : cutSame index0881 :=
  cutJoin [] index0881 (by rfl) (by rfl) indexEq0883 indexEq0884

private def index1401 : Formula × Formula := cutLeft [false] index0882

private def index1402 : Formula × Formula := cutRight [false] index0882

private def index1403 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1401

private def index1404 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1401

private theorem indexEq1403 : cutSame index1403 := by
  decide +kernel

private def index1405 : Formula × Formula := cutLeft [false,false] index1404

private def index1406 : Formula × Formula := cutRight [false,false] index1404

private def index1407 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1405

private def index1408 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1405

private theorem indexEq1407 : cutSame index1407 := by
  decide +kernel

private def index1409 : Formula × Formula := cutLeft [false,false] index1408

private def index1410 : Formula × Formula := cutRight [false,false] index1408

private theorem indexEq1409 : cutSame index1409 := by
  decide +kernel

private def index1411 : Formula × Formula := cutLeft [false,false] index1410

private def index1412 : Formula × Formula := cutRight [false,false] index1410

private theorem indexEq1411 : cutSame index1411 := by
  decide +kernel

private def index1413 : Formula × Formula := cutLeft [false,false] index1412

private def index1414 : Formula × Formula := cutRight [false,false] index1412

private theorem indexEq1413 : cutSame index1413 := by
  decide +kernel

private def index1415 : Formula × Formula := cutLeft [false,false,true,false,false] index1414

private def index1416 : Formula × Formula := cutRight [false,false,true,false,false] index1414

private theorem indexEq1415 : cutSame index1415 := by
  decide +kernel

private def index1417 : Formula × Formula := cutLeft [false,false] index1416

private def index1418 : Formula × Formula := cutRight [false,false] index1416

private theorem indexEq1417 : cutSame index1417 := by
  decide +kernel

private def index1419 : Formula × Formula := cutLeft [false,false] index1418

private def index1420 : Formula × Formula := cutRight [false,false] index1418

private theorem indexEq1419 : cutSame index1419 := by
  decide +kernel

private def index1421 : Formula × Formula := cutLeft [false,false] index1420

private def index1422 : Formula × Formula := cutRight [false,false] index1420

private def index1423 : Formula × Formula := cutLeft [true] index1421

private def index1424 : Formula × Formula := cutRight [true] index1421

private theorem indexEq1423 : cutSame index1423 := by
  decide +kernel

private def index1425 : Formula × Formula := cutLeft [true] index1424

private def index1426 : Formula × Formula := cutRight [true] index1424

private theorem indexEq1425 : cutSame index1425 := by
  decide +kernel

private def index1427 : Formula × Formula := cutLeft [true] index1426

private def index1428 : Formula × Formula := cutRight [true] index1426

private theorem indexEq1427 : cutSame index1427 := by
  decide +kernel

private def index1429 : Formula × Formula := cutLeft [true] index1428

private def index1430 : Formula × Formula := cutRight [true] index1428

private theorem indexEq1429 : cutSame index1429 := by
  decide +kernel

private def index1431 : Formula × Formula := cutLeft [false] index1430

private def index1432 : Formula × Formula := cutRight [false] index1430

private theorem indexEq1431 : cutSame index1431 := by
  decide +kernel

private def index1433 : Formula × Formula := cutLeft [false,false] index1432

private def index1434 : Formula × Formula := cutRight [false,false] index1432

private theorem indexEq1433 : cutSame index1433 := by
  decide +kernel

private def index1435 : Formula × Formula := cutLeft [false,false,true,false,false] index1434

private def index1436 : Formula × Formula := cutRight [false,false,true,false,false] index1434

private theorem indexEq1435 : cutSame index1435 := by
  decide +kernel

private def index1437 : Formula × Formula := cutLeft [false,false] index1436

private def index1438 : Formula × Formula := cutRight [false,false] index1436

private theorem indexEq1437 : cutSame index1437 := by
  decide +kernel

private def index1439 : Formula × Formula := cutLeft [false,false] index1438

private def index1440 : Formula × Formula := cutRight [false,false] index1438

private theorem indexEq1439 : cutSame index1439 := by
  decide +kernel

private def index1441 : Formula × Formula := cutLeft [false,false] index1440

private def index1442 : Formula × Formula := cutRight [false,false] index1440

private def index1443 : Formula × Formula := cutLeft [true] index1441

private def index1444 : Formula × Formula := cutRight [true] index1441

private theorem indexEq1443 : cutSame index1443 := by
  decide +kernel

private def index1445 : Formula × Formula := cutLeft [true] index1444

private def index1446 : Formula × Formula := cutRight [true] index1444

private theorem indexEq1445 : cutSame index1445 := by
  decide +kernel

private def index1447 : Formula × Formula := cutLeft [true] index1446

private def index1448 : Formula × Formula := cutRight [true] index1446

private theorem indexEq1447 : cutSame index1447 := by
  decide +kernel

private theorem indexEq1448 : cutSame index1448 := by
  decide +kernel

private theorem indexEq1446 : cutSame index1446 :=
  cutJoin [true] index1446 (by rfl) (by rfl) indexEq1447 indexEq1448

private theorem indexEq1444 : cutSame index1444 :=
  cutJoin [true] index1444 (by rfl) (by rfl) indexEq1445 indexEq1446

private theorem indexEq1441 : cutSame index1441 :=
  cutJoin [true] index1441 (by rfl) (by rfl) indexEq1443 indexEq1444

private theorem indexEq1442 : cutSame index1442 := by
  decide +kernel

private theorem indexEq1440 : cutSame index1440 :=
  cutJoin [false,false] index1440 (by rfl) (by rfl) indexEq1441 indexEq1442

private theorem indexEq1438 : cutSame index1438 :=
  cutJoin [false,false] index1438 (by rfl) (by rfl) indexEq1439 indexEq1440

private theorem indexEq1436 : cutSame index1436 :=
  cutJoin [false,false] index1436 (by rfl) (by rfl) indexEq1437 indexEq1438

private theorem indexEq1434 : cutSame index1434 :=
  cutJoin [false,false,true,false,false] index1434 (by rfl) (by rfl) indexEq1435 indexEq1436

private theorem indexEq1432 : cutSame index1432 :=
  cutJoin [false,false] index1432 (by rfl) (by rfl) indexEq1433 indexEq1434

private theorem indexEq1430 : cutSame index1430 :=
  cutJoin [false] index1430 (by rfl) (by rfl) indexEq1431 indexEq1432

private theorem indexEq1428 : cutSame index1428 :=
  cutJoin [true] index1428 (by rfl) (by rfl) indexEq1429 indexEq1430

private theorem indexEq1426 : cutSame index1426 :=
  cutJoin [true] index1426 (by rfl) (by rfl) indexEq1427 indexEq1428

private theorem indexEq1424 : cutSame index1424 :=
  cutJoin [true] index1424 (by rfl) (by rfl) indexEq1425 indexEq1426

private theorem indexEq1421 : cutSame index1421 :=
  cutJoin [true] index1421 (by rfl) (by rfl) indexEq1423 indexEq1424

private theorem indexEq1422 : cutSame index1422 := by
  decide +kernel

private theorem indexEq1420 : cutSame index1420 :=
  cutJoin [false,false] index1420 (by rfl) (by rfl) indexEq1421 indexEq1422

private theorem indexEq1418 : cutSame index1418 :=
  cutJoin [false,false] index1418 (by rfl) (by rfl) indexEq1419 indexEq1420

private theorem indexEq1416 : cutSame index1416 :=
  cutJoin [false,false] index1416 (by rfl) (by rfl) indexEq1417 indexEq1418

private theorem indexEq1414 : cutSame index1414 :=
  cutJoin [false,false,true,false,false] index1414 (by rfl) (by rfl) indexEq1415 indexEq1416

private theorem indexEq1412 : cutSame index1412 :=
  cutJoin [false,false] index1412 (by rfl) (by rfl) indexEq1413 indexEq1414

private theorem indexEq1410 : cutSame index1410 :=
  cutJoin [false,false] index1410 (by rfl) (by rfl) indexEq1411 indexEq1412

private theorem indexEq1408 : cutSame index1408 :=
  cutJoin [false,false] index1408 (by rfl) (by rfl) indexEq1409 indexEq1410

private theorem indexEq1405 : cutSame index1405 :=
  cutJoin [false,true,false,false,true,false,false] index1405 (by rfl) (by rfl) indexEq1407 indexEq1408

private theorem indexEq1406 : cutSame index1406 := by
  decide +kernel

private theorem indexEq1404 : cutSame index1404 :=
  cutJoin [false,false] index1404 (by rfl) (by rfl) indexEq1405 indexEq1406

private theorem indexEq1401 : cutSame index1401 :=
  cutJoin [false,true,false,false,true,false,false] index1401 (by rfl) (by rfl) indexEq1403 indexEq1404

private def index1449 : Formula × Formula := cutLeft [false] index1402

private def index1450 : Formula × Formula := cutRight [false] index1402

private def index1451 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1449

private def index1452 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1449

private theorem indexEq1451 : cutSame index1451 := by
  decide +kernel

private def index1453 : Formula × Formula := cutLeft [false,false] index1452

private def index1454 : Formula × Formula := cutRight [false,false] index1452

private def index1455 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1453

private def index1456 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1453

private def index1457 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1455

private def index1458 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1455

private theorem indexEq1457 : cutSame index1457 := by
  decide +kernel

private def index1459 : Formula × Formula := cutLeft [false,false] index1458

private def index1460 : Formula × Formula := cutRight [false,false] index1458

private theorem indexEq1459 : cutSame index1459 := by
  decide +kernel

private def index1461 : Formula × Formula := cutLeft [false,false] index1460

private def index1462 : Formula × Formula := cutRight [false,false] index1460

private theorem indexEq1461 : cutSame index1461 := by
  decide +kernel

private def index1463 : Formula × Formula := cutLeft [false,false] index1462

private def index1464 : Formula × Formula := cutRight [false,false] index1462

private theorem indexEq1463 : cutSame index1463 := by
  decide +kernel

private def index1465 : Formula × Formula := cutLeft [false,false,true,false,false] index1464

private def index1466 : Formula × Formula := cutRight [false,false,true,false,false] index1464

private theorem indexEq1465 : cutSame index1465 := by
  decide +kernel

private def index1467 : Formula × Formula := cutLeft [false,false] index1466

private def index1468 : Formula × Formula := cutRight [false,false] index1466

private theorem indexEq1467 : cutSame index1467 := by
  decide +kernel

private def index1469 : Formula × Formula := cutLeft [false,false] index1468

private def index1470 : Formula × Formula := cutRight [false,false] index1468

private theorem indexEq1469 : cutSame index1469 := by
  decide +kernel

private def index1471 : Formula × Formula := cutLeft [false,false] index1470

private def index1472 : Formula × Formula := cutRight [false,false] index1470

private def index1473 : Formula × Formula := cutLeft [true] index1471

private def index1474 : Formula × Formula := cutRight [true] index1471

private theorem indexEq1473 : cutSame index1473 := by
  decide +kernel

private def index1475 : Formula × Formula := cutLeft [true] index1474

private def index1476 : Formula × Formula := cutRight [true] index1474

private theorem indexEq1475 : cutSame index1475 := by
  decide +kernel

private def index1477 : Formula × Formula := cutLeft [true] index1476

private def index1478 : Formula × Formula := cutRight [true] index1476

private theorem indexEq1477 : cutSame index1477 := by
  decide +kernel

private def index1479 : Formula × Formula := cutLeft [true] index1478

private def index1480 : Formula × Formula := cutRight [true] index1478

private theorem indexEq1479 : cutSame index1479 := by
  decide +kernel

private def index1481 : Formula × Formula := cutLeft [false] index1480

private def index1482 : Formula × Formula := cutRight [false] index1480

private theorem indexEq1481 : cutSame index1481 := by
  decide +kernel

private def index1483 : Formula × Formula := cutLeft [false,false] index1482

private def index1484 : Formula × Formula := cutRight [false,false] index1482

private theorem indexEq1483 : cutSame index1483 := by
  decide +kernel

private def index1485 : Formula × Formula := cutLeft [false,false,true,false,false] index1484

private def index1486 : Formula × Formula := cutRight [false,false,true,false,false] index1484

private theorem indexEq1485 : cutSame index1485 := by
  decide +kernel

private def index1487 : Formula × Formula := cutLeft [false,false] index1486

private def index1488 : Formula × Formula := cutRight [false,false] index1486

private theorem indexEq1487 : cutSame index1487 := by
  decide +kernel

private def index1489 : Formula × Formula := cutLeft [false,false] index1488

private def index1490 : Formula × Formula := cutRight [false,false] index1488

private theorem indexEq1489 : cutSame index1489 := by
  decide +kernel

private def index1491 : Formula × Formula := cutLeft [false,false] index1490

private def index1492 : Formula × Formula := cutRight [false,false] index1490

private def index1493 : Formula × Formula := cutLeft [true] index1491

private def index1494 : Formula × Formula := cutRight [true] index1491

private theorem indexEq1493 : cutSame index1493 := by
  decide +kernel

private def index1495 : Formula × Formula := cutLeft [true] index1494

private def index1496 : Formula × Formula := cutRight [true] index1494

private theorem indexEq1495 : cutSame index1495 := by
  decide +kernel

private def index1497 : Formula × Formula := cutLeft [true] index1496

private def index1498 : Formula × Formula := cutRight [true] index1496

private theorem indexEq1497 : cutSame index1497 := by
  decide +kernel

private theorem indexEq1498 : cutSame index1498 := by
  decide +kernel

private theorem indexEq1496 : cutSame index1496 :=
  cutJoin [true] index1496 (by rfl) (by rfl) indexEq1497 indexEq1498

private theorem indexEq1494 : cutSame index1494 :=
  cutJoin [true] index1494 (by rfl) (by rfl) indexEq1495 indexEq1496

private theorem indexEq1491 : cutSame index1491 :=
  cutJoin [true] index1491 (by rfl) (by rfl) indexEq1493 indexEq1494

private theorem indexEq1492 : cutSame index1492 := by
  decide +kernel

private theorem indexEq1490 : cutSame index1490 :=
  cutJoin [false,false] index1490 (by rfl) (by rfl) indexEq1491 indexEq1492

private theorem indexEq1488 : cutSame index1488 :=
  cutJoin [false,false] index1488 (by rfl) (by rfl) indexEq1489 indexEq1490

private theorem indexEq1486 : cutSame index1486 :=
  cutJoin [false,false] index1486 (by rfl) (by rfl) indexEq1487 indexEq1488

private theorem indexEq1484 : cutSame index1484 :=
  cutJoin [false,false,true,false,false] index1484 (by rfl) (by rfl) indexEq1485 indexEq1486

private theorem indexEq1482 : cutSame index1482 :=
  cutJoin [false,false] index1482 (by rfl) (by rfl) indexEq1483 indexEq1484

private theorem indexEq1480 : cutSame index1480 :=
  cutJoin [false] index1480 (by rfl) (by rfl) indexEq1481 indexEq1482

private theorem indexEq1478 : cutSame index1478 :=
  cutJoin [true] index1478 (by rfl) (by rfl) indexEq1479 indexEq1480

private theorem indexEq1476 : cutSame index1476 :=
  cutJoin [true] index1476 (by rfl) (by rfl) indexEq1477 indexEq1478

private theorem indexEq1474 : cutSame index1474 :=
  cutJoin [true] index1474 (by rfl) (by rfl) indexEq1475 indexEq1476

private theorem indexEq1471 : cutSame index1471 :=
  cutJoin [true] index1471 (by rfl) (by rfl) indexEq1473 indexEq1474

private theorem indexEq1472 : cutSame index1472 := by
  decide +kernel

private theorem indexEq1470 : cutSame index1470 :=
  cutJoin [false,false] index1470 (by rfl) (by rfl) indexEq1471 indexEq1472

private theorem indexEq1468 : cutSame index1468 :=
  cutJoin [false,false] index1468 (by rfl) (by rfl) indexEq1469 indexEq1470

private theorem indexEq1466 : cutSame index1466 :=
  cutJoin [false,false] index1466 (by rfl) (by rfl) indexEq1467 indexEq1468

private theorem indexEq1464 : cutSame index1464 :=
  cutJoin [false,false,true,false,false] index1464 (by rfl) (by rfl) indexEq1465 indexEq1466

private theorem indexEq1462 : cutSame index1462 :=
  cutJoin [false,false] index1462 (by rfl) (by rfl) indexEq1463 indexEq1464

private theorem indexEq1460 : cutSame index1460 :=
  cutJoin [false,false] index1460 (by rfl) (by rfl) indexEq1461 indexEq1462

private theorem indexEq1458 : cutSame index1458 :=
  cutJoin [false,false] index1458 (by rfl) (by rfl) indexEq1459 indexEq1460

private theorem indexEq1455 : cutSame index1455 :=
  cutJoin [false,true,false,false,true,false,false] index1455 (by rfl) (by rfl) indexEq1457 indexEq1458

private theorem indexEq1456 : cutSame index1456 := by
  decide +kernel

private theorem indexEq1453 : cutSame index1453 :=
  cutJoin [false,true,false,false,true,false,false] index1453 (by rfl) (by rfl) indexEq1455 indexEq1456

private theorem indexEq1454 : cutSame index1454 := by
  decide +kernel

private theorem indexEq1452 : cutSame index1452 :=
  cutJoin [false,false] index1452 (by rfl) (by rfl) indexEq1453 indexEq1454

private theorem indexEq1449 : cutSame index1449 :=
  cutJoin [false,true,false,false,true,false,false] index1449 (by rfl) (by rfl) indexEq1451 indexEq1452

private def index1499 : Formula × Formula := cutLeft [false,false,true] index1450

private def index1500 : Formula × Formula := cutRight [false,false,true] index1450

private theorem indexEq1499 : cutSame index1499 := by
  decide +kernel

private def index1501 : Formula × Formula := cutLeft [false,false] index1500

private def index1502 : Formula × Formula := cutRight [false,false] index1500

private theorem indexEq1501 : cutSame index1501 := by
  decide +kernel

private def index1503 : Formula × Formula := cutLeft [false,false,true] index1502

private def index1504 : Formula × Formula := cutRight [false,false,true] index1502

private theorem indexEq1503 : cutSame index1503 := by
  decide +kernel

private def index1505 : Formula × Formula := cutLeft [false,false] index1504

private def index1506 : Formula × Formula := cutRight [false,false] index1504

private def index1507 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1505

private def index1508 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1505

private theorem indexEq1507 : cutSame index1507 := by
  decide +kernel

private def index1509 : Formula × Formula := cutLeft [false,false] index1508

private def index1510 : Formula × Formula := cutRight [false,false] index1508

private def index1511 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1509

private def index1512 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1509

private def index1513 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1511

private def index1514 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1511

private def index1515 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1513

private def index1516 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1513

private theorem indexEq1515 : cutSame index1515 := by
  decide +kernel

private def index1517 : Formula × Formula := cutLeft [false,false] index1516

private def index1518 : Formula × Formula := cutRight [false,false] index1516

private theorem indexEq1517 : cutSame index1517 := by
  decide +kernel

private def index1519 : Formula × Formula := cutLeft [false,false] index1518

private def index1520 : Formula × Formula := cutRight [false,false] index1518

private theorem indexEq1519 : cutSame index1519 := by
  decide +kernel

private def index1521 : Formula × Formula := cutLeft [false,false] index1520

private def index1522 : Formula × Formula := cutRight [false,false] index1520

private theorem indexEq1521 : cutSame index1521 := by
  decide +kernel

private def index1523 : Formula × Formula := cutLeft [false,false,true,false,false] index1522

private def index1524 : Formula × Formula := cutRight [false,false,true,false,false] index1522

private theorem indexEq1523 : cutSame index1523 := by
  decide +kernel

private def index1525 : Formula × Formula := cutLeft [false,false] index1524

private def index1526 : Formula × Formula := cutRight [false,false] index1524

private theorem indexEq1525 : cutSame index1525 := by
  decide +kernel

private def index1527 : Formula × Formula := cutLeft [false,false] index1526

private def index1528 : Formula × Formula := cutRight [false,false] index1526

private theorem indexEq1527 : cutSame index1527 := by
  decide +kernel

private def index1529 : Formula × Formula := cutLeft [false,false] index1528

private def index1530 : Formula × Formula := cutRight [false,false] index1528

private def index1531 : Formula × Formula := cutLeft [true] index1529

private def index1532 : Formula × Formula := cutRight [true] index1529

private theorem indexEq1531 : cutSame index1531 := by
  decide +kernel

private def index1533 : Formula × Formula := cutLeft [true] index1532

private def index1534 : Formula × Formula := cutRight [true] index1532

private theorem indexEq1533 : cutSame index1533 := by
  decide +kernel

private def index1535 : Formula × Formula := cutLeft [true] index1534

private def index1536 : Formula × Formula := cutRight [true] index1534

private theorem indexEq1535 : cutSame index1535 := by
  decide +kernel

private def index1537 : Formula × Formula := cutLeft [true] index1536

private def index1538 : Formula × Formula := cutRight [true] index1536

private theorem indexEq1537 : cutSame index1537 := by
  decide +kernel

private def index1539 : Formula × Formula := cutLeft [false] index1538

private def index1540 : Formula × Formula := cutRight [false] index1538

private theorem indexEq1539 : cutSame index1539 := by
  decide +kernel

private def index1541 : Formula × Formula := cutLeft [false,false] index1540

private def index1542 : Formula × Formula := cutRight [false,false] index1540

private theorem indexEq1541 : cutSame index1541 := by
  decide +kernel

private def index1543 : Formula × Formula := cutLeft [false,false,true,false,false] index1542

private def index1544 : Formula × Formula := cutRight [false,false,true,false,false] index1542

private theorem indexEq1543 : cutSame index1543 := by
  decide +kernel

private def index1545 : Formula × Formula := cutLeft [false,false] index1544

private def index1546 : Formula × Formula := cutRight [false,false] index1544

private theorem indexEq1545 : cutSame index1545 := by
  decide +kernel

private def index1547 : Formula × Formula := cutLeft [false,false] index1546

private def index1548 : Formula × Formula := cutRight [false,false] index1546

private theorem indexEq1547 : cutSame index1547 := by
  decide +kernel

private def index1549 : Formula × Formula := cutLeft [false,false] index1548

private def index1550 : Formula × Formula := cutRight [false,false] index1548

private def index1551 : Formula × Formula := cutLeft [true] index1549

private def index1552 : Formula × Formula := cutRight [true] index1549

private theorem indexEq1551 : cutSame index1551 := by
  decide +kernel

private def index1553 : Formula × Formula := cutLeft [true] index1552

private def index1554 : Formula × Formula := cutRight [true] index1552

private theorem indexEq1553 : cutSame index1553 := by
  decide +kernel

private def index1555 : Formula × Formula := cutLeft [true] index1554

private def index1556 : Formula × Formula := cutRight [true] index1554

private theorem indexEq1555 : cutSame index1555 := by
  decide +kernel

private theorem indexEq1556 : cutSame index1556 := by
  decide +kernel

private theorem indexEq1554 : cutSame index1554 :=
  cutJoin [true] index1554 (by rfl) (by rfl) indexEq1555 indexEq1556

private theorem indexEq1552 : cutSame index1552 :=
  cutJoin [true] index1552 (by rfl) (by rfl) indexEq1553 indexEq1554

private theorem indexEq1549 : cutSame index1549 :=
  cutJoin [true] index1549 (by rfl) (by rfl) indexEq1551 indexEq1552

private theorem indexEq1550 : cutSame index1550 := by
  decide +kernel

private theorem indexEq1548 : cutSame index1548 :=
  cutJoin [false,false] index1548 (by rfl) (by rfl) indexEq1549 indexEq1550

private theorem indexEq1546 : cutSame index1546 :=
  cutJoin [false,false] index1546 (by rfl) (by rfl) indexEq1547 indexEq1548

private theorem indexEq1544 : cutSame index1544 :=
  cutJoin [false,false] index1544 (by rfl) (by rfl) indexEq1545 indexEq1546

private theorem indexEq1542 : cutSame index1542 :=
  cutJoin [false,false,true,false,false] index1542 (by rfl) (by rfl) indexEq1543 indexEq1544

private theorem indexEq1540 : cutSame index1540 :=
  cutJoin [false,false] index1540 (by rfl) (by rfl) indexEq1541 indexEq1542

private theorem indexEq1538 : cutSame index1538 :=
  cutJoin [false] index1538 (by rfl) (by rfl) indexEq1539 indexEq1540

private theorem indexEq1536 : cutSame index1536 :=
  cutJoin [true] index1536 (by rfl) (by rfl) indexEq1537 indexEq1538

private theorem indexEq1534 : cutSame index1534 :=
  cutJoin [true] index1534 (by rfl) (by rfl) indexEq1535 indexEq1536

private theorem indexEq1532 : cutSame index1532 :=
  cutJoin [true] index1532 (by rfl) (by rfl) indexEq1533 indexEq1534

private theorem indexEq1529 : cutSame index1529 :=
  cutJoin [true] index1529 (by rfl) (by rfl) indexEq1531 indexEq1532

private theorem indexEq1530 : cutSame index1530 := by
  decide +kernel

private theorem indexEq1528 : cutSame index1528 :=
  cutJoin [false,false] index1528 (by rfl) (by rfl) indexEq1529 indexEq1530

private theorem indexEq1526 : cutSame index1526 :=
  cutJoin [false,false] index1526 (by rfl) (by rfl) indexEq1527 indexEq1528

private theorem indexEq1524 : cutSame index1524 :=
  cutJoin [false,false] index1524 (by rfl) (by rfl) indexEq1525 indexEq1526

private theorem indexEq1522 : cutSame index1522 :=
  cutJoin [false,false,true,false,false] index1522 (by rfl) (by rfl) indexEq1523 indexEq1524

private theorem indexEq1520 : cutSame index1520 :=
  cutJoin [false,false] index1520 (by rfl) (by rfl) indexEq1521 indexEq1522

private theorem indexEq1518 : cutSame index1518 :=
  cutJoin [false,false] index1518 (by rfl) (by rfl) indexEq1519 indexEq1520

private theorem indexEq1516 : cutSame index1516 :=
  cutJoin [false,false] index1516 (by rfl) (by rfl) indexEq1517 indexEq1518

private theorem indexEq1513 : cutSame index1513 :=
  cutJoin [false,true,false,false,true,false,false] index1513 (by rfl) (by rfl) indexEq1515 indexEq1516

private theorem indexEq1514 : cutSame index1514 := by
  decide +kernel

private theorem indexEq1511 : cutSame index1511 :=
  cutJoin [false,true,false,false,true,false,false] index1511 (by rfl) (by rfl) indexEq1513 indexEq1514

private def index1557 : Formula × Formula := cutLeft [false,false] index1512

private def index1558 : Formula × Formula := cutRight [false,false] index1512

private def index1559 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1557

private def index1560 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1557

private theorem indexEq1559 : cutSame index1559 := by
  decide +kernel

private def index1561 : Formula × Formula := cutLeft [false,false] index1560

private def index1562 : Formula × Formula := cutRight [false,false] index1560

private def index1563 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1561

private def index1564 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1561

private def index1565 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1563

private def index1566 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1563

private theorem indexEq1565 : cutSame index1565 := by
  decide +kernel

private def index1567 : Formula × Formula := cutLeft [false,false] index1566

private def index1568 : Formula × Formula := cutRight [false,false] index1566

private theorem indexEq1567 : cutSame index1567 := by
  decide +kernel

private def index1569 : Formula × Formula := cutLeft [false,false] index1568

private def index1570 : Formula × Formula := cutRight [false,false] index1568

private theorem indexEq1569 : cutSame index1569 := by
  decide +kernel

private def index1571 : Formula × Formula := cutLeft [false,false] index1570

private def index1572 : Formula × Formula := cutRight [false,false] index1570

private theorem indexEq1571 : cutSame index1571 := by
  decide +kernel

private def index1573 : Formula × Formula := cutLeft [false,false,true,false,false] index1572

private def index1574 : Formula × Formula := cutRight [false,false,true,false,false] index1572

private theorem indexEq1573 : cutSame index1573 := by
  decide +kernel

private def index1575 : Formula × Formula := cutLeft [false,false] index1574

private def index1576 : Formula × Formula := cutRight [false,false] index1574

private theorem indexEq1575 : cutSame index1575 := by
  decide +kernel

private def index1577 : Formula × Formula := cutLeft [false,false] index1576

private def index1578 : Formula × Formula := cutRight [false,false] index1576

private theorem indexEq1577 : cutSame index1577 := by
  decide +kernel

private def index1579 : Formula × Formula := cutLeft [false,false] index1578

private def index1580 : Formula × Formula := cutRight [false,false] index1578

private def index1581 : Formula × Formula := cutLeft [true] index1579

private def index1582 : Formula × Formula := cutRight [true] index1579

private theorem indexEq1581 : cutSame index1581 := by
  decide +kernel

private def index1583 : Formula × Formula := cutLeft [true] index1582

private def index1584 : Formula × Formula := cutRight [true] index1582

private theorem indexEq1583 : cutSame index1583 := by
  decide +kernel

private def index1585 : Formula × Formula := cutLeft [true] index1584

private def index1586 : Formula × Formula := cutRight [true] index1584

private theorem indexEq1585 : cutSame index1585 := by
  decide +kernel

private def index1587 : Formula × Formula := cutLeft [true] index1586

private def index1588 : Formula × Formula := cutRight [true] index1586

private theorem indexEq1587 : cutSame index1587 := by
  decide +kernel

private def index1589 : Formula × Formula := cutLeft [false] index1588

private def index1590 : Formula × Formula := cutRight [false] index1588

private theorem indexEq1589 : cutSame index1589 := by
  decide +kernel

private def index1591 : Formula × Formula := cutLeft [false,false] index1590

private def index1592 : Formula × Formula := cutRight [false,false] index1590

private theorem indexEq1591 : cutSame index1591 := by
  decide +kernel

private def index1593 : Formula × Formula := cutLeft [false,false,true,false,false] index1592

private def index1594 : Formula × Formula := cutRight [false,false,true,false,false] index1592

private theorem indexEq1593 : cutSame index1593 := by
  decide +kernel

private def index1595 : Formula × Formula := cutLeft [false,false] index1594

private def index1596 : Formula × Formula := cutRight [false,false] index1594

private theorem indexEq1595 : cutSame index1595 := by
  decide +kernel

private def index1597 : Formula × Formula := cutLeft [false,false] index1596

private def index1598 : Formula × Formula := cutRight [false,false] index1596

private theorem indexEq1597 : cutSame index1597 := by
  decide +kernel

private def index1599 : Formula × Formula := cutLeft [false,false] index1598

private def index1600 : Formula × Formula := cutRight [false,false] index1598

private def index1601 : Formula × Formula := cutLeft [true] index1599

private def index1602 : Formula × Formula := cutRight [true] index1599

private theorem indexEq1601 : cutSame index1601 := by
  decide +kernel

private def index1603 : Formula × Formula := cutLeft [true] index1602

private def index1604 : Formula × Formula := cutRight [true] index1602

private theorem indexEq1603 : cutSame index1603 := by
  decide +kernel

private def index1605 : Formula × Formula := cutLeft [true] index1604

private def index1606 : Formula × Formula := cutRight [true] index1604

private theorem indexEq1605 : cutSame index1605 := by
  decide +kernel

private theorem indexEq1606 : cutSame index1606 := by
  decide +kernel

private theorem indexEq1604 : cutSame index1604 :=
  cutJoin [true] index1604 (by rfl) (by rfl) indexEq1605 indexEq1606

private theorem indexEq1602 : cutSame index1602 :=
  cutJoin [true] index1602 (by rfl) (by rfl) indexEq1603 indexEq1604

private theorem indexEq1599 : cutSame index1599 :=
  cutJoin [true] index1599 (by rfl) (by rfl) indexEq1601 indexEq1602

private theorem indexEq1600 : cutSame index1600 := by
  decide +kernel

private theorem indexEq1598 : cutSame index1598 :=
  cutJoin [false,false] index1598 (by rfl) (by rfl) indexEq1599 indexEq1600

private theorem indexEq1596 : cutSame index1596 :=
  cutJoin [false,false] index1596 (by rfl) (by rfl) indexEq1597 indexEq1598

private theorem indexEq1594 : cutSame index1594 :=
  cutJoin [false,false] index1594 (by rfl) (by rfl) indexEq1595 indexEq1596

private theorem indexEq1592 : cutSame index1592 :=
  cutJoin [false,false,true,false,false] index1592 (by rfl) (by rfl) indexEq1593 indexEq1594

private theorem indexEq1590 : cutSame index1590 :=
  cutJoin [false,false] index1590 (by rfl) (by rfl) indexEq1591 indexEq1592

private theorem indexEq1588 : cutSame index1588 :=
  cutJoin [false] index1588 (by rfl) (by rfl) indexEq1589 indexEq1590

private theorem indexEq1586 : cutSame index1586 :=
  cutJoin [true] index1586 (by rfl) (by rfl) indexEq1587 indexEq1588

private theorem indexEq1584 : cutSame index1584 :=
  cutJoin [true] index1584 (by rfl) (by rfl) indexEq1585 indexEq1586

private theorem indexEq1582 : cutSame index1582 :=
  cutJoin [true] index1582 (by rfl) (by rfl) indexEq1583 indexEq1584

private theorem indexEq1579 : cutSame index1579 :=
  cutJoin [true] index1579 (by rfl) (by rfl) indexEq1581 indexEq1582

private theorem indexEq1580 : cutSame index1580 := by
  decide +kernel

private theorem indexEq1578 : cutSame index1578 :=
  cutJoin [false,false] index1578 (by rfl) (by rfl) indexEq1579 indexEq1580

private theorem indexEq1576 : cutSame index1576 :=
  cutJoin [false,false] index1576 (by rfl) (by rfl) indexEq1577 indexEq1578

private theorem indexEq1574 : cutSame index1574 :=
  cutJoin [false,false] index1574 (by rfl) (by rfl) indexEq1575 indexEq1576

private theorem indexEq1572 : cutSame index1572 :=
  cutJoin [false,false,true,false,false] index1572 (by rfl) (by rfl) indexEq1573 indexEq1574

private theorem indexEq1570 : cutSame index1570 :=
  cutJoin [false,false] index1570 (by rfl) (by rfl) indexEq1571 indexEq1572

private theorem indexEq1568 : cutSame index1568 :=
  cutJoin [false,false] index1568 (by rfl) (by rfl) indexEq1569 indexEq1570

private theorem indexEq1566 : cutSame index1566 :=
  cutJoin [false,false] index1566 (by rfl) (by rfl) indexEq1567 indexEq1568

private theorem indexEq1563 : cutSame index1563 :=
  cutJoin [false,true,false,false,true,false,false] index1563 (by rfl) (by rfl) indexEq1565 indexEq1566

private def index1607 : Formula × Formula := cutLeft [false,false] index1564

private def index1608 : Formula × Formula := cutRight [false,false] index1564

private theorem indexEq1607 : cutSame index1607 := by
  decide +kernel

private def index1609 : Formula × Formula := cutLeft [false,false] index1608

private def index1610 : Formula × Formula := cutRight [false,false] index1608

private theorem indexEq1609 : cutSame index1609 := by
  decide +kernel

private def index1611 : Formula × Formula := cutLeft [false,false] index1610

private def index1612 : Formula × Formula := cutRight [false,false] index1610

private theorem indexEq1611 : cutSame index1611 := by
  decide +kernel

private def index1613 : Formula × Formula := cutLeft [false,false,true,false,false] index1612

private def index1614 : Formula × Formula := cutRight [false,false,true,false,false] index1612

private theorem indexEq1613 : cutSame index1613 := by
  decide +kernel

private def index1615 : Formula × Formula := cutLeft [false,false] index1614

private def index1616 : Formula × Formula := cutRight [false,false] index1614

private theorem indexEq1615 : cutSame index1615 := by
  decide +kernel

private def index1617 : Formula × Formula := cutLeft [false,false] index1616

private def index1618 : Formula × Formula := cutRight [false,false] index1616

private theorem indexEq1617 : cutSame index1617 := by
  decide +kernel

private def index1619 : Formula × Formula := cutLeft [false,false] index1618

private def index1620 : Formula × Formula := cutRight [false,false] index1618

private def index1621 : Formula × Formula := cutLeft [true] index1619

private def index1622 : Formula × Formula := cutRight [true] index1619

private theorem indexEq1621 : cutSame index1621 := by
  decide +kernel

private def index1623 : Formula × Formula := cutLeft [true] index1622

private def index1624 : Formula × Formula := cutRight [true] index1622

private theorem indexEq1623 : cutSame index1623 := by
  decide +kernel

private def index1625 : Formula × Formula := cutLeft [true] index1624

private def index1626 : Formula × Formula := cutRight [true] index1624

private theorem indexEq1625 : cutSame index1625 := by
  decide +kernel

private theorem indexEq1626 : cutSame index1626 := by
  decide +kernel

private theorem indexEq1624 : cutSame index1624 :=
  cutJoin [true] index1624 (by rfl) (by rfl) indexEq1625 indexEq1626

private theorem indexEq1622 : cutSame index1622 :=
  cutJoin [true] index1622 (by rfl) (by rfl) indexEq1623 indexEq1624

private theorem indexEq1619 : cutSame index1619 :=
  cutJoin [true] index1619 (by rfl) (by rfl) indexEq1621 indexEq1622

private theorem indexEq1620 : cutSame index1620 := by
  decide +kernel

private theorem indexEq1618 : cutSame index1618 :=
  cutJoin [false,false] index1618 (by rfl) (by rfl) indexEq1619 indexEq1620

private theorem indexEq1616 : cutSame index1616 :=
  cutJoin [false,false] index1616 (by rfl) (by rfl) indexEq1617 indexEq1618

private theorem indexEq1614 : cutSame index1614 :=
  cutJoin [false,false] index1614 (by rfl) (by rfl) indexEq1615 indexEq1616

private theorem indexEq1612 : cutSame index1612 :=
  cutJoin [false,false,true,false,false] index1612 (by rfl) (by rfl) indexEq1613 indexEq1614

private theorem indexEq1610 : cutSame index1610 :=
  cutJoin [false,false] index1610 (by rfl) (by rfl) indexEq1611 indexEq1612

private theorem indexEq1608 : cutSame index1608 :=
  cutJoin [false,false] index1608 (by rfl) (by rfl) indexEq1609 indexEq1610

private theorem indexEq1564 : cutSame index1564 :=
  cutJoin [false,false] index1564 (by rfl) (by rfl) indexEq1607 indexEq1608

private theorem indexEq1561 : cutSame index1561 :=
  cutJoin [false,true,false,false,true,false,false] index1561 (by rfl) (by rfl) indexEq1563 indexEq1564

private theorem indexEq1562 : cutSame index1562 := by
  decide +kernel

private theorem indexEq1560 : cutSame index1560 :=
  cutJoin [false,false] index1560 (by rfl) (by rfl) indexEq1561 indexEq1562

private theorem indexEq1557 : cutSame index1557 :=
  cutJoin [false,true,false,false,true,false,false] index1557 (by rfl) (by rfl) indexEq1559 indexEq1560

private def index1627 : Formula × Formula := cutLeft [false,false] index1558

private def index1628 : Formula × Formula := cutRight [false,false] index1558

private theorem indexEq1627 : cutSame index1627 := by
  decide +kernel

private def index1629 : Formula × Formula := cutLeft [false,false] index1628

private def index1630 : Formula × Formula := cutRight [false,false] index1628

private theorem indexEq1629 : cutSame index1629 := by
  decide +kernel

private def index1631 : Formula × Formula := cutLeft [false,false,true,false,false] index1630

private def index1632 : Formula × Formula := cutRight [false,false,true,false,false] index1630

private theorem indexEq1631 : cutSame index1631 := by
  decide +kernel

private def index1633 : Formula × Formula := cutLeft [false,false] index1632

private def index1634 : Formula × Formula := cutRight [false,false] index1632

private theorem indexEq1633 : cutSame index1633 := by
  decide +kernel

private def index1635 : Formula × Formula := cutLeft [false,false] index1634

private def index1636 : Formula × Formula := cutRight [false,false] index1634

private theorem indexEq1635 : cutSame index1635 := by
  decide +kernel

private def index1637 : Formula × Formula := cutLeft [false,false] index1636

private def index1638 : Formula × Formula := cutRight [false,false] index1636

private def index1639 : Formula × Formula := cutLeft [true] index1637

private def index1640 : Formula × Formula := cutRight [true] index1637

private theorem indexEq1639 : cutSame index1639 := by
  decide +kernel

private def index1641 : Formula × Formula := cutLeft [true] index1640

private def index1642 : Formula × Formula := cutRight [true] index1640

private theorem indexEq1641 : cutSame index1641 := by
  decide +kernel

private def index1643 : Formula × Formula := cutLeft [true] index1642

private def index1644 : Formula × Formula := cutRight [true] index1642

private theorem indexEq1643 : cutSame index1643 := by
  decide +kernel

private def index1645 : Formula × Formula := cutLeft [true] index1644

private def index1646 : Formula × Formula := cutRight [true] index1644

private theorem indexEq1645 : cutSame index1645 := by
  decide +kernel

private def index1647 : Formula × Formula := cutLeft [false] index1646

private def index1648 : Formula × Formula := cutRight [false] index1646

private theorem indexEq1647 : cutSame index1647 := by
  decide +kernel

private def index1649 : Formula × Formula := cutLeft [false,false] index1648

private def index1650 : Formula × Formula := cutRight [false,false] index1648

private theorem indexEq1649 : cutSame index1649 := by
  decide +kernel

private def index1651 : Formula × Formula := cutLeft [false,false,true,false,false] index1650

private def index1652 : Formula × Formula := cutRight [false,false,true,false,false] index1650

private theorem indexEq1651 : cutSame index1651 := by
  decide +kernel

private def index1653 : Formula × Formula := cutLeft [false,false] index1652

private def index1654 : Formula × Formula := cutRight [false,false] index1652

private theorem indexEq1653 : cutSame index1653 := by
  decide +kernel

private def index1655 : Formula × Formula := cutLeft [false,false] index1654

private def index1656 : Formula × Formula := cutRight [false,false] index1654

private theorem indexEq1655 : cutSame index1655 := by
  decide +kernel

private def index1657 : Formula × Formula := cutLeft [false,false] index1656

private def index1658 : Formula × Formula := cutRight [false,false] index1656

private def index1659 : Formula × Formula := cutLeft [true] index1657

private def index1660 : Formula × Formula := cutRight [true] index1657

private theorem indexEq1659 : cutSame index1659 := by
  decide +kernel

private def index1661 : Formula × Formula := cutLeft [true] index1660

private def index1662 : Formula × Formula := cutRight [true] index1660

private theorem indexEq1661 : cutSame index1661 := by
  decide +kernel

private def index1663 : Formula × Formula := cutLeft [true] index1662

private def index1664 : Formula × Formula := cutRight [true] index1662

private theorem indexEq1663 : cutSame index1663 := by
  decide +kernel

private theorem indexEq1664 : cutSame index1664 := by
  decide +kernel

private theorem indexEq1662 : cutSame index1662 :=
  cutJoin [true] index1662 (by rfl) (by rfl) indexEq1663 indexEq1664

private theorem indexEq1660 : cutSame index1660 :=
  cutJoin [true] index1660 (by rfl) (by rfl) indexEq1661 indexEq1662

private theorem indexEq1657 : cutSame index1657 :=
  cutJoin [true] index1657 (by rfl) (by rfl) indexEq1659 indexEq1660

private theorem indexEq1658 : cutSame index1658 := by
  decide +kernel

private theorem indexEq1656 : cutSame index1656 :=
  cutJoin [false,false] index1656 (by rfl) (by rfl) indexEq1657 indexEq1658

private theorem indexEq1654 : cutSame index1654 :=
  cutJoin [false,false] index1654 (by rfl) (by rfl) indexEq1655 indexEq1656

private theorem indexEq1652 : cutSame index1652 :=
  cutJoin [false,false] index1652 (by rfl) (by rfl) indexEq1653 indexEq1654

private theorem indexEq1650 : cutSame index1650 :=
  cutJoin [false,false,true,false,false] index1650 (by rfl) (by rfl) indexEq1651 indexEq1652

private theorem indexEq1648 : cutSame index1648 :=
  cutJoin [false,false] index1648 (by rfl) (by rfl) indexEq1649 indexEq1650

private theorem indexEq1646 : cutSame index1646 :=
  cutJoin [false] index1646 (by rfl) (by rfl) indexEq1647 indexEq1648

private theorem indexEq1644 : cutSame index1644 :=
  cutJoin [true] index1644 (by rfl) (by rfl) indexEq1645 indexEq1646

private theorem indexEq1642 : cutSame index1642 :=
  cutJoin [true] index1642 (by rfl) (by rfl) indexEq1643 indexEq1644

private theorem indexEq1640 : cutSame index1640 :=
  cutJoin [true] index1640 (by rfl) (by rfl) indexEq1641 indexEq1642

private theorem indexEq1637 : cutSame index1637 :=
  cutJoin [true] index1637 (by rfl) (by rfl) indexEq1639 indexEq1640

private theorem indexEq1638 : cutSame index1638 := by
  decide +kernel

private theorem indexEq1636 : cutSame index1636 :=
  cutJoin [false,false] index1636 (by rfl) (by rfl) indexEq1637 indexEq1638

private theorem indexEq1634 : cutSame index1634 :=
  cutJoin [false,false] index1634 (by rfl) (by rfl) indexEq1635 indexEq1636

private theorem indexEq1632 : cutSame index1632 :=
  cutJoin [false,false] index1632 (by rfl) (by rfl) indexEq1633 indexEq1634

private theorem indexEq1630 : cutSame index1630 :=
  cutJoin [false,false,true,false,false] index1630 (by rfl) (by rfl) indexEq1631 indexEq1632

private theorem indexEq1628 : cutSame index1628 :=
  cutJoin [false,false] index1628 (by rfl) (by rfl) indexEq1629 indexEq1630

private theorem indexEq1558 : cutSame index1558 :=
  cutJoin [false,false] index1558 (by rfl) (by rfl) indexEq1627 indexEq1628

private theorem indexEq1512 : cutSame index1512 :=
  cutJoin [false,false] index1512 (by rfl) (by rfl) indexEq1557 indexEq1558

private theorem indexEq1509 : cutSame index1509 :=
  cutJoin [false,true,false,false,true,false,false] index1509 (by rfl) (by rfl) indexEq1511 indexEq1512

private theorem indexEq1510 : cutSame index1510 := by
  decide +kernel

private theorem indexEq1508 : cutSame index1508 :=
  cutJoin [false,false] index1508 (by rfl) (by rfl) indexEq1509 indexEq1510

private theorem indexEq1505 : cutSame index1505 :=
  cutJoin [false,true,false,false,true,false,false] index1505 (by rfl) (by rfl) indexEq1507 indexEq1508

private def index1665 : Formula × Formula := cutLeft [false,false,true,false,false,true,false,false] index1506

private def index1666 : Formula × Formula := cutRight [false,false,true,false,false,true,false,false] index1506

private theorem indexEq1665 : cutSame index1665 := by
  decide +kernel

private def index1667 : Formula × Formula := cutLeft [false,false] index1666

private def index1668 : Formula × Formula := cutRight [false,false] index1666

private def index1669 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1667

private def index1670 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1667

private theorem indexEq1669 : cutSame index1669 := by
  decide +kernel

private def index1671 : Formula × Formula := cutLeft [false,false] index1670

private def index1672 : Formula × Formula := cutRight [false,false] index1670

private def index1673 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1671

private def index1674 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1671

private def index1675 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1673

private def index1676 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1673

private def index1677 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1675

private def index1678 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1675

private def index1679 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1677

private def index1680 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1677

private theorem indexEq1679 : cutSame index1679 := by
  decide +kernel

private def index1681 : Formula × Formula := cutLeft [false,false] index1680

private def index1682 : Formula × Formula := cutRight [false,false] index1680

private theorem indexEq1681 : cutSame index1681 := by
  decide +kernel

private def index1683 : Formula × Formula := cutLeft [false,false] index1682

private def index1684 : Formula × Formula := cutRight [false,false] index1682

private theorem indexEq1683 : cutSame index1683 := by
  decide +kernel

private def index1685 : Formula × Formula := cutLeft [false,false] index1684

private def index1686 : Formula × Formula := cutRight [false,false] index1684

private theorem indexEq1685 : cutSame index1685 := by
  decide +kernel

private def index1687 : Formula × Formula := cutLeft [false,false,true,false,false] index1686

private def index1688 : Formula × Formula := cutRight [false,false,true,false,false] index1686

private theorem indexEq1687 : cutSame index1687 := by
  decide +kernel

private def index1689 : Formula × Formula := cutLeft [false,false] index1688

private def index1690 : Formula × Formula := cutRight [false,false] index1688

private theorem indexEq1689 : cutSame index1689 := by
  decide +kernel

private def index1691 : Formula × Formula := cutLeft [false,false] index1690

private def index1692 : Formula × Formula := cutRight [false,false] index1690

private theorem indexEq1691 : cutSame index1691 := by
  decide +kernel

private def index1693 : Formula × Formula := cutLeft [false,false] index1692

private def index1694 : Formula × Formula := cutRight [false,false] index1692

private def index1695 : Formula × Formula := cutLeft [true] index1693

private def index1696 : Formula × Formula := cutRight [true] index1693

private theorem indexEq1695 : cutSame index1695 := by
  decide +kernel

private def index1697 : Formula × Formula := cutLeft [true] index1696

private def index1698 : Formula × Formula := cutRight [true] index1696

private theorem indexEq1697 : cutSame index1697 := by
  decide +kernel

private def index1699 : Formula × Formula := cutLeft [true] index1698

private def index1700 : Formula × Formula := cutRight [true] index1698

private theorem indexEq1699 : cutSame index1699 := by
  decide +kernel

private def index1701 : Formula × Formula := cutLeft [true] index1700

private def index1702 : Formula × Formula := cutRight [true] index1700

private theorem indexEq1701 : cutSame index1701 := by
  decide +kernel

private def index1703 : Formula × Formula := cutLeft [false] index1702

private def index1704 : Formula × Formula := cutRight [false] index1702

private theorem indexEq1703 : cutSame index1703 := by
  decide +kernel

private def index1705 : Formula × Formula := cutLeft [false,false] index1704

private def index1706 : Formula × Formula := cutRight [false,false] index1704

private theorem indexEq1705 : cutSame index1705 := by
  decide +kernel

private def index1707 : Formula × Formula := cutLeft [false,false,true,false,false] index1706

private def index1708 : Formula × Formula := cutRight [false,false,true,false,false] index1706

private theorem indexEq1707 : cutSame index1707 := by
  decide +kernel

private def index1709 : Formula × Formula := cutLeft [false,false] index1708

private def index1710 : Formula × Formula := cutRight [false,false] index1708

private theorem indexEq1709 : cutSame index1709 := by
  decide +kernel

private def index1711 : Formula × Formula := cutLeft [false,false] index1710

private def index1712 : Formula × Formula := cutRight [false,false] index1710

private theorem indexEq1711 : cutSame index1711 := by
  decide +kernel

private def index1713 : Formula × Formula := cutLeft [false,false] index1712

private def index1714 : Formula × Formula := cutRight [false,false] index1712

private def index1715 : Formula × Formula := cutLeft [true] index1713

private def index1716 : Formula × Formula := cutRight [true] index1713

private theorem indexEq1715 : cutSame index1715 := by
  decide +kernel

private def index1717 : Formula × Formula := cutLeft [true] index1716

private def index1718 : Formula × Formula := cutRight [true] index1716

private theorem indexEq1717 : cutSame index1717 := by
  decide +kernel

private def index1719 : Formula × Formula := cutLeft [true] index1718

private def index1720 : Formula × Formula := cutRight [true] index1718

private theorem indexEq1719 : cutSame index1719 := by
  decide +kernel

private theorem indexEq1720 : cutSame index1720 := by
  decide +kernel

private theorem indexEq1718 : cutSame index1718 :=
  cutJoin [true] index1718 (by rfl) (by rfl) indexEq1719 indexEq1720

private theorem indexEq1716 : cutSame index1716 :=
  cutJoin [true] index1716 (by rfl) (by rfl) indexEq1717 indexEq1718

private theorem indexEq1713 : cutSame index1713 :=
  cutJoin [true] index1713 (by rfl) (by rfl) indexEq1715 indexEq1716

private theorem indexEq1714 : cutSame index1714 := by
  decide +kernel

private theorem indexEq1712 : cutSame index1712 :=
  cutJoin [false,false] index1712 (by rfl) (by rfl) indexEq1713 indexEq1714

private theorem indexEq1710 : cutSame index1710 :=
  cutJoin [false,false] index1710 (by rfl) (by rfl) indexEq1711 indexEq1712

private theorem indexEq1708 : cutSame index1708 :=
  cutJoin [false,false] index1708 (by rfl) (by rfl) indexEq1709 indexEq1710

private theorem indexEq1706 : cutSame index1706 :=
  cutJoin [false,false,true,false,false] index1706 (by rfl) (by rfl) indexEq1707 indexEq1708

private theorem indexEq1704 : cutSame index1704 :=
  cutJoin [false,false] index1704 (by rfl) (by rfl) indexEq1705 indexEq1706

private theorem indexEq1702 : cutSame index1702 :=
  cutJoin [false] index1702 (by rfl) (by rfl) indexEq1703 indexEq1704

private theorem indexEq1700 : cutSame index1700 :=
  cutJoin [true] index1700 (by rfl) (by rfl) indexEq1701 indexEq1702

private theorem indexEq1698 : cutSame index1698 :=
  cutJoin [true] index1698 (by rfl) (by rfl) indexEq1699 indexEq1700

private theorem indexEq1696 : cutSame index1696 :=
  cutJoin [true] index1696 (by rfl) (by rfl) indexEq1697 indexEq1698

private theorem indexEq1693 : cutSame index1693 :=
  cutJoin [true] index1693 (by rfl) (by rfl) indexEq1695 indexEq1696

private theorem indexEq1694 : cutSame index1694 := by
  decide +kernel

private theorem indexEq1692 : cutSame index1692 :=
  cutJoin [false,false] index1692 (by rfl) (by rfl) indexEq1693 indexEq1694

private theorem indexEq1690 : cutSame index1690 :=
  cutJoin [false,false] index1690 (by rfl) (by rfl) indexEq1691 indexEq1692

private theorem indexEq1688 : cutSame index1688 :=
  cutJoin [false,false] index1688 (by rfl) (by rfl) indexEq1689 indexEq1690

private theorem indexEq1686 : cutSame index1686 :=
  cutJoin [false,false,true,false,false] index1686 (by rfl) (by rfl) indexEq1687 indexEq1688

private theorem indexEq1684 : cutSame index1684 :=
  cutJoin [false,false] index1684 (by rfl) (by rfl) indexEq1685 indexEq1686

private theorem indexEq1682 : cutSame index1682 :=
  cutJoin [false,false] index1682 (by rfl) (by rfl) indexEq1683 indexEq1684

private theorem indexEq1680 : cutSame index1680 :=
  cutJoin [false,false] index1680 (by rfl) (by rfl) indexEq1681 indexEq1682

private theorem indexEq1677 : cutSame index1677 :=
  cutJoin [false,true,false,false,true,false,false] index1677 (by rfl) (by rfl) indexEq1679 indexEq1680

private theorem indexEq1678 : cutSame index1678 := by
  decide +kernel

private theorem indexEq1675 : cutSame index1675 :=
  cutJoin [false,true,false,false,true,false,false] index1675 (by rfl) (by rfl) indexEq1677 indexEq1678

private def index1721 : Formula × Formula := cutLeft [false,false] index1676

private def index1722 : Formula × Formula := cutRight [false,false] index1676

private def index1723 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1721

private def index1724 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1721

private theorem indexEq1723 : cutSame index1723 := by
  decide +kernel

private def index1725 : Formula × Formula := cutLeft [false,false] index1724

private def index1726 : Formula × Formula := cutRight [false,false] index1724

private def index1727 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1725

private def index1728 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1725

private def index1729 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1727

private def index1730 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1727

private theorem indexEq1729 : cutSame index1729 := by
  decide +kernel

private def index1731 : Formula × Formula := cutLeft [false,false] index1730

private def index1732 : Formula × Formula := cutRight [false,false] index1730

private theorem indexEq1731 : cutSame index1731 := by
  decide +kernel

private def index1733 : Formula × Formula := cutLeft [false,false] index1732

private def index1734 : Formula × Formula := cutRight [false,false] index1732

private theorem indexEq1733 : cutSame index1733 := by
  decide +kernel

private def index1735 : Formula × Formula := cutLeft [false,false] index1734

private def index1736 : Formula × Formula := cutRight [false,false] index1734

private theorem indexEq1735 : cutSame index1735 := by
  decide +kernel

private def index1737 : Formula × Formula := cutLeft [false,false,true,false,false] index1736

private def index1738 : Formula × Formula := cutRight [false,false,true,false,false] index1736

private theorem indexEq1737 : cutSame index1737 := by
  decide +kernel

private def index1739 : Formula × Formula := cutLeft [false,false] index1738

private def index1740 : Formula × Formula := cutRight [false,false] index1738

private theorem indexEq1739 : cutSame index1739 := by
  decide +kernel

private def index1741 : Formula × Formula := cutLeft [false,false] index1740

private def index1742 : Formula × Formula := cutRight [false,false] index1740

private theorem indexEq1741 : cutSame index1741 := by
  decide +kernel

private def index1743 : Formula × Formula := cutLeft [false,false] index1742

private def index1744 : Formula × Formula := cutRight [false,false] index1742

private def index1745 : Formula × Formula := cutLeft [true] index1743

private def index1746 : Formula × Formula := cutRight [true] index1743

private theorem indexEq1745 : cutSame index1745 := by
  decide +kernel

private def index1747 : Formula × Formula := cutLeft [true] index1746

private def index1748 : Formula × Formula := cutRight [true] index1746

private theorem indexEq1747 : cutSame index1747 := by
  decide +kernel

private def index1749 : Formula × Formula := cutLeft [true] index1748

private def index1750 : Formula × Formula := cutRight [true] index1748

private theorem indexEq1749 : cutSame index1749 := by
  decide +kernel

private def index1751 : Formula × Formula := cutLeft [true] index1750

private def index1752 : Formula × Formula := cutRight [true] index1750

private theorem indexEq1751 : cutSame index1751 := by
  decide +kernel

private def index1753 : Formula × Formula := cutLeft [false] index1752

private def index1754 : Formula × Formula := cutRight [false] index1752

private theorem indexEq1753 : cutSame index1753 := by
  decide +kernel

private def index1755 : Formula × Formula := cutLeft [false,false] index1754

private def index1756 : Formula × Formula := cutRight [false,false] index1754

private theorem indexEq1755 : cutSame index1755 := by
  decide +kernel

private def index1757 : Formula × Formula := cutLeft [false,false,true,false,false] index1756

private def index1758 : Formula × Formula := cutRight [false,false,true,false,false] index1756

private theorem indexEq1757 : cutSame index1757 := by
  decide +kernel

private def index1759 : Formula × Formula := cutLeft [false,false] index1758

private def index1760 : Formula × Formula := cutRight [false,false] index1758

private theorem indexEq1759 : cutSame index1759 := by
  decide +kernel

private def index1761 : Formula × Formula := cutLeft [false,false] index1760

private def index1762 : Formula × Formula := cutRight [false,false] index1760

private theorem indexEq1761 : cutSame index1761 := by
  decide +kernel

private def index1763 : Formula × Formula := cutLeft [false,false] index1762

private def index1764 : Formula × Formula := cutRight [false,false] index1762

private def index1765 : Formula × Formula := cutLeft [true] index1763

private def index1766 : Formula × Formula := cutRight [true] index1763

private theorem indexEq1765 : cutSame index1765 := by
  decide +kernel

private def index1767 : Formula × Formula := cutLeft [true] index1766

private def index1768 : Formula × Formula := cutRight [true] index1766

private theorem indexEq1767 : cutSame index1767 := by
  decide +kernel

private def index1769 : Formula × Formula := cutLeft [true] index1768

private def index1770 : Formula × Formula := cutRight [true] index1768

private theorem indexEq1769 : cutSame index1769 := by
  decide +kernel

private theorem indexEq1770 : cutSame index1770 := by
  decide +kernel

private theorem indexEq1768 : cutSame index1768 :=
  cutJoin [true] index1768 (by rfl) (by rfl) indexEq1769 indexEq1770

private theorem indexEq1766 : cutSame index1766 :=
  cutJoin [true] index1766 (by rfl) (by rfl) indexEq1767 indexEq1768

private theorem indexEq1763 : cutSame index1763 :=
  cutJoin [true] index1763 (by rfl) (by rfl) indexEq1765 indexEq1766

private theorem indexEq1764 : cutSame index1764 := by
  decide +kernel

private theorem indexEq1762 : cutSame index1762 :=
  cutJoin [false,false] index1762 (by rfl) (by rfl) indexEq1763 indexEq1764

private theorem indexEq1760 : cutSame index1760 :=
  cutJoin [false,false] index1760 (by rfl) (by rfl) indexEq1761 indexEq1762

private theorem indexEq1758 : cutSame index1758 :=
  cutJoin [false,false] index1758 (by rfl) (by rfl) indexEq1759 indexEq1760

private theorem indexEq1756 : cutSame index1756 :=
  cutJoin [false,false,true,false,false] index1756 (by rfl) (by rfl) indexEq1757 indexEq1758

private theorem indexEq1754 : cutSame index1754 :=
  cutJoin [false,false] index1754 (by rfl) (by rfl) indexEq1755 indexEq1756

private theorem indexEq1752 : cutSame index1752 :=
  cutJoin [false] index1752 (by rfl) (by rfl) indexEq1753 indexEq1754

private theorem indexEq1750 : cutSame index1750 :=
  cutJoin [true] index1750 (by rfl) (by rfl) indexEq1751 indexEq1752

private theorem indexEq1748 : cutSame index1748 :=
  cutJoin [true] index1748 (by rfl) (by rfl) indexEq1749 indexEq1750

private theorem indexEq1746 : cutSame index1746 :=
  cutJoin [true] index1746 (by rfl) (by rfl) indexEq1747 indexEq1748

private theorem indexEq1743 : cutSame index1743 :=
  cutJoin [true] index1743 (by rfl) (by rfl) indexEq1745 indexEq1746

private theorem indexEq1744 : cutSame index1744 := by
  decide +kernel

private theorem indexEq1742 : cutSame index1742 :=
  cutJoin [false,false] index1742 (by rfl) (by rfl) indexEq1743 indexEq1744

private theorem indexEq1740 : cutSame index1740 :=
  cutJoin [false,false] index1740 (by rfl) (by rfl) indexEq1741 indexEq1742

private theorem indexEq1738 : cutSame index1738 :=
  cutJoin [false,false] index1738 (by rfl) (by rfl) indexEq1739 indexEq1740

private theorem indexEq1736 : cutSame index1736 :=
  cutJoin [false,false,true,false,false] index1736 (by rfl) (by rfl) indexEq1737 indexEq1738

private theorem indexEq1734 : cutSame index1734 :=
  cutJoin [false,false] index1734 (by rfl) (by rfl) indexEq1735 indexEq1736

private theorem indexEq1732 : cutSame index1732 :=
  cutJoin [false,false] index1732 (by rfl) (by rfl) indexEq1733 indexEq1734

private theorem indexEq1730 : cutSame index1730 :=
  cutJoin [false,false] index1730 (by rfl) (by rfl) indexEq1731 indexEq1732

private theorem indexEq1727 : cutSame index1727 :=
  cutJoin [false,true,false,false,true,false,false] index1727 (by rfl) (by rfl) indexEq1729 indexEq1730

private def index1771 : Formula × Formula := cutLeft [false,false] index1728

private def index1772 : Formula × Formula := cutRight [false,false] index1728

private theorem indexEq1771 : cutSame index1771 := by
  decide +kernel

private def index1773 : Formula × Formula := cutLeft [false,false] index1772

private def index1774 : Formula × Formula := cutRight [false,false] index1772

private theorem indexEq1773 : cutSame index1773 := by
  decide +kernel

private def index1775 : Formula × Formula := cutLeft [false,false] index1774

private def index1776 : Formula × Formula := cutRight [false,false] index1774

private theorem indexEq1775 : cutSame index1775 := by
  decide +kernel

private def index1777 : Formula × Formula := cutLeft [false,false,true,false,false] index1776

private def index1778 : Formula × Formula := cutRight [false,false,true,false,false] index1776

private theorem indexEq1777 : cutSame index1777 := by
  decide +kernel

private def index1779 : Formula × Formula := cutLeft [false,false] index1778

private def index1780 : Formula × Formula := cutRight [false,false] index1778

private theorem indexEq1779 : cutSame index1779 := by
  decide +kernel

private def index1781 : Formula × Formula := cutLeft [false,false] index1780

private def index1782 : Formula × Formula := cutRight [false,false] index1780

private theorem indexEq1781 : cutSame index1781 := by
  decide +kernel

private def index1783 : Formula × Formula := cutLeft [false,false] index1782

private def index1784 : Formula × Formula := cutRight [false,false] index1782

private def index1785 : Formula × Formula := cutLeft [true] index1783

private def index1786 : Formula × Formula := cutRight [true] index1783

private theorem indexEq1785 : cutSame index1785 := by
  decide +kernel

private def index1787 : Formula × Formula := cutLeft [true] index1786

private def index1788 : Formula × Formula := cutRight [true] index1786

private theorem indexEq1787 : cutSame index1787 := by
  decide +kernel

private def index1789 : Formula × Formula := cutLeft [true] index1788

private def index1790 : Formula × Formula := cutRight [true] index1788

private theorem indexEq1789 : cutSame index1789 := by
  decide +kernel

private theorem indexEq1790 : cutSame index1790 := by
  decide +kernel

private theorem indexEq1788 : cutSame index1788 :=
  cutJoin [true] index1788 (by rfl) (by rfl) indexEq1789 indexEq1790

private theorem indexEq1786 : cutSame index1786 :=
  cutJoin [true] index1786 (by rfl) (by rfl) indexEq1787 indexEq1788

private theorem indexEq1783 : cutSame index1783 :=
  cutJoin [true] index1783 (by rfl) (by rfl) indexEq1785 indexEq1786

private theorem indexEq1784 : cutSame index1784 := by
  decide +kernel

private theorem indexEq1782 : cutSame index1782 :=
  cutJoin [false,false] index1782 (by rfl) (by rfl) indexEq1783 indexEq1784

private theorem indexEq1780 : cutSame index1780 :=
  cutJoin [false,false] index1780 (by rfl) (by rfl) indexEq1781 indexEq1782

private theorem indexEq1778 : cutSame index1778 :=
  cutJoin [false,false] index1778 (by rfl) (by rfl) indexEq1779 indexEq1780

private theorem indexEq1776 : cutSame index1776 :=
  cutJoin [false,false,true,false,false] index1776 (by rfl) (by rfl) indexEq1777 indexEq1778

private theorem indexEq1774 : cutSame index1774 :=
  cutJoin [false,false] index1774 (by rfl) (by rfl) indexEq1775 indexEq1776

private theorem indexEq1772 : cutSame index1772 :=
  cutJoin [false,false] index1772 (by rfl) (by rfl) indexEq1773 indexEq1774

private theorem indexEq1728 : cutSame index1728 :=
  cutJoin [false,false] index1728 (by rfl) (by rfl) indexEq1771 indexEq1772

private theorem indexEq1725 : cutSame index1725 :=
  cutJoin [false,true,false,false,true,false,false] index1725 (by rfl) (by rfl) indexEq1727 indexEq1728

private theorem indexEq1726 : cutSame index1726 := by
  decide +kernel

private theorem indexEq1724 : cutSame index1724 :=
  cutJoin [false,false] index1724 (by rfl) (by rfl) indexEq1725 indexEq1726

private theorem indexEq1721 : cutSame index1721 :=
  cutJoin [false,true,false,false,true,false,false] index1721 (by rfl) (by rfl) indexEq1723 indexEq1724

private def index1791 : Formula × Formula := cutLeft [false,false] index1722

private def index1792 : Formula × Formula := cutRight [false,false] index1722

private theorem indexEq1791 : cutSame index1791 := by
  decide +kernel

private def index1793 : Formula × Formula := cutLeft [false,false] index1792

private def index1794 : Formula × Formula := cutRight [false,false] index1792

private theorem indexEq1793 : cutSame index1793 := by
  decide +kernel

private def index1795 : Formula × Formula := cutLeft [false,false,true,false,false] index1794

private def index1796 : Formula × Formula := cutRight [false,false,true,false,false] index1794

private theorem indexEq1795 : cutSame index1795 := by
  decide +kernel

private def index1797 : Formula × Formula := cutLeft [false,false] index1796

private def index1798 : Formula × Formula := cutRight [false,false] index1796

private theorem indexEq1797 : cutSame index1797 := by
  decide +kernel

private def index1799 : Formula × Formula := cutLeft [false,false] index1798

private def index1800 : Formula × Formula := cutRight [false,false] index1798

private theorem indexEq1799 : cutSame index1799 := by
  decide +kernel

private def index1801 : Formula × Formula := cutLeft [false,false] index1800

private def index1802 : Formula × Formula := cutRight [false,false] index1800

private def index1803 : Formula × Formula := cutLeft [true] index1801

private def index1804 : Formula × Formula := cutRight [true] index1801

private theorem indexEq1803 : cutSame index1803 := by
  decide +kernel

private def index1805 : Formula × Formula := cutLeft [true] index1804

private def index1806 : Formula × Formula := cutRight [true] index1804

private theorem indexEq1805 : cutSame index1805 := by
  decide +kernel

private def index1807 : Formula × Formula := cutLeft [true] index1806

private def index1808 : Formula × Formula := cutRight [true] index1806

private theorem indexEq1807 : cutSame index1807 := by
  decide +kernel

private def index1809 : Formula × Formula := cutLeft [true] index1808

private def index1810 : Formula × Formula := cutRight [true] index1808

private theorem indexEq1809 : cutSame index1809 := by
  decide +kernel

private def index1811 : Formula × Formula := cutLeft [false] index1810

private def index1812 : Formula × Formula := cutRight [false] index1810

private theorem indexEq1811 : cutSame index1811 := by
  decide +kernel

private def index1813 : Formula × Formula := cutLeft [false,false] index1812

private def index1814 : Formula × Formula := cutRight [false,false] index1812

private theorem indexEq1813 : cutSame index1813 := by
  decide +kernel

private def index1815 : Formula × Formula := cutLeft [false,false,true,false,false] index1814

private def index1816 : Formula × Formula := cutRight [false,false,true,false,false] index1814

private theorem indexEq1815 : cutSame index1815 := by
  decide +kernel

private def index1817 : Formula × Formula := cutLeft [false,false] index1816

private def index1818 : Formula × Formula := cutRight [false,false] index1816

private theorem indexEq1817 : cutSame index1817 := by
  decide +kernel

private def index1819 : Formula × Formula := cutLeft [false,false] index1818

private def index1820 : Formula × Formula := cutRight [false,false] index1818

private theorem indexEq1819 : cutSame index1819 := by
  decide +kernel

private def index1821 : Formula × Formula := cutLeft [false,false] index1820

private def index1822 : Formula × Formula := cutRight [false,false] index1820

private def index1823 : Formula × Formula := cutLeft [true] index1821

private def index1824 : Formula × Formula := cutRight [true] index1821

private theorem indexEq1823 : cutSame index1823 := by
  decide +kernel

private def index1825 : Formula × Formula := cutLeft [true] index1824

private def index1826 : Formula × Formula := cutRight [true] index1824

private theorem indexEq1825 : cutSame index1825 := by
  decide +kernel

private def index1827 : Formula × Formula := cutLeft [true] index1826

private def index1828 : Formula × Formula := cutRight [true] index1826

private theorem indexEq1827 : cutSame index1827 := by
  decide +kernel

private theorem indexEq1828 : cutSame index1828 := by
  decide +kernel

private theorem indexEq1826 : cutSame index1826 :=
  cutJoin [true] index1826 (by rfl) (by rfl) indexEq1827 indexEq1828

private theorem indexEq1824 : cutSame index1824 :=
  cutJoin [true] index1824 (by rfl) (by rfl) indexEq1825 indexEq1826

private theorem indexEq1821 : cutSame index1821 :=
  cutJoin [true] index1821 (by rfl) (by rfl) indexEq1823 indexEq1824

private theorem indexEq1822 : cutSame index1822 := by
  decide +kernel

private theorem indexEq1820 : cutSame index1820 :=
  cutJoin [false,false] index1820 (by rfl) (by rfl) indexEq1821 indexEq1822

private theorem indexEq1818 : cutSame index1818 :=
  cutJoin [false,false] index1818 (by rfl) (by rfl) indexEq1819 indexEq1820

private theorem indexEq1816 : cutSame index1816 :=
  cutJoin [false,false] index1816 (by rfl) (by rfl) indexEq1817 indexEq1818

private theorem indexEq1814 : cutSame index1814 :=
  cutJoin [false,false,true,false,false] index1814 (by rfl) (by rfl) indexEq1815 indexEq1816

private theorem indexEq1812 : cutSame index1812 :=
  cutJoin [false,false] index1812 (by rfl) (by rfl) indexEq1813 indexEq1814

private theorem indexEq1810 : cutSame index1810 :=
  cutJoin [false] index1810 (by rfl) (by rfl) indexEq1811 indexEq1812

private theorem indexEq1808 : cutSame index1808 :=
  cutJoin [true] index1808 (by rfl) (by rfl) indexEq1809 indexEq1810

private theorem indexEq1806 : cutSame index1806 :=
  cutJoin [true] index1806 (by rfl) (by rfl) indexEq1807 indexEq1808

private theorem indexEq1804 : cutSame index1804 :=
  cutJoin [true] index1804 (by rfl) (by rfl) indexEq1805 indexEq1806

private theorem indexEq1801 : cutSame index1801 :=
  cutJoin [true] index1801 (by rfl) (by rfl) indexEq1803 indexEq1804

private theorem indexEq1802 : cutSame index1802 := by
  decide +kernel

private theorem indexEq1800 : cutSame index1800 :=
  cutJoin [false,false] index1800 (by rfl) (by rfl) indexEq1801 indexEq1802

private theorem indexEq1798 : cutSame index1798 :=
  cutJoin [false,false] index1798 (by rfl) (by rfl) indexEq1799 indexEq1800

private theorem indexEq1796 : cutSame index1796 :=
  cutJoin [false,false] index1796 (by rfl) (by rfl) indexEq1797 indexEq1798

private theorem indexEq1794 : cutSame index1794 :=
  cutJoin [false,false,true,false,false] index1794 (by rfl) (by rfl) indexEq1795 indexEq1796

private theorem indexEq1792 : cutSame index1792 :=
  cutJoin [false,false] index1792 (by rfl) (by rfl) indexEq1793 indexEq1794

private theorem indexEq1722 : cutSame index1722 :=
  cutJoin [false,false] index1722 (by rfl) (by rfl) indexEq1791 indexEq1792

private theorem indexEq1676 : cutSame index1676 :=
  cutJoin [false,false] index1676 (by rfl) (by rfl) indexEq1721 indexEq1722

private theorem indexEq1673 : cutSame index1673 :=
  cutJoin [false,true,false,false,true,false,false] index1673 (by rfl) (by rfl) indexEq1675 indexEq1676

private def index1829 : Formula × Formula := cutLeft [false,false] index1674

private def index1830 : Formula × Formula := cutRight [false,false] index1674

private def index1831 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1829

private def index1832 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1829

private theorem indexEq1831 : cutSame index1831 := by
  decide +kernel

private def index1833 : Formula × Formula := cutLeft [false,false] index1832

private def index1834 : Formula × Formula := cutRight [false,false] index1832

private def index1835 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1833

private def index1836 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1833

private def index1837 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1835

private def index1838 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1835

private def index1839 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1837

private def index1840 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1837

private theorem indexEq1839 : cutSame index1839 := by
  decide +kernel

private def index1841 : Formula × Formula := cutLeft [false,false] index1840

private def index1842 : Formula × Formula := cutRight [false,false] index1840

private theorem indexEq1841 : cutSame index1841 := by
  decide +kernel

private def index1843 : Formula × Formula := cutLeft [false,false] index1842

private def index1844 : Formula × Formula := cutRight [false,false] index1842

private theorem indexEq1843 : cutSame index1843 := by
  decide +kernel

private def index1845 : Formula × Formula := cutLeft [false,false] index1844

private def index1846 : Formula × Formula := cutRight [false,false] index1844

private theorem indexEq1845 : cutSame index1845 := by
  decide +kernel

private def index1847 : Formula × Formula := cutLeft [false,false,true,false,false] index1846

private def index1848 : Formula × Formula := cutRight [false,false,true,false,false] index1846

private theorem indexEq1847 : cutSame index1847 := by
  decide +kernel

private def index1849 : Formula × Formula := cutLeft [false,false] index1848

private def index1850 : Formula × Formula := cutRight [false,false] index1848

private theorem indexEq1849 : cutSame index1849 := by
  decide +kernel

private def index1851 : Formula × Formula := cutLeft [false,false] index1850

private def index1852 : Formula × Formula := cutRight [false,false] index1850

private theorem indexEq1851 : cutSame index1851 := by
  decide +kernel

private def index1853 : Formula × Formula := cutLeft [false,false] index1852

private def index1854 : Formula × Formula := cutRight [false,false] index1852

private def index1855 : Formula × Formula := cutLeft [true] index1853

private def index1856 : Formula × Formula := cutRight [true] index1853

private theorem indexEq1855 : cutSame index1855 := by
  decide +kernel

private def index1857 : Formula × Formula := cutLeft [true] index1856

private def index1858 : Formula × Formula := cutRight [true] index1856

private theorem indexEq1857 : cutSame index1857 := by
  decide +kernel

private def index1859 : Formula × Formula := cutLeft [true] index1858

private def index1860 : Formula × Formula := cutRight [true] index1858

private theorem indexEq1859 : cutSame index1859 := by
  decide +kernel

private def index1861 : Formula × Formula := cutLeft [true] index1860

private def index1862 : Formula × Formula := cutRight [true] index1860

private theorem indexEq1861 : cutSame index1861 := by
  decide +kernel

private def index1863 : Formula × Formula := cutLeft [false] index1862

private def index1864 : Formula × Formula := cutRight [false] index1862

private theorem indexEq1863 : cutSame index1863 := by
  decide +kernel

private def index1865 : Formula × Formula := cutLeft [false,false] index1864

private def index1866 : Formula × Formula := cutRight [false,false] index1864

private theorem indexEq1865 : cutSame index1865 := by
  decide +kernel

private def index1867 : Formula × Formula := cutLeft [false,false,true,false,false] index1866

private def index1868 : Formula × Formula := cutRight [false,false,true,false,false] index1866

private theorem indexEq1867 : cutSame index1867 := by
  decide +kernel

private def index1869 : Formula × Formula := cutLeft [false,false] index1868

private def index1870 : Formula × Formula := cutRight [false,false] index1868

private theorem indexEq1869 : cutSame index1869 := by
  decide +kernel

private def index1871 : Formula × Formula := cutLeft [false,false] index1870

private def index1872 : Formula × Formula := cutRight [false,false] index1870

private theorem indexEq1871 : cutSame index1871 := by
  decide +kernel

private def index1873 : Formula × Formula := cutLeft [false,false] index1872

private def index1874 : Formula × Formula := cutRight [false,false] index1872

private def index1875 : Formula × Formula := cutLeft [true] index1873

private def index1876 : Formula × Formula := cutRight [true] index1873

private theorem indexEq1875 : cutSame index1875 := by
  decide +kernel

private def index1877 : Formula × Formula := cutLeft [true] index1876

private def index1878 : Formula × Formula := cutRight [true] index1876

private theorem indexEq1877 : cutSame index1877 := by
  decide +kernel

private def index1879 : Formula × Formula := cutLeft [true] index1878

private def index1880 : Formula × Formula := cutRight [true] index1878

private theorem indexEq1879 : cutSame index1879 := by
  decide +kernel

private theorem indexEq1880 : cutSame index1880 := by
  decide +kernel

private theorem indexEq1878 : cutSame index1878 :=
  cutJoin [true] index1878 (by rfl) (by rfl) indexEq1879 indexEq1880

private theorem indexEq1876 : cutSame index1876 :=
  cutJoin [true] index1876 (by rfl) (by rfl) indexEq1877 indexEq1878

private theorem indexEq1873 : cutSame index1873 :=
  cutJoin [true] index1873 (by rfl) (by rfl) indexEq1875 indexEq1876

private theorem indexEq1874 : cutSame index1874 := by
  decide +kernel

private theorem indexEq1872 : cutSame index1872 :=
  cutJoin [false,false] index1872 (by rfl) (by rfl) indexEq1873 indexEq1874

private theorem indexEq1870 : cutSame index1870 :=
  cutJoin [false,false] index1870 (by rfl) (by rfl) indexEq1871 indexEq1872

private theorem indexEq1868 : cutSame index1868 :=
  cutJoin [false,false] index1868 (by rfl) (by rfl) indexEq1869 indexEq1870

private theorem indexEq1866 : cutSame index1866 :=
  cutJoin [false,false,true,false,false] index1866 (by rfl) (by rfl) indexEq1867 indexEq1868

private theorem indexEq1864 : cutSame index1864 :=
  cutJoin [false,false] index1864 (by rfl) (by rfl) indexEq1865 indexEq1866

private theorem indexEq1862 : cutSame index1862 :=
  cutJoin [false] index1862 (by rfl) (by rfl) indexEq1863 indexEq1864

private theorem indexEq1860 : cutSame index1860 :=
  cutJoin [true] index1860 (by rfl) (by rfl) indexEq1861 indexEq1862

private theorem indexEq1858 : cutSame index1858 :=
  cutJoin [true] index1858 (by rfl) (by rfl) indexEq1859 indexEq1860

private theorem indexEq1856 : cutSame index1856 :=
  cutJoin [true] index1856 (by rfl) (by rfl) indexEq1857 indexEq1858

private theorem indexEq1853 : cutSame index1853 :=
  cutJoin [true] index1853 (by rfl) (by rfl) indexEq1855 indexEq1856

private theorem indexEq1854 : cutSame index1854 := by
  decide +kernel

private theorem indexEq1852 : cutSame index1852 :=
  cutJoin [false,false] index1852 (by rfl) (by rfl) indexEq1853 indexEq1854

private theorem indexEq1850 : cutSame index1850 :=
  cutJoin [false,false] index1850 (by rfl) (by rfl) indexEq1851 indexEq1852

private theorem indexEq1848 : cutSame index1848 :=
  cutJoin [false,false] index1848 (by rfl) (by rfl) indexEq1849 indexEq1850

private theorem indexEq1846 : cutSame index1846 :=
  cutJoin [false,false,true,false,false] index1846 (by rfl) (by rfl) indexEq1847 indexEq1848

private theorem indexEq1844 : cutSame index1844 :=
  cutJoin [false,false] index1844 (by rfl) (by rfl) indexEq1845 indexEq1846

private theorem indexEq1842 : cutSame index1842 :=
  cutJoin [false,false] index1842 (by rfl) (by rfl) indexEq1843 indexEq1844

private theorem indexEq1840 : cutSame index1840 :=
  cutJoin [false,false] index1840 (by rfl) (by rfl) indexEq1841 indexEq1842

private theorem indexEq1837 : cutSame index1837 :=
  cutJoin [false,true,false,false,true,false,false] index1837 (by rfl) (by rfl) indexEq1839 indexEq1840

private theorem indexEq1838 : cutSame index1838 := by
  decide +kernel

private theorem indexEq1835 : cutSame index1835 :=
  cutJoin [false,true,false,false,true,false,false] index1835 (by rfl) (by rfl) indexEq1837 indexEq1838

private def index1881 : Formula × Formula := cutLeft [false,false] index1836

private def index1882 : Formula × Formula := cutRight [false,false] index1836

private theorem indexEq1881 : cutSame index1881 := by
  decide +kernel

private def index1883 : Formula × Formula := cutLeft [false,false] index1882

private def index1884 : Formula × Formula := cutRight [false,false] index1882

private theorem indexEq1883 : cutSame index1883 := by
  decide +kernel

private def index1885 : Formula × Formula := cutLeft [false,false] index1884

private def index1886 : Formula × Formula := cutRight [false,false] index1884

private theorem indexEq1885 : cutSame index1885 := by
  decide +kernel

private def index1887 : Formula × Formula := cutLeft [false,false,true,false,false] index1886

private def index1888 : Formula × Formula := cutRight [false,false,true,false,false] index1886

private theorem indexEq1887 : cutSame index1887 := by
  decide +kernel

private def index1889 : Formula × Formula := cutLeft [false,false] index1888

private def index1890 : Formula × Formula := cutRight [false,false] index1888

private theorem indexEq1889 : cutSame index1889 := by
  decide +kernel

private def index1891 : Formula × Formula := cutLeft [false,false] index1890

private def index1892 : Formula × Formula := cutRight [false,false] index1890

private theorem indexEq1891 : cutSame index1891 := by
  decide +kernel

private def index1893 : Formula × Formula := cutLeft [false,false] index1892

private def index1894 : Formula × Formula := cutRight [false,false] index1892

private def index1895 : Formula × Formula := cutLeft [true] index1893

private def index1896 : Formula × Formula := cutRight [true] index1893

private theorem indexEq1895 : cutSame index1895 := by
  decide +kernel

private def index1897 : Formula × Formula := cutLeft [true] index1896

private def index1898 : Formula × Formula := cutRight [true] index1896

private theorem indexEq1897 : cutSame index1897 := by
  decide +kernel

private def index1899 : Formula × Formula := cutLeft [true] index1898

private def index1900 : Formula × Formula := cutRight [true] index1898

private theorem indexEq1899 : cutSame index1899 := by
  decide +kernel

private theorem indexEq1900 : cutSame index1900 := by
  decide +kernel

private theorem indexEq1898 : cutSame index1898 :=
  cutJoin [true] index1898 (by rfl) (by rfl) indexEq1899 indexEq1900

private theorem indexEq1896 : cutSame index1896 :=
  cutJoin [true] index1896 (by rfl) (by rfl) indexEq1897 indexEq1898

private theorem indexEq1893 : cutSame index1893 :=
  cutJoin [true] index1893 (by rfl) (by rfl) indexEq1895 indexEq1896

private theorem indexEq1894 : cutSame index1894 := by
  decide +kernel

private theorem indexEq1892 : cutSame index1892 :=
  cutJoin [false,false] index1892 (by rfl) (by rfl) indexEq1893 indexEq1894

private theorem indexEq1890 : cutSame index1890 :=
  cutJoin [false,false] index1890 (by rfl) (by rfl) indexEq1891 indexEq1892

private theorem indexEq1888 : cutSame index1888 :=
  cutJoin [false,false] index1888 (by rfl) (by rfl) indexEq1889 indexEq1890

private theorem indexEq1886 : cutSame index1886 :=
  cutJoin [false,false,true,false,false] index1886 (by rfl) (by rfl) indexEq1887 indexEq1888

private theorem indexEq1884 : cutSame index1884 :=
  cutJoin [false,false] index1884 (by rfl) (by rfl) indexEq1885 indexEq1886

private theorem indexEq1882 : cutSame index1882 :=
  cutJoin [false,false] index1882 (by rfl) (by rfl) indexEq1883 indexEq1884

private theorem indexEq1836 : cutSame index1836 :=
  cutJoin [false,false] index1836 (by rfl) (by rfl) indexEq1881 indexEq1882

private theorem indexEq1833 : cutSame index1833 :=
  cutJoin [false,true,false,false,true,false,false] index1833 (by rfl) (by rfl) indexEq1835 indexEq1836

private theorem indexEq1834 : cutSame index1834 := by
  decide +kernel

private theorem indexEq1832 : cutSame index1832 :=
  cutJoin [false,false] index1832 (by rfl) (by rfl) indexEq1833 indexEq1834

private theorem indexEq1829 : cutSame index1829 :=
  cutJoin [false,true,false,false,true,false,false] index1829 (by rfl) (by rfl) indexEq1831 indexEq1832

private def index1901 : Formula × Formula := cutLeft [false,false] index1830

private def index1902 : Formula × Formula := cutRight [false,false] index1830

private theorem indexEq1901 : cutSame index1901 := by
  decide +kernel

private def index1903 : Formula × Formula := cutLeft [false,false] index1902

private def index1904 : Formula × Formula := cutRight [false,false] index1902

private theorem indexEq1903 : cutSame index1903 := by
  decide +kernel

private def index1905 : Formula × Formula := cutLeft [false,false,true,false,false] index1904

private def index1906 : Formula × Formula := cutRight [false,false,true,false,false] index1904

private theorem indexEq1905 : cutSame index1905 := by
  decide +kernel

private def index1907 : Formula × Formula := cutLeft [false,false] index1906

private def index1908 : Formula × Formula := cutRight [false,false] index1906

private theorem indexEq1907 : cutSame index1907 := by
  decide +kernel

private def index1909 : Formula × Formula := cutLeft [false,false] index1908

private def index1910 : Formula × Formula := cutRight [false,false] index1908

private theorem indexEq1909 : cutSame index1909 := by
  decide +kernel

private def index1911 : Formula × Formula := cutLeft [false,false] index1910

private def index1912 : Formula × Formula := cutRight [false,false] index1910

private def index1913 : Formula × Formula := cutLeft [true] index1911

private def index1914 : Formula × Formula := cutRight [true] index1911

private theorem indexEq1913 : cutSame index1913 := by
  decide +kernel

private def index1915 : Formula × Formula := cutLeft [true] index1914

private def index1916 : Formula × Formula := cutRight [true] index1914

private theorem indexEq1915 : cutSame index1915 := by
  decide +kernel

private def index1917 : Formula × Formula := cutLeft [true] index1916

private def index1918 : Formula × Formula := cutRight [true] index1916

private theorem indexEq1917 : cutSame index1917 := by
  decide +kernel

private theorem indexEq1918 : cutSame index1918 := by
  decide +kernel

private theorem indexEq1916 : cutSame index1916 :=
  cutJoin [true] index1916 (by rfl) (by rfl) indexEq1917 indexEq1918

private theorem indexEq1914 : cutSame index1914 :=
  cutJoin [true] index1914 (by rfl) (by rfl) indexEq1915 indexEq1916

private theorem indexEq1911 : cutSame index1911 :=
  cutJoin [true] index1911 (by rfl) (by rfl) indexEq1913 indexEq1914

private theorem indexEq1912 : cutSame index1912 := by
  decide +kernel

private theorem indexEq1910 : cutSame index1910 :=
  cutJoin [false,false] index1910 (by rfl) (by rfl) indexEq1911 indexEq1912

private theorem indexEq1908 : cutSame index1908 :=
  cutJoin [false,false] index1908 (by rfl) (by rfl) indexEq1909 indexEq1910

private theorem indexEq1906 : cutSame index1906 :=
  cutJoin [false,false] index1906 (by rfl) (by rfl) indexEq1907 indexEq1908

private theorem indexEq1904 : cutSame index1904 :=
  cutJoin [false,false,true,false,false] index1904 (by rfl) (by rfl) indexEq1905 indexEq1906

private theorem indexEq1902 : cutSame index1902 :=
  cutJoin [false,false] index1902 (by rfl) (by rfl) indexEq1903 indexEq1904

private theorem indexEq1830 : cutSame index1830 :=
  cutJoin [false,false] index1830 (by rfl) (by rfl) indexEq1901 indexEq1902

private theorem indexEq1674 : cutSame index1674 :=
  cutJoin [false,false] index1674 (by rfl) (by rfl) indexEq1829 indexEq1830

private theorem indexEq1671 : cutSame index1671 :=
  cutJoin [false,true,false,false,true,false,false] index1671 (by rfl) (by rfl) indexEq1673 indexEq1674

private theorem indexEq1672 : cutSame index1672 := by
  decide +kernel

private theorem indexEq1670 : cutSame index1670 :=
  cutJoin [false,false] index1670 (by rfl) (by rfl) indexEq1671 indexEq1672

private theorem indexEq1667 : cutSame index1667 :=
  cutJoin [false,true,false,false,true,false,false] index1667 (by rfl) (by rfl) indexEq1669 indexEq1670

private theorem indexEq1668 : cutSame index1668 := by
  decide +kernel

private theorem indexEq1666 : cutSame index1666 :=
  cutJoin [false,false] index1666 (by rfl) (by rfl) indexEq1667 indexEq1668

private theorem indexEq1506 : cutSame index1506 :=
  cutJoin [false,false,true,false,false,true,false,false] index1506 (by rfl) (by rfl) indexEq1665 indexEq1666

private theorem indexEq1504 : cutSame index1504 :=
  cutJoin [false,false] index1504 (by rfl) (by rfl) indexEq1505 indexEq1506

private theorem indexEq1502 : cutSame index1502 :=
  cutJoin [false,false,true] index1502 (by rfl) (by rfl) indexEq1503 indexEq1504

private theorem indexEq1500 : cutSame index1500 :=
  cutJoin [false,false] index1500 (by rfl) (by rfl) indexEq1501 indexEq1502

private theorem indexEq1450 : cutSame index1450 :=
  cutJoin [false,false,true] index1450 (by rfl) (by rfl) indexEq1499 indexEq1500

private theorem indexEq1402 : cutSame index1402 :=
  cutJoin [false] index1402 (by rfl) (by rfl) indexEq1449 indexEq1450

private theorem indexEq0882 : cutSame index0882 :=
  cutJoin [false] index0882 (by rfl) (by rfl) indexEq1401 indexEq1402

private theorem indexEq0834 : cutSame index0834 :=
  cutJoin [false] index0834 (by rfl) (by rfl) indexEq0881 indexEq0882

private theorem indexEq0832 : cutSame index0832 :=
  cutJoin [] index0832 (by rfl) (by rfl) indexEq0833 indexEq0834

private theorem indexEq0829 : cutSame index0829 :=
  cutJoin [true] index0829 (by rfl) (by rfl) indexEq0831 indexEq0832

private def index1919 : Formula × Formula := cutLeft [false,true] index0830

private def index1920 : Formula × Formula := cutRight [false,true] index0830

private theorem indexEq1919 : cutSame index1919 := by
  decide +kernel

private def index1921 : Formula × Formula := cutLeft [] index1920

private def index1922 : Formula × Formula := cutRight [] index1920

private def index1923 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1921

private def index1924 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1921

private theorem indexEq1923 : cutSame index1923 := by
  decide +kernel

private def index1925 : Formula × Formula := cutLeft [false,false] index1924

private def index1926 : Formula × Formula := cutRight [false,false] index1924

private def index1927 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1925

private def index1928 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1925

private theorem indexEq1927 : cutSame index1927 := by
  decide +kernel

private def index1929 : Formula × Formula := cutLeft [false,false] index1928

private def index1930 : Formula × Formula := cutRight [false,false] index1928

private theorem indexEq1929 : cutSame index1929 := by
  decide +kernel

private def index1931 : Formula × Formula := cutLeft [false,false] index1930

private def index1932 : Formula × Formula := cutRight [false,false] index1930

private theorem indexEq1931 : cutSame index1931 := by
  decide +kernel

private def index1933 : Formula × Formula := cutLeft [false,false] index1932

private def index1934 : Formula × Formula := cutRight [false,false] index1932

private theorem indexEq1933 : cutSame index1933 := by
  decide +kernel

private def index1935 : Formula × Formula := cutLeft [false,false,true,false,false] index1934

private def index1936 : Formula × Formula := cutRight [false,false,true,false,false] index1934

private theorem indexEq1935 : cutSame index1935 := by
  decide +kernel

private def index1937 : Formula × Formula := cutLeft [false,false] index1936

private def index1938 : Formula × Formula := cutRight [false,false] index1936

private theorem indexEq1937 : cutSame index1937 := by
  decide +kernel

private def index1939 : Formula × Formula := cutLeft [false,false] index1938

private def index1940 : Formula × Formula := cutRight [false,false] index1938

private theorem indexEq1939 : cutSame index1939 := by
  decide +kernel

private def index1941 : Formula × Formula := cutLeft [false,false] index1940

private def index1942 : Formula × Formula := cutRight [false,false] index1940

private def index1943 : Formula × Formula := cutLeft [true] index1941

private def index1944 : Formula × Formula := cutRight [true] index1941

private theorem indexEq1943 : cutSame index1943 := by
  decide +kernel

private def index1945 : Formula × Formula := cutLeft [true] index1944

private def index1946 : Formula × Formula := cutRight [true] index1944

private theorem indexEq1945 : cutSame index1945 := by
  decide +kernel

private def index1947 : Formula × Formula := cutLeft [true] index1946

private def index1948 : Formula × Formula := cutRight [true] index1946

private theorem indexEq1947 : cutSame index1947 := by
  decide +kernel

private def index1949 : Formula × Formula := cutLeft [true] index1948

private def index1950 : Formula × Formula := cutRight [true] index1948

private theorem indexEq1949 : cutSame index1949 := by
  decide +kernel

private def index1951 : Formula × Formula := cutLeft [false] index1950

private def index1952 : Formula × Formula := cutRight [false] index1950

private theorem indexEq1951 : cutSame index1951 := by
  decide +kernel

private def index1953 : Formula × Formula := cutLeft [false,false] index1952

private def index1954 : Formula × Formula := cutRight [false,false] index1952

private theorem indexEq1953 : cutSame index1953 := by
  decide +kernel

private def index1955 : Formula × Formula := cutLeft [false,false,true,false,false] index1954

private def index1956 : Formula × Formula := cutRight [false,false,true,false,false] index1954

private theorem indexEq1955 : cutSame index1955 := by
  decide +kernel

private def index1957 : Formula × Formula := cutLeft [false,false] index1956

private def index1958 : Formula × Formula := cutRight [false,false] index1956

private theorem indexEq1957 : cutSame index1957 := by
  decide +kernel

private def index1959 : Formula × Formula := cutLeft [false,false] index1958

private def index1960 : Formula × Formula := cutRight [false,false] index1958

private theorem indexEq1959 : cutSame index1959 := by
  decide +kernel

private def index1961 : Formula × Formula := cutLeft [false,false] index1960

private def index1962 : Formula × Formula := cutRight [false,false] index1960

private def index1963 : Formula × Formula := cutLeft [true] index1961

private def index1964 : Formula × Formula := cutRight [true] index1961

private theorem indexEq1963 : cutSame index1963 := by
  decide +kernel

private def index1965 : Formula × Formula := cutLeft [true] index1964

private def index1966 : Formula × Formula := cutRight [true] index1964

private theorem indexEq1965 : cutSame index1965 := by
  decide +kernel

private def index1967 : Formula × Formula := cutLeft [true] index1966

private def index1968 : Formula × Formula := cutRight [true] index1966

private theorem indexEq1967 : cutSame index1967 := by
  decide +kernel

private theorem indexEq1968 : cutSame index1968 := by
  decide +kernel

private theorem indexEq1966 : cutSame index1966 :=
  cutJoin [true] index1966 (by rfl) (by rfl) indexEq1967 indexEq1968

private theorem indexEq1964 : cutSame index1964 :=
  cutJoin [true] index1964 (by rfl) (by rfl) indexEq1965 indexEq1966

private theorem indexEq1961 : cutSame index1961 :=
  cutJoin [true] index1961 (by rfl) (by rfl) indexEq1963 indexEq1964

private theorem indexEq1962 : cutSame index1962 := by
  decide +kernel

private theorem indexEq1960 : cutSame index1960 :=
  cutJoin [false,false] index1960 (by rfl) (by rfl) indexEq1961 indexEq1962

private theorem indexEq1958 : cutSame index1958 :=
  cutJoin [false,false] index1958 (by rfl) (by rfl) indexEq1959 indexEq1960

private theorem indexEq1956 : cutSame index1956 :=
  cutJoin [false,false] index1956 (by rfl) (by rfl) indexEq1957 indexEq1958

private theorem indexEq1954 : cutSame index1954 :=
  cutJoin [false,false,true,false,false] index1954 (by rfl) (by rfl) indexEq1955 indexEq1956

private theorem indexEq1952 : cutSame index1952 :=
  cutJoin [false,false] index1952 (by rfl) (by rfl) indexEq1953 indexEq1954

private theorem indexEq1950 : cutSame index1950 :=
  cutJoin [false] index1950 (by rfl) (by rfl) indexEq1951 indexEq1952

private theorem indexEq1948 : cutSame index1948 :=
  cutJoin [true] index1948 (by rfl) (by rfl) indexEq1949 indexEq1950

private theorem indexEq1946 : cutSame index1946 :=
  cutJoin [true] index1946 (by rfl) (by rfl) indexEq1947 indexEq1948

private theorem indexEq1944 : cutSame index1944 :=
  cutJoin [true] index1944 (by rfl) (by rfl) indexEq1945 indexEq1946

private theorem indexEq1941 : cutSame index1941 :=
  cutJoin [true] index1941 (by rfl) (by rfl) indexEq1943 indexEq1944

private theorem indexEq1942 : cutSame index1942 := by
  decide +kernel

private theorem indexEq1940 : cutSame index1940 :=
  cutJoin [false,false] index1940 (by rfl) (by rfl) indexEq1941 indexEq1942

private theorem indexEq1938 : cutSame index1938 :=
  cutJoin [false,false] index1938 (by rfl) (by rfl) indexEq1939 indexEq1940

private theorem indexEq1936 : cutSame index1936 :=
  cutJoin [false,false] index1936 (by rfl) (by rfl) indexEq1937 indexEq1938

private theorem indexEq1934 : cutSame index1934 :=
  cutJoin [false,false,true,false,false] index1934 (by rfl) (by rfl) indexEq1935 indexEq1936

private theorem indexEq1932 : cutSame index1932 :=
  cutJoin [false,false] index1932 (by rfl) (by rfl) indexEq1933 indexEq1934

private theorem indexEq1930 : cutSame index1930 :=
  cutJoin [false,false] index1930 (by rfl) (by rfl) indexEq1931 indexEq1932

private theorem indexEq1928 : cutSame index1928 :=
  cutJoin [false,false] index1928 (by rfl) (by rfl) indexEq1929 indexEq1930

private theorem indexEq1925 : cutSame index1925 :=
  cutJoin [false,true,false,false,true,false,false] index1925 (by rfl) (by rfl) indexEq1927 indexEq1928

private theorem indexEq1926 : cutSame index1926 := by
  decide +kernel

private theorem indexEq1924 : cutSame index1924 :=
  cutJoin [false,false] index1924 (by rfl) (by rfl) indexEq1925 indexEq1926

private theorem indexEq1921 : cutSame index1921 :=
  cutJoin [false,true,false,false,true,false,false] index1921 (by rfl) (by rfl) indexEq1923 indexEq1924

private def index1969 : Formula × Formula := cutLeft [true] index1922

private def index1970 : Formula × Formula := cutRight [true] index1922

private theorem indexEq1969 : cutSame index1969 := by
  decide +kernel

private def index1971 : Formula × Formula := cutLeft [] index1970

private def index1972 : Formula × Formula := cutRight [] index1970

private def index1973 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1971

private def index1974 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1971

private theorem indexEq1973 : cutSame index1973 := by
  decide +kernel

private def index1975 : Formula × Formula := cutLeft [false,false] index1974

private def index1976 : Formula × Formula := cutRight [false,false] index1974

private def index1977 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index1975

private def index1978 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index1975

private theorem indexEq1977 : cutSame index1977 := by
  decide +kernel

private def index1979 : Formula × Formula := cutLeft [false,false] index1978

private def index1980 : Formula × Formula := cutRight [false,false] index1978

private theorem indexEq1979 : cutSame index1979 := by
  decide +kernel

private def index1981 : Formula × Formula := cutLeft [false,false] index1980

private def index1982 : Formula × Formula := cutRight [false,false] index1980

private theorem indexEq1981 : cutSame index1981 := by
  decide +kernel

private def index1983 : Formula × Formula := cutLeft [false,false] index1982

private def index1984 : Formula × Formula := cutRight [false,false] index1982

private theorem indexEq1983 : cutSame index1983 := by
  decide +kernel

private def index1985 : Formula × Formula := cutLeft [false,false,true,false,false] index1984

private def index1986 : Formula × Formula := cutRight [false,false,true,false,false] index1984

private theorem indexEq1985 : cutSame index1985 := by
  decide +kernel

private def index1987 : Formula × Formula := cutLeft [false,false] index1986

private def index1988 : Formula × Formula := cutRight [false,false] index1986

private theorem indexEq1987 : cutSame index1987 := by
  decide +kernel

private def index1989 : Formula × Formula := cutLeft [false,false] index1988

private def index1990 : Formula × Formula := cutRight [false,false] index1988

private theorem indexEq1989 : cutSame index1989 := by
  decide +kernel

private def index1991 : Formula × Formula := cutLeft [false,false] index1990

private def index1992 : Formula × Formula := cutRight [false,false] index1990

private def index1993 : Formula × Formula := cutLeft [true] index1991

private def index1994 : Formula × Formula := cutRight [true] index1991

private theorem indexEq1993 : cutSame index1993 := by
  decide +kernel

private def index1995 : Formula × Formula := cutLeft [true] index1994

private def index1996 : Formula × Formula := cutRight [true] index1994

private theorem indexEq1995 : cutSame index1995 := by
  decide +kernel

private def index1997 : Formula × Formula := cutLeft [true] index1996

private def index1998 : Formula × Formula := cutRight [true] index1996

private theorem indexEq1997 : cutSame index1997 := by
  decide +kernel

private def index1999 : Formula × Formula := cutLeft [true] index1998

private def index2000 : Formula × Formula := cutRight [true] index1998

private theorem indexEq1999 : cutSame index1999 := by
  decide +kernel

private def index2001 : Formula × Formula := cutLeft [false] index2000

private def index2002 : Formula × Formula := cutRight [false] index2000

private theorem indexEq2001 : cutSame index2001 := by
  decide +kernel

private def index2003 : Formula × Formula := cutLeft [false,false] index2002

private def index2004 : Formula × Formula := cutRight [false,false] index2002

private theorem indexEq2003 : cutSame index2003 := by
  decide +kernel

private def index2005 : Formula × Formula := cutLeft [false,false,true,false,false] index2004

private def index2006 : Formula × Formula := cutRight [false,false,true,false,false] index2004

private theorem indexEq2005 : cutSame index2005 := by
  decide +kernel

private def index2007 : Formula × Formula := cutLeft [false,false] index2006

private def index2008 : Formula × Formula := cutRight [false,false] index2006

private theorem indexEq2007 : cutSame index2007 := by
  decide +kernel

private def index2009 : Formula × Formula := cutLeft [false,false] index2008

private def index2010 : Formula × Formula := cutRight [false,false] index2008

private theorem indexEq2009 : cutSame index2009 := by
  decide +kernel

private def index2011 : Formula × Formula := cutLeft [false,false] index2010

private def index2012 : Formula × Formula := cutRight [false,false] index2010

private def index2013 : Formula × Formula := cutLeft [true] index2011

private def index2014 : Formula × Formula := cutRight [true] index2011

private theorem indexEq2013 : cutSame index2013 := by
  decide +kernel

private def index2015 : Formula × Formula := cutLeft [true] index2014

private def index2016 : Formula × Formula := cutRight [true] index2014

private theorem indexEq2015 : cutSame index2015 := by
  decide +kernel

private def index2017 : Formula × Formula := cutLeft [true] index2016

private def index2018 : Formula × Formula := cutRight [true] index2016

private theorem indexEq2017 : cutSame index2017 := by
  decide +kernel

private theorem indexEq2018 : cutSame index2018 := by
  decide +kernel

private theorem indexEq2016 : cutSame index2016 :=
  cutJoin [true] index2016 (by rfl) (by rfl) indexEq2017 indexEq2018

private theorem indexEq2014 : cutSame index2014 :=
  cutJoin [true] index2014 (by rfl) (by rfl) indexEq2015 indexEq2016

private theorem indexEq2011 : cutSame index2011 :=
  cutJoin [true] index2011 (by rfl) (by rfl) indexEq2013 indexEq2014

private theorem indexEq2012 : cutSame index2012 := by
  decide +kernel

private theorem indexEq2010 : cutSame index2010 :=
  cutJoin [false,false] index2010 (by rfl) (by rfl) indexEq2011 indexEq2012

private theorem indexEq2008 : cutSame index2008 :=
  cutJoin [false,false] index2008 (by rfl) (by rfl) indexEq2009 indexEq2010

private theorem indexEq2006 : cutSame index2006 :=
  cutJoin [false,false] index2006 (by rfl) (by rfl) indexEq2007 indexEq2008

private theorem indexEq2004 : cutSame index2004 :=
  cutJoin [false,false,true,false,false] index2004 (by rfl) (by rfl) indexEq2005 indexEq2006

private theorem indexEq2002 : cutSame index2002 :=
  cutJoin [false,false] index2002 (by rfl) (by rfl) indexEq2003 indexEq2004

private theorem indexEq2000 : cutSame index2000 :=
  cutJoin [false] index2000 (by rfl) (by rfl) indexEq2001 indexEq2002

private theorem indexEq1998 : cutSame index1998 :=
  cutJoin [true] index1998 (by rfl) (by rfl) indexEq1999 indexEq2000

private theorem indexEq1996 : cutSame index1996 :=
  cutJoin [true] index1996 (by rfl) (by rfl) indexEq1997 indexEq1998

private theorem indexEq1994 : cutSame index1994 :=
  cutJoin [true] index1994 (by rfl) (by rfl) indexEq1995 indexEq1996

private theorem indexEq1991 : cutSame index1991 :=
  cutJoin [true] index1991 (by rfl) (by rfl) indexEq1993 indexEq1994

private theorem indexEq1992 : cutSame index1992 := by
  decide +kernel

private theorem indexEq1990 : cutSame index1990 :=
  cutJoin [false,false] index1990 (by rfl) (by rfl) indexEq1991 indexEq1992

private theorem indexEq1988 : cutSame index1988 :=
  cutJoin [false,false] index1988 (by rfl) (by rfl) indexEq1989 indexEq1990

private theorem indexEq1986 : cutSame index1986 :=
  cutJoin [false,false] index1986 (by rfl) (by rfl) indexEq1987 indexEq1988

private theorem indexEq1984 : cutSame index1984 :=
  cutJoin [false,false,true,false,false] index1984 (by rfl) (by rfl) indexEq1985 indexEq1986

private theorem indexEq1982 : cutSame index1982 :=
  cutJoin [false,false] index1982 (by rfl) (by rfl) indexEq1983 indexEq1984

private theorem indexEq1980 : cutSame index1980 :=
  cutJoin [false,false] index1980 (by rfl) (by rfl) indexEq1981 indexEq1982

private theorem indexEq1978 : cutSame index1978 :=
  cutJoin [false,false] index1978 (by rfl) (by rfl) indexEq1979 indexEq1980

private theorem indexEq1975 : cutSame index1975 :=
  cutJoin [false,true,false,false,true,false,false] index1975 (by rfl) (by rfl) indexEq1977 indexEq1978

private theorem indexEq1976 : cutSame index1976 := by
  decide +kernel

private theorem indexEq1974 : cutSame index1974 :=
  cutJoin [false,false] index1974 (by rfl) (by rfl) indexEq1975 indexEq1976

private theorem indexEq1971 : cutSame index1971 :=
  cutJoin [false,true,false,false,true,false,false] index1971 (by rfl) (by rfl) indexEq1973 indexEq1974

private def index2019 : Formula × Formula := cutLeft [true] index1972

private def index2020 : Formula × Formula := cutRight [true] index1972

private theorem indexEq2019 : cutSame index2019 := by
  decide +kernel

private def index2021 : Formula × Formula := cutLeft [] index2020

private def index2022 : Formula × Formula := cutRight [] index2020

private def index2023 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2021

private def index2024 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2021

private theorem indexEq2023 : cutSame index2023 := by
  decide +kernel

private def index2025 : Formula × Formula := cutLeft [false,false] index2024

private def index2026 : Formula × Formula := cutRight [false,false] index2024

private def index2027 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2025

private def index2028 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2025

private theorem indexEq2027 : cutSame index2027 := by
  decide +kernel

private def index2029 : Formula × Formula := cutLeft [false,false] index2028

private def index2030 : Formula × Formula := cutRight [false,false] index2028

private theorem indexEq2029 : cutSame index2029 := by
  decide +kernel

private def index2031 : Formula × Formula := cutLeft [false,false] index2030

private def index2032 : Formula × Formula := cutRight [false,false] index2030

private theorem indexEq2031 : cutSame index2031 := by
  decide +kernel

private def index2033 : Formula × Formula := cutLeft [false,false] index2032

private def index2034 : Formula × Formula := cutRight [false,false] index2032

private theorem indexEq2033 : cutSame index2033 := by
  decide +kernel

private def index2035 : Formula × Formula := cutLeft [false,false,true,false,false] index2034

private def index2036 : Formula × Formula := cutRight [false,false,true,false,false] index2034

private theorem indexEq2035 : cutSame index2035 := by
  decide +kernel

private def index2037 : Formula × Formula := cutLeft [false,false] index2036

private def index2038 : Formula × Formula := cutRight [false,false] index2036

private theorem indexEq2037 : cutSame index2037 := by
  decide +kernel

private def index2039 : Formula × Formula := cutLeft [false,false] index2038

private def index2040 : Formula × Formula := cutRight [false,false] index2038

private theorem indexEq2039 : cutSame index2039 := by
  decide +kernel

private def index2041 : Formula × Formula := cutLeft [false,false] index2040

private def index2042 : Formula × Formula := cutRight [false,false] index2040

private def index2043 : Formula × Formula := cutLeft [true] index2041

private def index2044 : Formula × Formula := cutRight [true] index2041

private theorem indexEq2043 : cutSame index2043 := by
  decide +kernel

private def index2045 : Formula × Formula := cutLeft [true] index2044

private def index2046 : Formula × Formula := cutRight [true] index2044

private theorem indexEq2045 : cutSame index2045 := by
  decide +kernel

private def index2047 : Formula × Formula := cutLeft [true] index2046

private def index2048 : Formula × Formula := cutRight [true] index2046

private theorem indexEq2047 : cutSame index2047 := by
  decide +kernel

private def index2049 : Formula × Formula := cutLeft [true] index2048

private def index2050 : Formula × Formula := cutRight [true] index2048

private theorem indexEq2049 : cutSame index2049 := by
  decide +kernel

private def index2051 : Formula × Formula := cutLeft [false] index2050

private def index2052 : Formula × Formula := cutRight [false] index2050

private theorem indexEq2051 : cutSame index2051 := by
  decide +kernel

private def index2053 : Formula × Formula := cutLeft [false,false] index2052

private def index2054 : Formula × Formula := cutRight [false,false] index2052

private theorem indexEq2053 : cutSame index2053 := by
  decide +kernel

private def index2055 : Formula × Formula := cutLeft [false,false,true,false,false] index2054

private def index2056 : Formula × Formula := cutRight [false,false,true,false,false] index2054

private theorem indexEq2055 : cutSame index2055 := by
  decide +kernel

private def index2057 : Formula × Formula := cutLeft [false,false] index2056

private def index2058 : Formula × Formula := cutRight [false,false] index2056

private theorem indexEq2057 : cutSame index2057 := by
  decide +kernel

private def index2059 : Formula × Formula := cutLeft [false,false] index2058

private def index2060 : Formula × Formula := cutRight [false,false] index2058

private theorem indexEq2059 : cutSame index2059 := by
  decide +kernel

private def index2061 : Formula × Formula := cutLeft [false,false] index2060

private def index2062 : Formula × Formula := cutRight [false,false] index2060

private def index2063 : Formula × Formula := cutLeft [true] index2061

private def index2064 : Formula × Formula := cutRight [true] index2061

private theorem indexEq2063 : cutSame index2063 := by
  decide +kernel

private def index2065 : Formula × Formula := cutLeft [true] index2064

private def index2066 : Formula × Formula := cutRight [true] index2064

private theorem indexEq2065 : cutSame index2065 := by
  decide +kernel

private def index2067 : Formula × Formula := cutLeft [true] index2066

private def index2068 : Formula × Formula := cutRight [true] index2066

private theorem indexEq2067 : cutSame index2067 := by
  decide +kernel

private theorem indexEq2068 : cutSame index2068 := by
  decide +kernel

private theorem indexEq2066 : cutSame index2066 :=
  cutJoin [true] index2066 (by rfl) (by rfl) indexEq2067 indexEq2068

private theorem indexEq2064 : cutSame index2064 :=
  cutJoin [true] index2064 (by rfl) (by rfl) indexEq2065 indexEq2066

private theorem indexEq2061 : cutSame index2061 :=
  cutJoin [true] index2061 (by rfl) (by rfl) indexEq2063 indexEq2064

private theorem indexEq2062 : cutSame index2062 := by
  decide +kernel

private theorem indexEq2060 : cutSame index2060 :=
  cutJoin [false,false] index2060 (by rfl) (by rfl) indexEq2061 indexEq2062

private theorem indexEq2058 : cutSame index2058 :=
  cutJoin [false,false] index2058 (by rfl) (by rfl) indexEq2059 indexEq2060

private theorem indexEq2056 : cutSame index2056 :=
  cutJoin [false,false] index2056 (by rfl) (by rfl) indexEq2057 indexEq2058

private theorem indexEq2054 : cutSame index2054 :=
  cutJoin [false,false,true,false,false] index2054 (by rfl) (by rfl) indexEq2055 indexEq2056

private theorem indexEq2052 : cutSame index2052 :=
  cutJoin [false,false] index2052 (by rfl) (by rfl) indexEq2053 indexEq2054

private theorem indexEq2050 : cutSame index2050 :=
  cutJoin [false] index2050 (by rfl) (by rfl) indexEq2051 indexEq2052

private theorem indexEq2048 : cutSame index2048 :=
  cutJoin [true] index2048 (by rfl) (by rfl) indexEq2049 indexEq2050

private theorem indexEq2046 : cutSame index2046 :=
  cutJoin [true] index2046 (by rfl) (by rfl) indexEq2047 indexEq2048

private theorem indexEq2044 : cutSame index2044 :=
  cutJoin [true] index2044 (by rfl) (by rfl) indexEq2045 indexEq2046

private theorem indexEq2041 : cutSame index2041 :=
  cutJoin [true] index2041 (by rfl) (by rfl) indexEq2043 indexEq2044

private theorem indexEq2042 : cutSame index2042 := by
  decide +kernel

private theorem indexEq2040 : cutSame index2040 :=
  cutJoin [false,false] index2040 (by rfl) (by rfl) indexEq2041 indexEq2042

private theorem indexEq2038 : cutSame index2038 :=
  cutJoin [false,false] index2038 (by rfl) (by rfl) indexEq2039 indexEq2040

private theorem indexEq2036 : cutSame index2036 :=
  cutJoin [false,false] index2036 (by rfl) (by rfl) indexEq2037 indexEq2038

private theorem indexEq2034 : cutSame index2034 :=
  cutJoin [false,false,true,false,false] index2034 (by rfl) (by rfl) indexEq2035 indexEq2036

private theorem indexEq2032 : cutSame index2032 :=
  cutJoin [false,false] index2032 (by rfl) (by rfl) indexEq2033 indexEq2034

private theorem indexEq2030 : cutSame index2030 :=
  cutJoin [false,false] index2030 (by rfl) (by rfl) indexEq2031 indexEq2032

private theorem indexEq2028 : cutSame index2028 :=
  cutJoin [false,false] index2028 (by rfl) (by rfl) indexEq2029 indexEq2030

private theorem indexEq2025 : cutSame index2025 :=
  cutJoin [false,true,false,false,true,false,false] index2025 (by rfl) (by rfl) indexEq2027 indexEq2028

private theorem indexEq2026 : cutSame index2026 := by
  decide +kernel

private theorem indexEq2024 : cutSame index2024 :=
  cutJoin [false,false] index2024 (by rfl) (by rfl) indexEq2025 indexEq2026

private theorem indexEq2021 : cutSame index2021 :=
  cutJoin [false,true,false,false,true,false,false] index2021 (by rfl) (by rfl) indexEq2023 indexEq2024

private def index2069 : Formula × Formula := cutLeft [false,true] index2022

private def index2070 : Formula × Formula := cutRight [false,true] index2022

private theorem indexEq2069 : cutSame index2069 := by
  decide +kernel

private def index2071 : Formula × Formula := cutLeft [false,false] index2070

private def index2072 : Formula × Formula := cutRight [false,false] index2070

private def index2073 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2071

private def index2074 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2071

private theorem indexEq2073 : cutSame index2073 := by
  decide +kernel

private def index2075 : Formula × Formula := cutLeft [false,false] index2074

private def index2076 : Formula × Formula := cutRight [false,false] index2074

private def index2077 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2075

private def index2078 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2075

private theorem indexEq2077 : cutSame index2077 := by
  decide +kernel

private def index2079 : Formula × Formula := cutLeft [false,false] index2078

private def index2080 : Formula × Formula := cutRight [false,false] index2078

private theorem indexEq2079 : cutSame index2079 := by
  decide +kernel

private def index2081 : Formula × Formula := cutLeft [false,false] index2080

private def index2082 : Formula × Formula := cutRight [false,false] index2080

private theorem indexEq2081 : cutSame index2081 := by
  decide +kernel

private def index2083 : Formula × Formula := cutLeft [false,false] index2082

private def index2084 : Formula × Formula := cutRight [false,false] index2082

private theorem indexEq2083 : cutSame index2083 := by
  decide +kernel

private def index2085 : Formula × Formula := cutLeft [false,false,true,false,false] index2084

private def index2086 : Formula × Formula := cutRight [false,false,true,false,false] index2084

private theorem indexEq2085 : cutSame index2085 := by
  decide +kernel

private def index2087 : Formula × Formula := cutLeft [false,false] index2086

private def index2088 : Formula × Formula := cutRight [false,false] index2086

private theorem indexEq2087 : cutSame index2087 := by
  decide +kernel

private def index2089 : Formula × Formula := cutLeft [false,false] index2088

private def index2090 : Formula × Formula := cutRight [false,false] index2088

private theorem indexEq2089 : cutSame index2089 := by
  decide +kernel

private def index2091 : Formula × Formula := cutLeft [false,false] index2090

private def index2092 : Formula × Formula := cutRight [false,false] index2090

private def index2093 : Formula × Formula := cutLeft [true] index2091

private def index2094 : Formula × Formula := cutRight [true] index2091

private theorem indexEq2093 : cutSame index2093 := by
  decide +kernel

private def index2095 : Formula × Formula := cutLeft [true] index2094

private def index2096 : Formula × Formula := cutRight [true] index2094

private theorem indexEq2095 : cutSame index2095 := by
  decide +kernel

private def index2097 : Formula × Formula := cutLeft [true] index2096

private def index2098 : Formula × Formula := cutRight [true] index2096

private theorem indexEq2097 : cutSame index2097 := by
  decide +kernel

private def index2099 : Formula × Formula := cutLeft [true] index2098

private def index2100 : Formula × Formula := cutRight [true] index2098

private theorem indexEq2099 : cutSame index2099 := by
  decide +kernel

private def index2101 : Formula × Formula := cutLeft [false] index2100

private def index2102 : Formula × Formula := cutRight [false] index2100

private theorem indexEq2101 : cutSame index2101 := by
  decide +kernel

private def index2103 : Formula × Formula := cutLeft [false,false] index2102

private def index2104 : Formula × Formula := cutRight [false,false] index2102

private theorem indexEq2103 : cutSame index2103 := by
  decide +kernel

private def index2105 : Formula × Formula := cutLeft [false,false,true,false,false] index2104

private def index2106 : Formula × Formula := cutRight [false,false,true,false,false] index2104

private theorem indexEq2105 : cutSame index2105 := by
  decide +kernel

private def index2107 : Formula × Formula := cutLeft [false,false] index2106

private def index2108 : Formula × Formula := cutRight [false,false] index2106

private theorem indexEq2107 : cutSame index2107 := by
  decide +kernel

private def index2109 : Formula × Formula := cutLeft [false,false] index2108

private def index2110 : Formula × Formula := cutRight [false,false] index2108

private theorem indexEq2109 : cutSame index2109 := by
  decide +kernel

private def index2111 : Formula × Formula := cutLeft [false,false] index2110

private def index2112 : Formula × Formula := cutRight [false,false] index2110

private def index2113 : Formula × Formula := cutLeft [true] index2111

private def index2114 : Formula × Formula := cutRight [true] index2111

private theorem indexEq2113 : cutSame index2113 := by
  decide +kernel

private def index2115 : Formula × Formula := cutLeft [true] index2114

private def index2116 : Formula × Formula := cutRight [true] index2114

private theorem indexEq2115 : cutSame index2115 := by
  decide +kernel

private def index2117 : Formula × Formula := cutLeft [true] index2116

private def index2118 : Formula × Formula := cutRight [true] index2116

private theorem indexEq2117 : cutSame index2117 := by
  decide +kernel

private theorem indexEq2118 : cutSame index2118 := by
  decide +kernel

private theorem indexEq2116 : cutSame index2116 :=
  cutJoin [true] index2116 (by rfl) (by rfl) indexEq2117 indexEq2118

private theorem indexEq2114 : cutSame index2114 :=
  cutJoin [true] index2114 (by rfl) (by rfl) indexEq2115 indexEq2116

private theorem indexEq2111 : cutSame index2111 :=
  cutJoin [true] index2111 (by rfl) (by rfl) indexEq2113 indexEq2114

private theorem indexEq2112 : cutSame index2112 := by
  decide +kernel

private theorem indexEq2110 : cutSame index2110 :=
  cutJoin [false,false] index2110 (by rfl) (by rfl) indexEq2111 indexEq2112

private theorem indexEq2108 : cutSame index2108 :=
  cutJoin [false,false] index2108 (by rfl) (by rfl) indexEq2109 indexEq2110

private theorem indexEq2106 : cutSame index2106 :=
  cutJoin [false,false] index2106 (by rfl) (by rfl) indexEq2107 indexEq2108

private theorem indexEq2104 : cutSame index2104 :=
  cutJoin [false,false,true,false,false] index2104 (by rfl) (by rfl) indexEq2105 indexEq2106

private theorem indexEq2102 : cutSame index2102 :=
  cutJoin [false,false] index2102 (by rfl) (by rfl) indexEq2103 indexEq2104

private theorem indexEq2100 : cutSame index2100 :=
  cutJoin [false] index2100 (by rfl) (by rfl) indexEq2101 indexEq2102

private theorem indexEq2098 : cutSame index2098 :=
  cutJoin [true] index2098 (by rfl) (by rfl) indexEq2099 indexEq2100

private theorem indexEq2096 : cutSame index2096 :=
  cutJoin [true] index2096 (by rfl) (by rfl) indexEq2097 indexEq2098

private theorem indexEq2094 : cutSame index2094 :=
  cutJoin [true] index2094 (by rfl) (by rfl) indexEq2095 indexEq2096

private theorem indexEq2091 : cutSame index2091 :=
  cutJoin [true] index2091 (by rfl) (by rfl) indexEq2093 indexEq2094

private theorem indexEq2092 : cutSame index2092 := by
  decide +kernel

private theorem indexEq2090 : cutSame index2090 :=
  cutJoin [false,false] index2090 (by rfl) (by rfl) indexEq2091 indexEq2092

private theorem indexEq2088 : cutSame index2088 :=
  cutJoin [false,false] index2088 (by rfl) (by rfl) indexEq2089 indexEq2090

private theorem indexEq2086 : cutSame index2086 :=
  cutJoin [false,false] index2086 (by rfl) (by rfl) indexEq2087 indexEq2088

private theorem indexEq2084 : cutSame index2084 :=
  cutJoin [false,false,true,false,false] index2084 (by rfl) (by rfl) indexEq2085 indexEq2086

private theorem indexEq2082 : cutSame index2082 :=
  cutJoin [false,false] index2082 (by rfl) (by rfl) indexEq2083 indexEq2084

private theorem indexEq2080 : cutSame index2080 :=
  cutJoin [false,false] index2080 (by rfl) (by rfl) indexEq2081 indexEq2082

private theorem indexEq2078 : cutSame index2078 :=
  cutJoin [false,false] index2078 (by rfl) (by rfl) indexEq2079 indexEq2080

private theorem indexEq2075 : cutSame index2075 :=
  cutJoin [false,true,false,false,true,false,false] index2075 (by rfl) (by rfl) indexEq2077 indexEq2078

private theorem indexEq2076 : cutSame index2076 := by
  decide +kernel

private theorem indexEq2074 : cutSame index2074 :=
  cutJoin [false,false] index2074 (by rfl) (by rfl) indexEq2075 indexEq2076

private theorem indexEq2071 : cutSame index2071 :=
  cutJoin [false,true,false,false,true,false,false] index2071 (by rfl) (by rfl) indexEq2073 indexEq2074

private def index2119 : Formula × Formula := cutLeft [false,false,true] index2072

private def index2120 : Formula × Formula := cutRight [false,false,true] index2072

private theorem indexEq2119 : cutSame index2119 := by
  decide +kernel

private def index2121 : Formula × Formula := cutLeft [false,false] index2120

private def index2122 : Formula × Formula := cutRight [false,false] index2120

private def index2123 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2121

private def index2124 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2121

private theorem indexEq2123 : cutSame index2123 := by
  decide +kernel

private def index2125 : Formula × Formula := cutLeft [false,false] index2124

private def index2126 : Formula × Formula := cutRight [false,false] index2124

private def index2127 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2125

private def index2128 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2125

private theorem indexEq2127 : cutSame index2127 := by
  decide +kernel

private def index2129 : Formula × Formula := cutLeft [false,false] index2128

private def index2130 : Formula × Formula := cutRight [false,false] index2128

private theorem indexEq2129 : cutSame index2129 := by
  decide +kernel

private def index2131 : Formula × Formula := cutLeft [false,false] index2130

private def index2132 : Formula × Formula := cutRight [false,false] index2130

private theorem indexEq2131 : cutSame index2131 := by
  decide +kernel

private def index2133 : Formula × Formula := cutLeft [false,false] index2132

private def index2134 : Formula × Formula := cutRight [false,false] index2132

private theorem indexEq2133 : cutSame index2133 := by
  decide +kernel

private def index2135 : Formula × Formula := cutLeft [false,false,true,false,false] index2134

private def index2136 : Formula × Formula := cutRight [false,false,true,false,false] index2134

private theorem indexEq2135 : cutSame index2135 := by
  decide +kernel

private def index2137 : Formula × Formula := cutLeft [false,false] index2136

private def index2138 : Formula × Formula := cutRight [false,false] index2136

private theorem indexEq2137 : cutSame index2137 := by
  decide +kernel

private def index2139 : Formula × Formula := cutLeft [false,false] index2138

private def index2140 : Formula × Formula := cutRight [false,false] index2138

private theorem indexEq2139 : cutSame index2139 := by
  decide +kernel

private def index2141 : Formula × Formula := cutLeft [false,false] index2140

private def index2142 : Formula × Formula := cutRight [false,false] index2140

private def index2143 : Formula × Formula := cutLeft [true] index2141

private def index2144 : Formula × Formula := cutRight [true] index2141

private theorem indexEq2143 : cutSame index2143 := by
  decide +kernel

private def index2145 : Formula × Formula := cutLeft [true] index2144

private def index2146 : Formula × Formula := cutRight [true] index2144

private theorem indexEq2145 : cutSame index2145 := by
  decide +kernel

private def index2147 : Formula × Formula := cutLeft [true] index2146

private def index2148 : Formula × Formula := cutRight [true] index2146

private theorem indexEq2147 : cutSame index2147 := by
  decide +kernel

private def index2149 : Formula × Formula := cutLeft [true] index2148

private def index2150 : Formula × Formula := cutRight [true] index2148

private theorem indexEq2149 : cutSame index2149 := by
  decide +kernel

private def index2151 : Formula × Formula := cutLeft [false] index2150

private def index2152 : Formula × Formula := cutRight [false] index2150

private theorem indexEq2151 : cutSame index2151 := by
  decide +kernel

private def index2153 : Formula × Formula := cutLeft [false,false] index2152

private def index2154 : Formula × Formula := cutRight [false,false] index2152

private theorem indexEq2153 : cutSame index2153 := by
  decide +kernel

private def index2155 : Formula × Formula := cutLeft [false,false,true,false,false] index2154

private def index2156 : Formula × Formula := cutRight [false,false,true,false,false] index2154

private theorem indexEq2155 : cutSame index2155 := by
  decide +kernel

private def index2157 : Formula × Formula := cutLeft [false,false] index2156

private def index2158 : Formula × Formula := cutRight [false,false] index2156

private theorem indexEq2157 : cutSame index2157 := by
  decide +kernel

private def index2159 : Formula × Formula := cutLeft [false,false] index2158

private def index2160 : Formula × Formula := cutRight [false,false] index2158

private theorem indexEq2159 : cutSame index2159 := by
  decide +kernel

private def index2161 : Formula × Formula := cutLeft [false,false] index2160

private def index2162 : Formula × Formula := cutRight [false,false] index2160

private def index2163 : Formula × Formula := cutLeft [true] index2161

private def index2164 : Formula × Formula := cutRight [true] index2161

private theorem indexEq2163 : cutSame index2163 := by
  decide +kernel

private def index2165 : Formula × Formula := cutLeft [true] index2164

private def index2166 : Formula × Formula := cutRight [true] index2164

private theorem indexEq2165 : cutSame index2165 := by
  decide +kernel

private def index2167 : Formula × Formula := cutLeft [true] index2166

private def index2168 : Formula × Formula := cutRight [true] index2166

private theorem indexEq2167 : cutSame index2167 := by
  decide +kernel

private theorem indexEq2168 : cutSame index2168 := by
  decide +kernel

private theorem indexEq2166 : cutSame index2166 :=
  cutJoin [true] index2166 (by rfl) (by rfl) indexEq2167 indexEq2168

private theorem indexEq2164 : cutSame index2164 :=
  cutJoin [true] index2164 (by rfl) (by rfl) indexEq2165 indexEq2166

private theorem indexEq2161 : cutSame index2161 :=
  cutJoin [true] index2161 (by rfl) (by rfl) indexEq2163 indexEq2164

private theorem indexEq2162 : cutSame index2162 := by
  decide +kernel

private theorem indexEq2160 : cutSame index2160 :=
  cutJoin [false,false] index2160 (by rfl) (by rfl) indexEq2161 indexEq2162

private theorem indexEq2158 : cutSame index2158 :=
  cutJoin [false,false] index2158 (by rfl) (by rfl) indexEq2159 indexEq2160

private theorem indexEq2156 : cutSame index2156 :=
  cutJoin [false,false] index2156 (by rfl) (by rfl) indexEq2157 indexEq2158

private theorem indexEq2154 : cutSame index2154 :=
  cutJoin [false,false,true,false,false] index2154 (by rfl) (by rfl) indexEq2155 indexEq2156

private theorem indexEq2152 : cutSame index2152 :=
  cutJoin [false,false] index2152 (by rfl) (by rfl) indexEq2153 indexEq2154

private theorem indexEq2150 : cutSame index2150 :=
  cutJoin [false] index2150 (by rfl) (by rfl) indexEq2151 indexEq2152

private theorem indexEq2148 : cutSame index2148 :=
  cutJoin [true] index2148 (by rfl) (by rfl) indexEq2149 indexEq2150

private theorem indexEq2146 : cutSame index2146 :=
  cutJoin [true] index2146 (by rfl) (by rfl) indexEq2147 indexEq2148

private theorem indexEq2144 : cutSame index2144 :=
  cutJoin [true] index2144 (by rfl) (by rfl) indexEq2145 indexEq2146

private theorem indexEq2141 : cutSame index2141 :=
  cutJoin [true] index2141 (by rfl) (by rfl) indexEq2143 indexEq2144

private theorem indexEq2142 : cutSame index2142 := by
  decide +kernel

private theorem indexEq2140 : cutSame index2140 :=
  cutJoin [false,false] index2140 (by rfl) (by rfl) indexEq2141 indexEq2142

private theorem indexEq2138 : cutSame index2138 :=
  cutJoin [false,false] index2138 (by rfl) (by rfl) indexEq2139 indexEq2140

private theorem indexEq2136 : cutSame index2136 :=
  cutJoin [false,false] index2136 (by rfl) (by rfl) indexEq2137 indexEq2138

private theorem indexEq2134 : cutSame index2134 :=
  cutJoin [false,false,true,false,false] index2134 (by rfl) (by rfl) indexEq2135 indexEq2136

private theorem indexEq2132 : cutSame index2132 :=
  cutJoin [false,false] index2132 (by rfl) (by rfl) indexEq2133 indexEq2134

private theorem indexEq2130 : cutSame index2130 :=
  cutJoin [false,false] index2130 (by rfl) (by rfl) indexEq2131 indexEq2132

private theorem indexEq2128 : cutSame index2128 :=
  cutJoin [false,false] index2128 (by rfl) (by rfl) indexEq2129 indexEq2130

private theorem indexEq2125 : cutSame index2125 :=
  cutJoin [false,true,false,false,true,false,false] index2125 (by rfl) (by rfl) indexEq2127 indexEq2128

private theorem indexEq2126 : cutSame index2126 := by
  decide +kernel

private theorem indexEq2124 : cutSame index2124 :=
  cutJoin [false,false] index2124 (by rfl) (by rfl) indexEq2125 indexEq2126

private theorem indexEq2121 : cutSame index2121 :=
  cutJoin [false,true,false,false,true,false,false] index2121 (by rfl) (by rfl) indexEq2123 indexEq2124

private def index2169 : Formula × Formula := cutLeft [false,false,true] index2122

private def index2170 : Formula × Formula := cutRight [false,false,true] index2122

private theorem indexEq2169 : cutSame index2169 := by
  decide +kernel

private def index2171 : Formula × Formula := cutLeft [false,false] index2170

private def index2172 : Formula × Formula := cutRight [false,false] index2170

private def index2173 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2171

private def index2174 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2171

private theorem indexEq2173 : cutSame index2173 := by
  decide +kernel

private def index2175 : Formula × Formula := cutLeft [false,false] index2174

private def index2176 : Formula × Formula := cutRight [false,false] index2174

private def index2177 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2175

private def index2178 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2175

private theorem indexEq2177 : cutSame index2177 := by
  decide +kernel

private def index2179 : Formula × Formula := cutLeft [false,false] index2178

private def index2180 : Formula × Formula := cutRight [false,false] index2178

private theorem indexEq2179 : cutSame index2179 := by
  decide +kernel

private def index2181 : Formula × Formula := cutLeft [false,false] index2180

private def index2182 : Formula × Formula := cutRight [false,false] index2180

private theorem indexEq2181 : cutSame index2181 := by
  decide +kernel

private def index2183 : Formula × Formula := cutLeft [false,false] index2182

private def index2184 : Formula × Formula := cutRight [false,false] index2182

private theorem indexEq2183 : cutSame index2183 := by
  decide +kernel

private def index2185 : Formula × Formula := cutLeft [false,false,true,false,false] index2184

private def index2186 : Formula × Formula := cutRight [false,false,true,false,false] index2184

private theorem indexEq2185 : cutSame index2185 := by
  decide +kernel

private def index2187 : Formula × Formula := cutLeft [false,false] index2186

private def index2188 : Formula × Formula := cutRight [false,false] index2186

private theorem indexEq2187 : cutSame index2187 := by
  decide +kernel

private def index2189 : Formula × Formula := cutLeft [false,false] index2188

private def index2190 : Formula × Formula := cutRight [false,false] index2188

private theorem indexEq2189 : cutSame index2189 := by
  decide +kernel

private def index2191 : Formula × Formula := cutLeft [false,false] index2190

private def index2192 : Formula × Formula := cutRight [false,false] index2190

private def index2193 : Formula × Formula := cutLeft [true] index2191

private def index2194 : Formula × Formula := cutRight [true] index2191

private theorem indexEq2193 : cutSame index2193 := by
  decide +kernel

private def index2195 : Formula × Formula := cutLeft [true] index2194

private def index2196 : Formula × Formula := cutRight [true] index2194

private theorem indexEq2195 : cutSame index2195 := by
  decide +kernel

private def index2197 : Formula × Formula := cutLeft [true] index2196

private def index2198 : Formula × Formula := cutRight [true] index2196

private theorem indexEq2197 : cutSame index2197 := by
  decide +kernel

private def index2199 : Formula × Formula := cutLeft [true] index2198

private def index2200 : Formula × Formula := cutRight [true] index2198

private theorem indexEq2199 : cutSame index2199 := by
  decide +kernel

private def index2201 : Formula × Formula := cutLeft [false] index2200

private def index2202 : Formula × Formula := cutRight [false] index2200

private theorem indexEq2201 : cutSame index2201 := by
  decide +kernel

private def index2203 : Formula × Formula := cutLeft [false,false] index2202

private def index2204 : Formula × Formula := cutRight [false,false] index2202

private theorem indexEq2203 : cutSame index2203 := by
  decide +kernel

private def index2205 : Formula × Formula := cutLeft [false,false,true,false,false] index2204

private def index2206 : Formula × Formula := cutRight [false,false,true,false,false] index2204

private theorem indexEq2205 : cutSame index2205 := by
  decide +kernel

private def index2207 : Formula × Formula := cutLeft [false,false] index2206

private def index2208 : Formula × Formula := cutRight [false,false] index2206

private theorem indexEq2207 : cutSame index2207 := by
  decide +kernel

private def index2209 : Formula × Formula := cutLeft [false,false] index2208

private def index2210 : Formula × Formula := cutRight [false,false] index2208

private theorem indexEq2209 : cutSame index2209 := by
  decide +kernel

private def index2211 : Formula × Formula := cutLeft [false,false] index2210

private def index2212 : Formula × Formula := cutRight [false,false] index2210

private def index2213 : Formula × Formula := cutLeft [true] index2211

private def index2214 : Formula × Formula := cutRight [true] index2211

private theorem indexEq2213 : cutSame index2213 := by
  decide +kernel

private def index2215 : Formula × Formula := cutLeft [true] index2214

private def index2216 : Formula × Formula := cutRight [true] index2214

private theorem indexEq2215 : cutSame index2215 := by
  decide +kernel

private def index2217 : Formula × Formula := cutLeft [true] index2216

private def index2218 : Formula × Formula := cutRight [true] index2216

private theorem indexEq2217 : cutSame index2217 := by
  decide +kernel

private theorem indexEq2218 : cutSame index2218 := by
  decide +kernel

private theorem indexEq2216 : cutSame index2216 :=
  cutJoin [true] index2216 (by rfl) (by rfl) indexEq2217 indexEq2218

private theorem indexEq2214 : cutSame index2214 :=
  cutJoin [true] index2214 (by rfl) (by rfl) indexEq2215 indexEq2216

private theorem indexEq2211 : cutSame index2211 :=
  cutJoin [true] index2211 (by rfl) (by rfl) indexEq2213 indexEq2214

private theorem indexEq2212 : cutSame index2212 := by
  decide +kernel

private theorem indexEq2210 : cutSame index2210 :=
  cutJoin [false,false] index2210 (by rfl) (by rfl) indexEq2211 indexEq2212

private theorem indexEq2208 : cutSame index2208 :=
  cutJoin [false,false] index2208 (by rfl) (by rfl) indexEq2209 indexEq2210

private theorem indexEq2206 : cutSame index2206 :=
  cutJoin [false,false] index2206 (by rfl) (by rfl) indexEq2207 indexEq2208

private theorem indexEq2204 : cutSame index2204 :=
  cutJoin [false,false,true,false,false] index2204 (by rfl) (by rfl) indexEq2205 indexEq2206

private theorem indexEq2202 : cutSame index2202 :=
  cutJoin [false,false] index2202 (by rfl) (by rfl) indexEq2203 indexEq2204

private theorem indexEq2200 : cutSame index2200 :=
  cutJoin [false] index2200 (by rfl) (by rfl) indexEq2201 indexEq2202

private theorem indexEq2198 : cutSame index2198 :=
  cutJoin [true] index2198 (by rfl) (by rfl) indexEq2199 indexEq2200

private theorem indexEq2196 : cutSame index2196 :=
  cutJoin [true] index2196 (by rfl) (by rfl) indexEq2197 indexEq2198

private theorem indexEq2194 : cutSame index2194 :=
  cutJoin [true] index2194 (by rfl) (by rfl) indexEq2195 indexEq2196

private theorem indexEq2191 : cutSame index2191 :=
  cutJoin [true] index2191 (by rfl) (by rfl) indexEq2193 indexEq2194

private theorem indexEq2192 : cutSame index2192 := by
  decide +kernel

private theorem indexEq2190 : cutSame index2190 :=
  cutJoin [false,false] index2190 (by rfl) (by rfl) indexEq2191 indexEq2192

private theorem indexEq2188 : cutSame index2188 :=
  cutJoin [false,false] index2188 (by rfl) (by rfl) indexEq2189 indexEq2190

private theorem indexEq2186 : cutSame index2186 :=
  cutJoin [false,false] index2186 (by rfl) (by rfl) indexEq2187 indexEq2188

private theorem indexEq2184 : cutSame index2184 :=
  cutJoin [false,false,true,false,false] index2184 (by rfl) (by rfl) indexEq2185 indexEq2186

private theorem indexEq2182 : cutSame index2182 :=
  cutJoin [false,false] index2182 (by rfl) (by rfl) indexEq2183 indexEq2184

private theorem indexEq2180 : cutSame index2180 :=
  cutJoin [false,false] index2180 (by rfl) (by rfl) indexEq2181 indexEq2182

private theorem indexEq2178 : cutSame index2178 :=
  cutJoin [false,false] index2178 (by rfl) (by rfl) indexEq2179 indexEq2180

private theorem indexEq2175 : cutSame index2175 :=
  cutJoin [false,true,false,false,true,false,false] index2175 (by rfl) (by rfl) indexEq2177 indexEq2178

private theorem indexEq2176 : cutSame index2176 := by
  decide +kernel

private theorem indexEq2174 : cutSame index2174 :=
  cutJoin [false,false] index2174 (by rfl) (by rfl) indexEq2175 indexEq2176

private theorem indexEq2171 : cutSame index2171 :=
  cutJoin [false,true,false,false,true,false,false] index2171 (by rfl) (by rfl) indexEq2173 indexEq2174

private def index2219 : Formula × Formula := cutLeft [false,false,true] index2172

private def index2220 : Formula × Formula := cutRight [false,false,true] index2172

private theorem indexEq2219 : cutSame index2219 := by
  decide +kernel

private def index2221 : Formula × Formula := cutLeft [false,false] index2220

private def index2222 : Formula × Formula := cutRight [false,false] index2220

private def index2223 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2221

private def index2224 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2221

private theorem indexEq2223 : cutSame index2223 := by
  decide +kernel

private def index2225 : Formula × Formula := cutLeft [false,false] index2224

private def index2226 : Formula × Formula := cutRight [false,false] index2224

private def index2227 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2225

private def index2228 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2225

private theorem indexEq2227 : cutSame index2227 := by
  decide +kernel

private def index2229 : Formula × Formula := cutLeft [false,false] index2228

private def index2230 : Formula × Formula := cutRight [false,false] index2228

private theorem indexEq2229 : cutSame index2229 := by
  decide +kernel

private def index2231 : Formula × Formula := cutLeft [false,false] index2230

private def index2232 : Formula × Formula := cutRight [false,false] index2230

private theorem indexEq2231 : cutSame index2231 := by
  decide +kernel

private def index2233 : Formula × Formula := cutLeft [false,false] index2232

private def index2234 : Formula × Formula := cutRight [false,false] index2232

private theorem indexEq2233 : cutSame index2233 := by
  decide +kernel

private def index2235 : Formula × Formula := cutLeft [false,false,true,false,false] index2234

private def index2236 : Formula × Formula := cutRight [false,false,true,false,false] index2234

private theorem indexEq2235 : cutSame index2235 := by
  decide +kernel

private def index2237 : Formula × Formula := cutLeft [false,false] index2236

private def index2238 : Formula × Formula := cutRight [false,false] index2236

private theorem indexEq2237 : cutSame index2237 := by
  decide +kernel

private def index2239 : Formula × Formula := cutLeft [false,false] index2238

private def index2240 : Formula × Formula := cutRight [false,false] index2238

private theorem indexEq2239 : cutSame index2239 := by
  decide +kernel

private def index2241 : Formula × Formula := cutLeft [false,false] index2240

private def index2242 : Formula × Formula := cutRight [false,false] index2240

private def index2243 : Formula × Formula := cutLeft [true] index2241

private def index2244 : Formula × Formula := cutRight [true] index2241

private theorem indexEq2243 : cutSame index2243 := by
  decide +kernel

private def index2245 : Formula × Formula := cutLeft [true] index2244

private def index2246 : Formula × Formula := cutRight [true] index2244

private theorem indexEq2245 : cutSame index2245 := by
  decide +kernel

private def index2247 : Formula × Formula := cutLeft [true] index2246

private def index2248 : Formula × Formula := cutRight [true] index2246

private theorem indexEq2247 : cutSame index2247 := by
  decide +kernel

private def index2249 : Formula × Formula := cutLeft [true] index2248

private def index2250 : Formula × Formula := cutRight [true] index2248

private theorem indexEq2249 : cutSame index2249 := by
  decide +kernel

private def index2251 : Formula × Formula := cutLeft [false] index2250

private def index2252 : Formula × Formula := cutRight [false] index2250

private theorem indexEq2251 : cutSame index2251 := by
  decide +kernel

private def index2253 : Formula × Formula := cutLeft [false,false] index2252

private def index2254 : Formula × Formula := cutRight [false,false] index2252

private theorem indexEq2253 : cutSame index2253 := by
  decide +kernel

private def index2255 : Formula × Formula := cutLeft [false,false,true,false,false] index2254

private def index2256 : Formula × Formula := cutRight [false,false,true,false,false] index2254

private theorem indexEq2255 : cutSame index2255 := by
  decide +kernel

private def index2257 : Formula × Formula := cutLeft [false,false] index2256

private def index2258 : Formula × Formula := cutRight [false,false] index2256

private theorem indexEq2257 : cutSame index2257 := by
  decide +kernel

private def index2259 : Formula × Formula := cutLeft [false,false] index2258

private def index2260 : Formula × Formula := cutRight [false,false] index2258

private theorem indexEq2259 : cutSame index2259 := by
  decide +kernel

private def index2261 : Formula × Formula := cutLeft [false,false] index2260

private def index2262 : Formula × Formula := cutRight [false,false] index2260

private def index2263 : Formula × Formula := cutLeft [true] index2261

private def index2264 : Formula × Formula := cutRight [true] index2261

private theorem indexEq2263 : cutSame index2263 := by
  decide +kernel

private def index2265 : Formula × Formula := cutLeft [true] index2264

private def index2266 : Formula × Formula := cutRight [true] index2264

private theorem indexEq2265 : cutSame index2265 := by
  decide +kernel

private def index2267 : Formula × Formula := cutLeft [true] index2266

private def index2268 : Formula × Formula := cutRight [true] index2266

private theorem indexEq2267 : cutSame index2267 := by
  decide +kernel

private theorem indexEq2268 : cutSame index2268 := by
  decide +kernel

private theorem indexEq2266 : cutSame index2266 :=
  cutJoin [true] index2266 (by rfl) (by rfl) indexEq2267 indexEq2268

private theorem indexEq2264 : cutSame index2264 :=
  cutJoin [true] index2264 (by rfl) (by rfl) indexEq2265 indexEq2266

private theorem indexEq2261 : cutSame index2261 :=
  cutJoin [true] index2261 (by rfl) (by rfl) indexEq2263 indexEq2264

private theorem indexEq2262 : cutSame index2262 := by
  decide +kernel

private theorem indexEq2260 : cutSame index2260 :=
  cutJoin [false,false] index2260 (by rfl) (by rfl) indexEq2261 indexEq2262

private theorem indexEq2258 : cutSame index2258 :=
  cutJoin [false,false] index2258 (by rfl) (by rfl) indexEq2259 indexEq2260

private theorem indexEq2256 : cutSame index2256 :=
  cutJoin [false,false] index2256 (by rfl) (by rfl) indexEq2257 indexEq2258

private theorem indexEq2254 : cutSame index2254 :=
  cutJoin [false,false,true,false,false] index2254 (by rfl) (by rfl) indexEq2255 indexEq2256

private theorem indexEq2252 : cutSame index2252 :=
  cutJoin [false,false] index2252 (by rfl) (by rfl) indexEq2253 indexEq2254

private theorem indexEq2250 : cutSame index2250 :=
  cutJoin [false] index2250 (by rfl) (by rfl) indexEq2251 indexEq2252

private theorem indexEq2248 : cutSame index2248 :=
  cutJoin [true] index2248 (by rfl) (by rfl) indexEq2249 indexEq2250

private theorem indexEq2246 : cutSame index2246 :=
  cutJoin [true] index2246 (by rfl) (by rfl) indexEq2247 indexEq2248

private theorem indexEq2244 : cutSame index2244 :=
  cutJoin [true] index2244 (by rfl) (by rfl) indexEq2245 indexEq2246

private theorem indexEq2241 : cutSame index2241 :=
  cutJoin [true] index2241 (by rfl) (by rfl) indexEq2243 indexEq2244

private theorem indexEq2242 : cutSame index2242 := by
  decide +kernel

private theorem indexEq2240 : cutSame index2240 :=
  cutJoin [false,false] index2240 (by rfl) (by rfl) indexEq2241 indexEq2242

private theorem indexEq2238 : cutSame index2238 :=
  cutJoin [false,false] index2238 (by rfl) (by rfl) indexEq2239 indexEq2240

private theorem indexEq2236 : cutSame index2236 :=
  cutJoin [false,false] index2236 (by rfl) (by rfl) indexEq2237 indexEq2238

private theorem indexEq2234 : cutSame index2234 :=
  cutJoin [false,false,true,false,false] index2234 (by rfl) (by rfl) indexEq2235 indexEq2236

private theorem indexEq2232 : cutSame index2232 :=
  cutJoin [false,false] index2232 (by rfl) (by rfl) indexEq2233 indexEq2234

private theorem indexEq2230 : cutSame index2230 :=
  cutJoin [false,false] index2230 (by rfl) (by rfl) indexEq2231 indexEq2232

private theorem indexEq2228 : cutSame index2228 :=
  cutJoin [false,false] index2228 (by rfl) (by rfl) indexEq2229 indexEq2230

private theorem indexEq2225 : cutSame index2225 :=
  cutJoin [false,true,false,false,true,false,false] index2225 (by rfl) (by rfl) indexEq2227 indexEq2228

private theorem indexEq2226 : cutSame index2226 := by
  decide +kernel

private theorem indexEq2224 : cutSame index2224 :=
  cutJoin [false,false] index2224 (by rfl) (by rfl) indexEq2225 indexEq2226

private theorem indexEq2221 : cutSame index2221 :=
  cutJoin [false,true,false,false,true,false,false] index2221 (by rfl) (by rfl) indexEq2223 indexEq2224

private def index2269 : Formula × Formula := cutLeft [false,false] index2222

private def index2270 : Formula × Formula := cutRight [false,false] index2222

private def index2271 : Formula × Formula := cutLeft [false] index2269

private def index2272 : Formula × Formula := cutRight [false] index2269

private def index2273 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2271

private def index2274 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2271

private theorem indexEq2273 : cutSame index2273 := by
  decide +kernel

private def index2275 : Formula × Formula := cutLeft [false,false] index2274

private def index2276 : Formula × Formula := cutRight [false,false] index2274

private def index2277 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2275

private def index2278 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2275

private def index2279 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2277

private def index2280 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2277

private theorem indexEq2279 : cutSame index2279 := by
  decide +kernel

private def index2281 : Formula × Formula := cutLeft [false,false] index2280

private def index2282 : Formula × Formula := cutRight [false,false] index2280

private theorem indexEq2281 : cutSame index2281 := by
  decide +kernel

private def index2283 : Formula × Formula := cutLeft [false,false] index2282

private def index2284 : Formula × Formula := cutRight [false,false] index2282

private theorem indexEq2283 : cutSame index2283 := by
  decide +kernel

private def index2285 : Formula × Formula := cutLeft [false,false] index2284

private def index2286 : Formula × Formula := cutRight [false,false] index2284

private theorem indexEq2285 : cutSame index2285 := by
  decide +kernel

private def index2287 : Formula × Formula := cutLeft [false,false,true,false,false] index2286

private def index2288 : Formula × Formula := cutRight [false,false,true,false,false] index2286

private theorem indexEq2287 : cutSame index2287 := by
  decide +kernel

private def index2289 : Formula × Formula := cutLeft [false,false] index2288

private def index2290 : Formula × Formula := cutRight [false,false] index2288

private theorem indexEq2289 : cutSame index2289 := by
  decide +kernel

private def index2291 : Formula × Formula := cutLeft [false,false] index2290

private def index2292 : Formula × Formula := cutRight [false,false] index2290

private theorem indexEq2291 : cutSame index2291 := by
  decide +kernel

private def index2293 : Formula × Formula := cutLeft [false,false] index2292

private def index2294 : Formula × Formula := cutRight [false,false] index2292

private def index2295 : Formula × Formula := cutLeft [true] index2293

private def index2296 : Formula × Formula := cutRight [true] index2293

private theorem indexEq2295 : cutSame index2295 := by
  decide +kernel

private def index2297 : Formula × Formula := cutLeft [true] index2296

private def index2298 : Formula × Formula := cutRight [true] index2296

private theorem indexEq2297 : cutSame index2297 := by
  decide +kernel

private def index2299 : Formula × Formula := cutLeft [true] index2298

private def index2300 : Formula × Formula := cutRight [true] index2298

private theorem indexEq2299 : cutSame index2299 := by
  decide +kernel

private def index2301 : Formula × Formula := cutLeft [true] index2300

private def index2302 : Formula × Formula := cutRight [true] index2300

private theorem indexEq2301 : cutSame index2301 := by
  decide +kernel

private def index2303 : Formula × Formula := cutLeft [false] index2302

private def index2304 : Formula × Formula := cutRight [false] index2302

private theorem indexEq2303 : cutSame index2303 := by
  decide +kernel

private def index2305 : Formula × Formula := cutLeft [false,false] index2304

private def index2306 : Formula × Formula := cutRight [false,false] index2304

private theorem indexEq2305 : cutSame index2305 := by
  decide +kernel

private def index2307 : Formula × Formula := cutLeft [false,false,true,false,false] index2306

private def index2308 : Formula × Formula := cutRight [false,false,true,false,false] index2306

private theorem indexEq2307 : cutSame index2307 := by
  decide +kernel

private def index2309 : Formula × Formula := cutLeft [false,false] index2308

private def index2310 : Formula × Formula := cutRight [false,false] index2308

private theorem indexEq2309 : cutSame index2309 := by
  decide +kernel

private def index2311 : Formula × Formula := cutLeft [false,false] index2310

private def index2312 : Formula × Formula := cutRight [false,false] index2310

private theorem indexEq2311 : cutSame index2311 := by
  decide +kernel

private def index2313 : Formula × Formula := cutLeft [false,false] index2312

private def index2314 : Formula × Formula := cutRight [false,false] index2312

private def index2315 : Formula × Formula := cutLeft [true] index2313

private def index2316 : Formula × Formula := cutRight [true] index2313

private theorem indexEq2315 : cutSame index2315 := by
  decide +kernel

private def index2317 : Formula × Formula := cutLeft [true] index2316

private def index2318 : Formula × Formula := cutRight [true] index2316

private theorem indexEq2317 : cutSame index2317 := by
  decide +kernel

private def index2319 : Formula × Formula := cutLeft [true] index2318

private def index2320 : Formula × Formula := cutRight [true] index2318

private theorem indexEq2319 : cutSame index2319 := by
  decide +kernel

private theorem indexEq2320 : cutSame index2320 := by
  decide +kernel

private theorem indexEq2318 : cutSame index2318 :=
  cutJoin [true] index2318 (by rfl) (by rfl) indexEq2319 indexEq2320

private theorem indexEq2316 : cutSame index2316 :=
  cutJoin [true] index2316 (by rfl) (by rfl) indexEq2317 indexEq2318

private theorem indexEq2313 : cutSame index2313 :=
  cutJoin [true] index2313 (by rfl) (by rfl) indexEq2315 indexEq2316

private theorem indexEq2314 : cutSame index2314 := by
  decide +kernel

private theorem indexEq2312 : cutSame index2312 :=
  cutJoin [false,false] index2312 (by rfl) (by rfl) indexEq2313 indexEq2314

private theorem indexEq2310 : cutSame index2310 :=
  cutJoin [false,false] index2310 (by rfl) (by rfl) indexEq2311 indexEq2312

private theorem indexEq2308 : cutSame index2308 :=
  cutJoin [false,false] index2308 (by rfl) (by rfl) indexEq2309 indexEq2310

private theorem indexEq2306 : cutSame index2306 :=
  cutJoin [false,false,true,false,false] index2306 (by rfl) (by rfl) indexEq2307 indexEq2308

private theorem indexEq2304 : cutSame index2304 :=
  cutJoin [false,false] index2304 (by rfl) (by rfl) indexEq2305 indexEq2306

private theorem indexEq2302 : cutSame index2302 :=
  cutJoin [false] index2302 (by rfl) (by rfl) indexEq2303 indexEq2304

private theorem indexEq2300 : cutSame index2300 :=
  cutJoin [true] index2300 (by rfl) (by rfl) indexEq2301 indexEq2302

private theorem indexEq2298 : cutSame index2298 :=
  cutJoin [true] index2298 (by rfl) (by rfl) indexEq2299 indexEq2300

private theorem indexEq2296 : cutSame index2296 :=
  cutJoin [true] index2296 (by rfl) (by rfl) indexEq2297 indexEq2298

private theorem indexEq2293 : cutSame index2293 :=
  cutJoin [true] index2293 (by rfl) (by rfl) indexEq2295 indexEq2296

private theorem indexEq2294 : cutSame index2294 := by
  decide +kernel

private theorem indexEq2292 : cutSame index2292 :=
  cutJoin [false,false] index2292 (by rfl) (by rfl) indexEq2293 indexEq2294

private theorem indexEq2290 : cutSame index2290 :=
  cutJoin [false,false] index2290 (by rfl) (by rfl) indexEq2291 indexEq2292

private theorem indexEq2288 : cutSame index2288 :=
  cutJoin [false,false] index2288 (by rfl) (by rfl) indexEq2289 indexEq2290

private theorem indexEq2286 : cutSame index2286 :=
  cutJoin [false,false,true,false,false] index2286 (by rfl) (by rfl) indexEq2287 indexEq2288

private theorem indexEq2284 : cutSame index2284 :=
  cutJoin [false,false] index2284 (by rfl) (by rfl) indexEq2285 indexEq2286

private theorem indexEq2282 : cutSame index2282 :=
  cutJoin [false,false] index2282 (by rfl) (by rfl) indexEq2283 indexEq2284

private theorem indexEq2280 : cutSame index2280 :=
  cutJoin [false,false] index2280 (by rfl) (by rfl) indexEq2281 indexEq2282

private theorem indexEq2277 : cutSame index2277 :=
  cutJoin [false,true,false,false,true,false,false] index2277 (by rfl) (by rfl) indexEq2279 indexEq2280

private theorem indexEq2278 : cutSame index2278 := by
  decide +kernel

private theorem indexEq2275 : cutSame index2275 :=
  cutJoin [false,true,false,false,true,false,false] index2275 (by rfl) (by rfl) indexEq2277 indexEq2278

private theorem indexEq2276 : cutSame index2276 := by
  decide +kernel

private theorem indexEq2274 : cutSame index2274 :=
  cutJoin [false,false] index2274 (by rfl) (by rfl) indexEq2275 indexEq2276

private theorem indexEq2271 : cutSame index2271 :=
  cutJoin [false,true,false,false,true,false,false] index2271 (by rfl) (by rfl) indexEq2273 indexEq2274

private def index2321 : Formula × Formula := cutLeft [false,false,true] index2272

private def index2322 : Formula × Formula := cutRight [false,false,true] index2272

private theorem indexEq2321 : cutSame index2321 := by
  decide +kernel

private def index2323 : Formula × Formula := cutLeft [false,false] index2322

private def index2324 : Formula × Formula := cutRight [false,false] index2322

private theorem indexEq2323 : cutSame index2323 := by
  decide +kernel

private def index2325 : Formula × Formula := cutLeft [false,false,true] index2324

private def index2326 : Formula × Formula := cutRight [false,false,true] index2324

private theorem indexEq2325 : cutSame index2325 := by
  decide +kernel

private def index2327 : Formula × Formula := cutLeft [false,false] index2326

private def index2328 : Formula × Formula := cutRight [false,false] index2326

private def index2329 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2327

private def index2330 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2327

private theorem indexEq2329 : cutSame index2329 := by
  decide +kernel

private def index2331 : Formula × Formula := cutLeft [false,false] index2330

private def index2332 : Formula × Formula := cutRight [false,false] index2330

private def index2333 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2331

private def index2334 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2331

private def index2335 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2333

private def index2336 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2333

private def index2337 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2335

private def index2338 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2335

private theorem indexEq2337 : cutSame index2337 := by
  decide +kernel

private def index2339 : Formula × Formula := cutLeft [false,false] index2338

private def index2340 : Formula × Formula := cutRight [false,false] index2338

private theorem indexEq2339 : cutSame index2339 := by
  decide +kernel

private def index2341 : Formula × Formula := cutLeft [false,false] index2340

private def index2342 : Formula × Formula := cutRight [false,false] index2340

private theorem indexEq2341 : cutSame index2341 := by
  decide +kernel

private def index2343 : Formula × Formula := cutLeft [false,false] index2342

private def index2344 : Formula × Formula := cutRight [false,false] index2342

private theorem indexEq2343 : cutSame index2343 := by
  decide +kernel

private def index2345 : Formula × Formula := cutLeft [false,false,true,false,false] index2344

private def index2346 : Formula × Formula := cutRight [false,false,true,false,false] index2344

private theorem indexEq2345 : cutSame index2345 := by
  decide +kernel

private def index2347 : Formula × Formula := cutLeft [false,false] index2346

private def index2348 : Formula × Formula := cutRight [false,false] index2346

private theorem indexEq2347 : cutSame index2347 := by
  decide +kernel

private def index2349 : Formula × Formula := cutLeft [false,false] index2348

private def index2350 : Formula × Formula := cutRight [false,false] index2348

private theorem indexEq2349 : cutSame index2349 := by
  decide +kernel

private def index2351 : Formula × Formula := cutLeft [false,false] index2350

private def index2352 : Formula × Formula := cutRight [false,false] index2350

private def index2353 : Formula × Formula := cutLeft [true] index2351

private def index2354 : Formula × Formula := cutRight [true] index2351

private theorem indexEq2353 : cutSame index2353 := by
  decide +kernel

private def index2355 : Formula × Formula := cutLeft [true] index2354

private def index2356 : Formula × Formula := cutRight [true] index2354

private theorem indexEq2355 : cutSame index2355 := by
  decide +kernel

private def index2357 : Formula × Formula := cutLeft [true] index2356

private def index2358 : Formula × Formula := cutRight [true] index2356

private theorem indexEq2357 : cutSame index2357 := by
  decide +kernel

private def index2359 : Formula × Formula := cutLeft [true] index2358

private def index2360 : Formula × Formula := cutRight [true] index2358

private theorem indexEq2359 : cutSame index2359 := by
  decide +kernel

private def index2361 : Formula × Formula := cutLeft [false] index2360

private def index2362 : Formula × Formula := cutRight [false] index2360

private theorem indexEq2361 : cutSame index2361 := by
  decide +kernel

private def index2363 : Formula × Formula := cutLeft [false,false] index2362

private def index2364 : Formula × Formula := cutRight [false,false] index2362

private theorem indexEq2363 : cutSame index2363 := by
  decide +kernel

private def index2365 : Formula × Formula := cutLeft [false,false,true,false,false] index2364

private def index2366 : Formula × Formula := cutRight [false,false,true,false,false] index2364

private theorem indexEq2365 : cutSame index2365 := by
  decide +kernel

private def index2367 : Formula × Formula := cutLeft [false,false] index2366

private def index2368 : Formula × Formula := cutRight [false,false] index2366

private theorem indexEq2367 : cutSame index2367 := by
  decide +kernel

private def index2369 : Formula × Formula := cutLeft [false,false] index2368

private def index2370 : Formula × Formula := cutRight [false,false] index2368

private theorem indexEq2369 : cutSame index2369 := by
  decide +kernel

private def index2371 : Formula × Formula := cutLeft [false,false] index2370

private def index2372 : Formula × Formula := cutRight [false,false] index2370

private def index2373 : Formula × Formula := cutLeft [true] index2371

private def index2374 : Formula × Formula := cutRight [true] index2371

private theorem indexEq2373 : cutSame index2373 := by
  decide +kernel

private def index2375 : Formula × Formula := cutLeft [true] index2374

private def index2376 : Formula × Formula := cutRight [true] index2374

private theorem indexEq2375 : cutSame index2375 := by
  decide +kernel

private def index2377 : Formula × Formula := cutLeft [true] index2376

private def index2378 : Formula × Formula := cutRight [true] index2376

private theorem indexEq2377 : cutSame index2377 := by
  decide +kernel

private theorem indexEq2378 : cutSame index2378 := by
  decide +kernel

private theorem indexEq2376 : cutSame index2376 :=
  cutJoin [true] index2376 (by rfl) (by rfl) indexEq2377 indexEq2378

private theorem indexEq2374 : cutSame index2374 :=
  cutJoin [true] index2374 (by rfl) (by rfl) indexEq2375 indexEq2376

private theorem indexEq2371 : cutSame index2371 :=
  cutJoin [true] index2371 (by rfl) (by rfl) indexEq2373 indexEq2374

private theorem indexEq2372 : cutSame index2372 := by
  decide +kernel

private theorem indexEq2370 : cutSame index2370 :=
  cutJoin [false,false] index2370 (by rfl) (by rfl) indexEq2371 indexEq2372

private theorem indexEq2368 : cutSame index2368 :=
  cutJoin [false,false] index2368 (by rfl) (by rfl) indexEq2369 indexEq2370

private theorem indexEq2366 : cutSame index2366 :=
  cutJoin [false,false] index2366 (by rfl) (by rfl) indexEq2367 indexEq2368

private theorem indexEq2364 : cutSame index2364 :=
  cutJoin [false,false,true,false,false] index2364 (by rfl) (by rfl) indexEq2365 indexEq2366

private theorem indexEq2362 : cutSame index2362 :=
  cutJoin [false,false] index2362 (by rfl) (by rfl) indexEq2363 indexEq2364

private theorem indexEq2360 : cutSame index2360 :=
  cutJoin [false] index2360 (by rfl) (by rfl) indexEq2361 indexEq2362

private theorem indexEq2358 : cutSame index2358 :=
  cutJoin [true] index2358 (by rfl) (by rfl) indexEq2359 indexEq2360

private theorem indexEq2356 : cutSame index2356 :=
  cutJoin [true] index2356 (by rfl) (by rfl) indexEq2357 indexEq2358

private theorem indexEq2354 : cutSame index2354 :=
  cutJoin [true] index2354 (by rfl) (by rfl) indexEq2355 indexEq2356

private theorem indexEq2351 : cutSame index2351 :=
  cutJoin [true] index2351 (by rfl) (by rfl) indexEq2353 indexEq2354

private theorem indexEq2352 : cutSame index2352 := by
  decide +kernel

private theorem indexEq2350 : cutSame index2350 :=
  cutJoin [false,false] index2350 (by rfl) (by rfl) indexEq2351 indexEq2352

private theorem indexEq2348 : cutSame index2348 :=
  cutJoin [false,false] index2348 (by rfl) (by rfl) indexEq2349 indexEq2350

private theorem indexEq2346 : cutSame index2346 :=
  cutJoin [false,false] index2346 (by rfl) (by rfl) indexEq2347 indexEq2348

private theorem indexEq2344 : cutSame index2344 :=
  cutJoin [false,false,true,false,false] index2344 (by rfl) (by rfl) indexEq2345 indexEq2346

private theorem indexEq2342 : cutSame index2342 :=
  cutJoin [false,false] index2342 (by rfl) (by rfl) indexEq2343 indexEq2344

private theorem indexEq2340 : cutSame index2340 :=
  cutJoin [false,false] index2340 (by rfl) (by rfl) indexEq2341 indexEq2342

private theorem indexEq2338 : cutSame index2338 :=
  cutJoin [false,false] index2338 (by rfl) (by rfl) indexEq2339 indexEq2340

private theorem indexEq2335 : cutSame index2335 :=
  cutJoin [false,true,false,false,true,false,false] index2335 (by rfl) (by rfl) indexEq2337 indexEq2338

private theorem indexEq2336 : cutSame index2336 := by
  decide +kernel

private theorem indexEq2333 : cutSame index2333 :=
  cutJoin [false,true,false,false,true,false,false] index2333 (by rfl) (by rfl) indexEq2335 indexEq2336

private def index2379 : Formula × Formula := cutLeft [false,false] index2334

private def index2380 : Formula × Formula := cutRight [false,false] index2334

private def index2381 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2379

private def index2382 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2379

private theorem indexEq2381 : cutSame index2381 := by
  decide +kernel

private def index2383 : Formula × Formula := cutLeft [false,false] index2382

private def index2384 : Formula × Formula := cutRight [false,false] index2382

private def index2385 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2383

private def index2386 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2383

private def index2387 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2385

private def index2388 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2385

private theorem indexEq2387 : cutSame index2387 := by
  decide +kernel

private def index2389 : Formula × Formula := cutLeft [false,false] index2388

private def index2390 : Formula × Formula := cutRight [false,false] index2388

private theorem indexEq2389 : cutSame index2389 := by
  decide +kernel

private def index2391 : Formula × Formula := cutLeft [false,false] index2390

private def index2392 : Formula × Formula := cutRight [false,false] index2390

private theorem indexEq2391 : cutSame index2391 := by
  decide +kernel

private def index2393 : Formula × Formula := cutLeft [false,false] index2392

private def index2394 : Formula × Formula := cutRight [false,false] index2392

private theorem indexEq2393 : cutSame index2393 := by
  decide +kernel

private def index2395 : Formula × Formula := cutLeft [false,false,true,false,false] index2394

private def index2396 : Formula × Formula := cutRight [false,false,true,false,false] index2394

private theorem indexEq2395 : cutSame index2395 := by
  decide +kernel

private def index2397 : Formula × Formula := cutLeft [false,false] index2396

private def index2398 : Formula × Formula := cutRight [false,false] index2396

private theorem indexEq2397 : cutSame index2397 := by
  decide +kernel

private def index2399 : Formula × Formula := cutLeft [false,false] index2398

private def index2400 : Formula × Formula := cutRight [false,false] index2398

private theorem indexEq2399 : cutSame index2399 := by
  decide +kernel

private def index2401 : Formula × Formula := cutLeft [false,false] index2400

private def index2402 : Formula × Formula := cutRight [false,false] index2400

private def index2403 : Formula × Formula := cutLeft [true] index2401

private def index2404 : Formula × Formula := cutRight [true] index2401

private theorem indexEq2403 : cutSame index2403 := by
  decide +kernel

private def index2405 : Formula × Formula := cutLeft [true] index2404

private def index2406 : Formula × Formula := cutRight [true] index2404

private theorem indexEq2405 : cutSame index2405 := by
  decide +kernel

private def index2407 : Formula × Formula := cutLeft [true] index2406

private def index2408 : Formula × Formula := cutRight [true] index2406

private theorem indexEq2407 : cutSame index2407 := by
  decide +kernel

private def index2409 : Formula × Formula := cutLeft [true] index2408

private def index2410 : Formula × Formula := cutRight [true] index2408

private theorem indexEq2409 : cutSame index2409 := by
  decide +kernel

private def index2411 : Formula × Formula := cutLeft [false] index2410

private def index2412 : Formula × Formula := cutRight [false] index2410

private theorem indexEq2411 : cutSame index2411 := by
  decide +kernel

private def index2413 : Formula × Formula := cutLeft [false,false] index2412

private def index2414 : Formula × Formula := cutRight [false,false] index2412

private theorem indexEq2413 : cutSame index2413 := by
  decide +kernel

private def index2415 : Formula × Formula := cutLeft [false,false,true,false,false] index2414

private def index2416 : Formula × Formula := cutRight [false,false,true,false,false] index2414

private theorem indexEq2415 : cutSame index2415 := by
  decide +kernel

private def index2417 : Formula × Formula := cutLeft [false,false] index2416

private def index2418 : Formula × Formula := cutRight [false,false] index2416

private theorem indexEq2417 : cutSame index2417 := by
  decide +kernel

private def index2419 : Formula × Formula := cutLeft [false,false] index2418

private def index2420 : Formula × Formula := cutRight [false,false] index2418

private theorem indexEq2419 : cutSame index2419 := by
  decide +kernel

private def index2421 : Formula × Formula := cutLeft [false,false] index2420

private def index2422 : Formula × Formula := cutRight [false,false] index2420

private def index2423 : Formula × Formula := cutLeft [true] index2421

private def index2424 : Formula × Formula := cutRight [true] index2421

private theorem indexEq2423 : cutSame index2423 := by
  decide +kernel

private def index2425 : Formula × Formula := cutLeft [true] index2424

private def index2426 : Formula × Formula := cutRight [true] index2424

private theorem indexEq2425 : cutSame index2425 := by
  decide +kernel

private def index2427 : Formula × Formula := cutLeft [true] index2426

private def index2428 : Formula × Formula := cutRight [true] index2426

private theorem indexEq2427 : cutSame index2427 := by
  decide +kernel

private theorem indexEq2428 : cutSame index2428 := by
  decide +kernel

private theorem indexEq2426 : cutSame index2426 :=
  cutJoin [true] index2426 (by rfl) (by rfl) indexEq2427 indexEq2428

private theorem indexEq2424 : cutSame index2424 :=
  cutJoin [true] index2424 (by rfl) (by rfl) indexEq2425 indexEq2426

private theorem indexEq2421 : cutSame index2421 :=
  cutJoin [true] index2421 (by rfl) (by rfl) indexEq2423 indexEq2424

private theorem indexEq2422 : cutSame index2422 := by
  decide +kernel

private theorem indexEq2420 : cutSame index2420 :=
  cutJoin [false,false] index2420 (by rfl) (by rfl) indexEq2421 indexEq2422

private theorem indexEq2418 : cutSame index2418 :=
  cutJoin [false,false] index2418 (by rfl) (by rfl) indexEq2419 indexEq2420

private theorem indexEq2416 : cutSame index2416 :=
  cutJoin [false,false] index2416 (by rfl) (by rfl) indexEq2417 indexEq2418

private theorem indexEq2414 : cutSame index2414 :=
  cutJoin [false,false,true,false,false] index2414 (by rfl) (by rfl) indexEq2415 indexEq2416

private theorem indexEq2412 : cutSame index2412 :=
  cutJoin [false,false] index2412 (by rfl) (by rfl) indexEq2413 indexEq2414

private theorem indexEq2410 : cutSame index2410 :=
  cutJoin [false] index2410 (by rfl) (by rfl) indexEq2411 indexEq2412

private theorem indexEq2408 : cutSame index2408 :=
  cutJoin [true] index2408 (by rfl) (by rfl) indexEq2409 indexEq2410

private theorem indexEq2406 : cutSame index2406 :=
  cutJoin [true] index2406 (by rfl) (by rfl) indexEq2407 indexEq2408

private theorem indexEq2404 : cutSame index2404 :=
  cutJoin [true] index2404 (by rfl) (by rfl) indexEq2405 indexEq2406

private theorem indexEq2401 : cutSame index2401 :=
  cutJoin [true] index2401 (by rfl) (by rfl) indexEq2403 indexEq2404

private theorem indexEq2402 : cutSame index2402 := by
  decide +kernel

private theorem indexEq2400 : cutSame index2400 :=
  cutJoin [false,false] index2400 (by rfl) (by rfl) indexEq2401 indexEq2402

private theorem indexEq2398 : cutSame index2398 :=
  cutJoin [false,false] index2398 (by rfl) (by rfl) indexEq2399 indexEq2400

private theorem indexEq2396 : cutSame index2396 :=
  cutJoin [false,false] index2396 (by rfl) (by rfl) indexEq2397 indexEq2398

private theorem indexEq2394 : cutSame index2394 :=
  cutJoin [false,false,true,false,false] index2394 (by rfl) (by rfl) indexEq2395 indexEq2396

private theorem indexEq2392 : cutSame index2392 :=
  cutJoin [false,false] index2392 (by rfl) (by rfl) indexEq2393 indexEq2394

private theorem indexEq2390 : cutSame index2390 :=
  cutJoin [false,false] index2390 (by rfl) (by rfl) indexEq2391 indexEq2392

private theorem indexEq2388 : cutSame index2388 :=
  cutJoin [false,false] index2388 (by rfl) (by rfl) indexEq2389 indexEq2390

private theorem indexEq2385 : cutSame index2385 :=
  cutJoin [false,true,false,false,true,false,false] index2385 (by rfl) (by rfl) indexEq2387 indexEq2388

private def index2429 : Formula × Formula := cutLeft [false,false] index2386

private def index2430 : Formula × Formula := cutRight [false,false] index2386

private theorem indexEq2429 : cutSame index2429 := by
  decide +kernel

private def index2431 : Formula × Formula := cutLeft [false,false] index2430

private def index2432 : Formula × Formula := cutRight [false,false] index2430

private theorem indexEq2431 : cutSame index2431 := by
  decide +kernel

private def index2433 : Formula × Formula := cutLeft [false,false] index2432

private def index2434 : Formula × Formula := cutRight [false,false] index2432

private theorem indexEq2433 : cutSame index2433 := by
  decide +kernel

private def index2435 : Formula × Formula := cutLeft [false,false,true,false,false] index2434

private def index2436 : Formula × Formula := cutRight [false,false,true,false,false] index2434

private theorem indexEq2435 : cutSame index2435 := by
  decide +kernel

private def index2437 : Formula × Formula := cutLeft [false,false] index2436

private def index2438 : Formula × Formula := cutRight [false,false] index2436

private theorem indexEq2437 : cutSame index2437 := by
  decide +kernel

private def index2439 : Formula × Formula := cutLeft [false,false] index2438

private def index2440 : Formula × Formula := cutRight [false,false] index2438

private theorem indexEq2439 : cutSame index2439 := by
  decide +kernel

private def index2441 : Formula × Formula := cutLeft [false,false] index2440

private def index2442 : Formula × Formula := cutRight [false,false] index2440

private def index2443 : Formula × Formula := cutLeft [true] index2441

private def index2444 : Formula × Formula := cutRight [true] index2441

private theorem indexEq2443 : cutSame index2443 := by
  decide +kernel

private def index2445 : Formula × Formula := cutLeft [true] index2444

private def index2446 : Formula × Formula := cutRight [true] index2444

private theorem indexEq2445 : cutSame index2445 := by
  decide +kernel

private def index2447 : Formula × Formula := cutLeft [true] index2446

private def index2448 : Formula × Formula := cutRight [true] index2446

private theorem indexEq2447 : cutSame index2447 := by
  decide +kernel

private theorem indexEq2448 : cutSame index2448 := by
  decide +kernel

private theorem indexEq2446 : cutSame index2446 :=
  cutJoin [true] index2446 (by rfl) (by rfl) indexEq2447 indexEq2448

private theorem indexEq2444 : cutSame index2444 :=
  cutJoin [true] index2444 (by rfl) (by rfl) indexEq2445 indexEq2446

private theorem indexEq2441 : cutSame index2441 :=
  cutJoin [true] index2441 (by rfl) (by rfl) indexEq2443 indexEq2444

private theorem indexEq2442 : cutSame index2442 := by
  decide +kernel

private theorem indexEq2440 : cutSame index2440 :=
  cutJoin [false,false] index2440 (by rfl) (by rfl) indexEq2441 indexEq2442

private theorem indexEq2438 : cutSame index2438 :=
  cutJoin [false,false] index2438 (by rfl) (by rfl) indexEq2439 indexEq2440

private theorem indexEq2436 : cutSame index2436 :=
  cutJoin [false,false] index2436 (by rfl) (by rfl) indexEq2437 indexEq2438

private theorem indexEq2434 : cutSame index2434 :=
  cutJoin [false,false,true,false,false] index2434 (by rfl) (by rfl) indexEq2435 indexEq2436

private theorem indexEq2432 : cutSame index2432 :=
  cutJoin [false,false] index2432 (by rfl) (by rfl) indexEq2433 indexEq2434

private theorem indexEq2430 : cutSame index2430 :=
  cutJoin [false,false] index2430 (by rfl) (by rfl) indexEq2431 indexEq2432

private theorem indexEq2386 : cutSame index2386 :=
  cutJoin [false,false] index2386 (by rfl) (by rfl) indexEq2429 indexEq2430

private theorem indexEq2383 : cutSame index2383 :=
  cutJoin [false,true,false,false,true,false,false] index2383 (by rfl) (by rfl) indexEq2385 indexEq2386

private theorem indexEq2384 : cutSame index2384 := by
  decide +kernel

private theorem indexEq2382 : cutSame index2382 :=
  cutJoin [false,false] index2382 (by rfl) (by rfl) indexEq2383 indexEq2384

private theorem indexEq2379 : cutSame index2379 :=
  cutJoin [false,true,false,false,true,false,false] index2379 (by rfl) (by rfl) indexEq2381 indexEq2382

private def index2449 : Formula × Formula := cutLeft [false,false] index2380

private def index2450 : Formula × Formula := cutRight [false,false] index2380

private theorem indexEq2449 : cutSame index2449 := by
  decide +kernel

private def index2451 : Formula × Formula := cutLeft [false,false] index2450

private def index2452 : Formula × Formula := cutRight [false,false] index2450

private theorem indexEq2451 : cutSame index2451 := by
  decide +kernel

private def index2453 : Formula × Formula := cutLeft [false,false,true,false,false] index2452

private def index2454 : Formula × Formula := cutRight [false,false,true,false,false] index2452

private theorem indexEq2453 : cutSame index2453 := by
  decide +kernel

private def index2455 : Formula × Formula := cutLeft [false,false] index2454

private def index2456 : Formula × Formula := cutRight [false,false] index2454

private theorem indexEq2455 : cutSame index2455 := by
  decide +kernel

private def index2457 : Formula × Formula := cutLeft [false,false] index2456

private def index2458 : Formula × Formula := cutRight [false,false] index2456

private theorem indexEq2457 : cutSame index2457 := by
  decide +kernel

private def index2459 : Formula × Formula := cutLeft [false,false] index2458

private def index2460 : Formula × Formula := cutRight [false,false] index2458

private def index2461 : Formula × Formula := cutLeft [true] index2459

private def index2462 : Formula × Formula := cutRight [true] index2459

private theorem indexEq2461 : cutSame index2461 := by
  decide +kernel

private def index2463 : Formula × Formula := cutLeft [true] index2462

private def index2464 : Formula × Formula := cutRight [true] index2462

private theorem indexEq2463 : cutSame index2463 := by
  decide +kernel

private def index2465 : Formula × Formula := cutLeft [true] index2464

private def index2466 : Formula × Formula := cutRight [true] index2464

private theorem indexEq2465 : cutSame index2465 := by
  decide +kernel

private def index2467 : Formula × Formula := cutLeft [true] index2466

private def index2468 : Formula × Formula := cutRight [true] index2466

private theorem indexEq2467 : cutSame index2467 := by
  decide +kernel

private def index2469 : Formula × Formula := cutLeft [false] index2468

private def index2470 : Formula × Formula := cutRight [false] index2468

private theorem indexEq2469 : cutSame index2469 := by
  decide +kernel

private def index2471 : Formula × Formula := cutLeft [false,false] index2470

private def index2472 : Formula × Formula := cutRight [false,false] index2470

private theorem indexEq2471 : cutSame index2471 := by
  decide +kernel

private def index2473 : Formula × Formula := cutLeft [false,false,true,false,false] index2472

private def index2474 : Formula × Formula := cutRight [false,false,true,false,false] index2472

private theorem indexEq2473 : cutSame index2473 := by
  decide +kernel

private def index2475 : Formula × Formula := cutLeft [false,false] index2474

private def index2476 : Formula × Formula := cutRight [false,false] index2474

private theorem indexEq2475 : cutSame index2475 := by
  decide +kernel

private def index2477 : Formula × Formula := cutLeft [false,false] index2476

private def index2478 : Formula × Formula := cutRight [false,false] index2476

private theorem indexEq2477 : cutSame index2477 := by
  decide +kernel

private def index2479 : Formula × Formula := cutLeft [false,false] index2478

private def index2480 : Formula × Formula := cutRight [false,false] index2478

private def index2481 : Formula × Formula := cutLeft [true] index2479

private def index2482 : Formula × Formula := cutRight [true] index2479

private theorem indexEq2481 : cutSame index2481 := by
  decide +kernel

private def index2483 : Formula × Formula := cutLeft [true] index2482

private def index2484 : Formula × Formula := cutRight [true] index2482

private theorem indexEq2483 : cutSame index2483 := by
  decide +kernel

private def index2485 : Formula × Formula := cutLeft [true] index2484

private def index2486 : Formula × Formula := cutRight [true] index2484

private theorem indexEq2485 : cutSame index2485 := by
  decide +kernel

private theorem indexEq2486 : cutSame index2486 := by
  decide +kernel

private theorem indexEq2484 : cutSame index2484 :=
  cutJoin [true] index2484 (by rfl) (by rfl) indexEq2485 indexEq2486

private theorem indexEq2482 : cutSame index2482 :=
  cutJoin [true] index2482 (by rfl) (by rfl) indexEq2483 indexEq2484

private theorem indexEq2479 : cutSame index2479 :=
  cutJoin [true] index2479 (by rfl) (by rfl) indexEq2481 indexEq2482

private theorem indexEq2480 : cutSame index2480 := by
  decide +kernel

private theorem indexEq2478 : cutSame index2478 :=
  cutJoin [false,false] index2478 (by rfl) (by rfl) indexEq2479 indexEq2480

private theorem indexEq2476 : cutSame index2476 :=
  cutJoin [false,false] index2476 (by rfl) (by rfl) indexEq2477 indexEq2478

private theorem indexEq2474 : cutSame index2474 :=
  cutJoin [false,false] index2474 (by rfl) (by rfl) indexEq2475 indexEq2476

private theorem indexEq2472 : cutSame index2472 :=
  cutJoin [false,false,true,false,false] index2472 (by rfl) (by rfl) indexEq2473 indexEq2474

private theorem indexEq2470 : cutSame index2470 :=
  cutJoin [false,false] index2470 (by rfl) (by rfl) indexEq2471 indexEq2472

private theorem indexEq2468 : cutSame index2468 :=
  cutJoin [false] index2468 (by rfl) (by rfl) indexEq2469 indexEq2470

private theorem indexEq2466 : cutSame index2466 :=
  cutJoin [true] index2466 (by rfl) (by rfl) indexEq2467 indexEq2468

private theorem indexEq2464 : cutSame index2464 :=
  cutJoin [true] index2464 (by rfl) (by rfl) indexEq2465 indexEq2466

private theorem indexEq2462 : cutSame index2462 :=
  cutJoin [true] index2462 (by rfl) (by rfl) indexEq2463 indexEq2464

private theorem indexEq2459 : cutSame index2459 :=
  cutJoin [true] index2459 (by rfl) (by rfl) indexEq2461 indexEq2462

private theorem indexEq2460 : cutSame index2460 := by
  decide +kernel

private theorem indexEq2458 : cutSame index2458 :=
  cutJoin [false,false] index2458 (by rfl) (by rfl) indexEq2459 indexEq2460

private theorem indexEq2456 : cutSame index2456 :=
  cutJoin [false,false] index2456 (by rfl) (by rfl) indexEq2457 indexEq2458

private theorem indexEq2454 : cutSame index2454 :=
  cutJoin [false,false] index2454 (by rfl) (by rfl) indexEq2455 indexEq2456

private theorem indexEq2452 : cutSame index2452 :=
  cutJoin [false,false,true,false,false] index2452 (by rfl) (by rfl) indexEq2453 indexEq2454

private theorem indexEq2450 : cutSame index2450 :=
  cutJoin [false,false] index2450 (by rfl) (by rfl) indexEq2451 indexEq2452

private theorem indexEq2380 : cutSame index2380 :=
  cutJoin [false,false] index2380 (by rfl) (by rfl) indexEq2449 indexEq2450

private theorem indexEq2334 : cutSame index2334 :=
  cutJoin [false,false] index2334 (by rfl) (by rfl) indexEq2379 indexEq2380

private theorem indexEq2331 : cutSame index2331 :=
  cutJoin [false,true,false,false,true,false,false] index2331 (by rfl) (by rfl) indexEq2333 indexEq2334

private theorem indexEq2332 : cutSame index2332 := by
  decide +kernel

private theorem indexEq2330 : cutSame index2330 :=
  cutJoin [false,false] index2330 (by rfl) (by rfl) indexEq2331 indexEq2332

private theorem indexEq2327 : cutSame index2327 :=
  cutJoin [false,true,false,false,true,false,false] index2327 (by rfl) (by rfl) indexEq2329 indexEq2330

private def index2487 : Formula × Formula := cutLeft [false,false,true,false,false,true,false,false] index2328

private def index2488 : Formula × Formula := cutRight [false,false,true,false,false,true,false,false] index2328

private theorem indexEq2487 : cutSame index2487 := by
  decide +kernel

private def index2489 : Formula × Formula := cutLeft [false,false] index2488

private def index2490 : Formula × Formula := cutRight [false,false] index2488

private def index2491 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2489

private def index2492 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2489

private theorem indexEq2491 : cutSame index2491 := by
  decide +kernel

private def index2493 : Formula × Formula := cutLeft [false,false] index2492

private def index2494 : Formula × Formula := cutRight [false,false] index2492

private def index2495 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2493

private def index2496 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2493

private def index2497 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2495

private def index2498 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2495

private def index2499 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2497

private def index2500 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2497

private def index2501 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2499

private def index2502 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2499

private theorem indexEq2501 : cutSame index2501 := by
  decide +kernel

private def index2503 : Formula × Formula := cutLeft [false,false] index2502

private def index2504 : Formula × Formula := cutRight [false,false] index2502

private theorem indexEq2503 : cutSame index2503 := by
  decide +kernel

private def index2505 : Formula × Formula := cutLeft [false,false] index2504

private def index2506 : Formula × Formula := cutRight [false,false] index2504

private theorem indexEq2505 : cutSame index2505 := by
  decide +kernel

private def index2507 : Formula × Formula := cutLeft [false,false] index2506

private def index2508 : Formula × Formula := cutRight [false,false] index2506

private theorem indexEq2507 : cutSame index2507 := by
  decide +kernel

private def index2509 : Formula × Formula := cutLeft [false,false,true,false,false] index2508

private def index2510 : Formula × Formula := cutRight [false,false,true,false,false] index2508

private theorem indexEq2509 : cutSame index2509 := by
  decide +kernel

private def index2511 : Formula × Formula := cutLeft [false,false] index2510

private def index2512 : Formula × Formula := cutRight [false,false] index2510

private theorem indexEq2511 : cutSame index2511 := by
  decide +kernel

private def index2513 : Formula × Formula := cutLeft [false,false] index2512

private def index2514 : Formula × Formula := cutRight [false,false] index2512

private theorem indexEq2513 : cutSame index2513 := by
  decide +kernel

private def index2515 : Formula × Formula := cutLeft [false,false] index2514

private def index2516 : Formula × Formula := cutRight [false,false] index2514

private def index2517 : Formula × Formula := cutLeft [true] index2515

private def index2518 : Formula × Formula := cutRight [true] index2515

private theorem indexEq2517 : cutSame index2517 := by
  decide +kernel

private def index2519 : Formula × Formula := cutLeft [true] index2518

private def index2520 : Formula × Formula := cutRight [true] index2518

private theorem indexEq2519 : cutSame index2519 := by
  decide +kernel

private def index2521 : Formula × Formula := cutLeft [true] index2520

private def index2522 : Formula × Formula := cutRight [true] index2520

private theorem indexEq2521 : cutSame index2521 := by
  decide +kernel

private def index2523 : Formula × Formula := cutLeft [true] index2522

private def index2524 : Formula × Formula := cutRight [true] index2522

private theorem indexEq2523 : cutSame index2523 := by
  decide +kernel

private def index2525 : Formula × Formula := cutLeft [false] index2524

private def index2526 : Formula × Formula := cutRight [false] index2524

private theorem indexEq2525 : cutSame index2525 := by
  decide +kernel

private def index2527 : Formula × Formula := cutLeft [false,false] index2526

private def index2528 : Formula × Formula := cutRight [false,false] index2526

private theorem indexEq2527 : cutSame index2527 := by
  decide +kernel

private def index2529 : Formula × Formula := cutLeft [false,false,true,false,false] index2528

private def index2530 : Formula × Formula := cutRight [false,false,true,false,false] index2528

private theorem indexEq2529 : cutSame index2529 := by
  decide +kernel

private def index2531 : Formula × Formula := cutLeft [false,false] index2530

private def index2532 : Formula × Formula := cutRight [false,false] index2530

private theorem indexEq2531 : cutSame index2531 := by
  decide +kernel

private def index2533 : Formula × Formula := cutLeft [false,false] index2532

private def index2534 : Formula × Formula := cutRight [false,false] index2532

private theorem indexEq2533 : cutSame index2533 := by
  decide +kernel

private def index2535 : Formula × Formula := cutLeft [false,false] index2534

private def index2536 : Formula × Formula := cutRight [false,false] index2534

private def index2537 : Formula × Formula := cutLeft [true] index2535

private def index2538 : Formula × Formula := cutRight [true] index2535

private theorem indexEq2537 : cutSame index2537 := by
  decide +kernel

private def index2539 : Formula × Formula := cutLeft [true] index2538

private def index2540 : Formula × Formula := cutRight [true] index2538

private theorem indexEq2539 : cutSame index2539 := by
  decide +kernel

private def index2541 : Formula × Formula := cutLeft [true] index2540

private def index2542 : Formula × Formula := cutRight [true] index2540

private theorem indexEq2541 : cutSame index2541 := by
  decide +kernel

private theorem indexEq2542 : cutSame index2542 := by
  decide +kernel

private theorem indexEq2540 : cutSame index2540 :=
  cutJoin [true] index2540 (by rfl) (by rfl) indexEq2541 indexEq2542

private theorem indexEq2538 : cutSame index2538 :=
  cutJoin [true] index2538 (by rfl) (by rfl) indexEq2539 indexEq2540

private theorem indexEq2535 : cutSame index2535 :=
  cutJoin [true] index2535 (by rfl) (by rfl) indexEq2537 indexEq2538

private theorem indexEq2536 : cutSame index2536 := by
  decide +kernel

private theorem indexEq2534 : cutSame index2534 :=
  cutJoin [false,false] index2534 (by rfl) (by rfl) indexEq2535 indexEq2536

private theorem indexEq2532 : cutSame index2532 :=
  cutJoin [false,false] index2532 (by rfl) (by rfl) indexEq2533 indexEq2534

private theorem indexEq2530 : cutSame index2530 :=
  cutJoin [false,false] index2530 (by rfl) (by rfl) indexEq2531 indexEq2532

private theorem indexEq2528 : cutSame index2528 :=
  cutJoin [false,false,true,false,false] index2528 (by rfl) (by rfl) indexEq2529 indexEq2530

private theorem indexEq2526 : cutSame index2526 :=
  cutJoin [false,false] index2526 (by rfl) (by rfl) indexEq2527 indexEq2528

private theorem indexEq2524 : cutSame index2524 :=
  cutJoin [false] index2524 (by rfl) (by rfl) indexEq2525 indexEq2526

private theorem indexEq2522 : cutSame index2522 :=
  cutJoin [true] index2522 (by rfl) (by rfl) indexEq2523 indexEq2524

private theorem indexEq2520 : cutSame index2520 :=
  cutJoin [true] index2520 (by rfl) (by rfl) indexEq2521 indexEq2522

private theorem indexEq2518 : cutSame index2518 :=
  cutJoin [true] index2518 (by rfl) (by rfl) indexEq2519 indexEq2520

private theorem indexEq2515 : cutSame index2515 :=
  cutJoin [true] index2515 (by rfl) (by rfl) indexEq2517 indexEq2518

private theorem indexEq2516 : cutSame index2516 := by
  decide +kernel

private theorem indexEq2514 : cutSame index2514 :=
  cutJoin [false,false] index2514 (by rfl) (by rfl) indexEq2515 indexEq2516

private theorem indexEq2512 : cutSame index2512 :=
  cutJoin [false,false] index2512 (by rfl) (by rfl) indexEq2513 indexEq2514

private theorem indexEq2510 : cutSame index2510 :=
  cutJoin [false,false] index2510 (by rfl) (by rfl) indexEq2511 indexEq2512

private theorem indexEq2508 : cutSame index2508 :=
  cutJoin [false,false,true,false,false] index2508 (by rfl) (by rfl) indexEq2509 indexEq2510

private theorem indexEq2506 : cutSame index2506 :=
  cutJoin [false,false] index2506 (by rfl) (by rfl) indexEq2507 indexEq2508

private theorem indexEq2504 : cutSame index2504 :=
  cutJoin [false,false] index2504 (by rfl) (by rfl) indexEq2505 indexEq2506

private theorem indexEq2502 : cutSame index2502 :=
  cutJoin [false,false] index2502 (by rfl) (by rfl) indexEq2503 indexEq2504

private theorem indexEq2499 : cutSame index2499 :=
  cutJoin [false,true,false,false,true,false,false] index2499 (by rfl) (by rfl) indexEq2501 indexEq2502

private theorem indexEq2500 : cutSame index2500 := by
  decide +kernel

private theorem indexEq2497 : cutSame index2497 :=
  cutJoin [false,true,false,false,true,false,false] index2497 (by rfl) (by rfl) indexEq2499 indexEq2500

private def index2543 : Formula × Formula := cutLeft [false,false] index2498

private def index2544 : Formula × Formula := cutRight [false,false] index2498

private def index2545 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2543

private def index2546 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2543

private theorem indexEq2545 : cutSame index2545 := by
  decide +kernel

private def index2547 : Formula × Formula := cutLeft [false,false] index2546

private def index2548 : Formula × Formula := cutRight [false,false] index2546

private def index2549 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2547

private def index2550 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2547

private def index2551 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2549

private def index2552 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2549

private theorem indexEq2551 : cutSame index2551 := by
  decide +kernel

private def index2553 : Formula × Formula := cutLeft [false,false] index2552

private def index2554 : Formula × Formula := cutRight [false,false] index2552

private theorem indexEq2553 : cutSame index2553 := by
  decide +kernel

private def index2555 : Formula × Formula := cutLeft [false,false] index2554

private def index2556 : Formula × Formula := cutRight [false,false] index2554

private theorem indexEq2555 : cutSame index2555 := by
  decide +kernel

private def index2557 : Formula × Formula := cutLeft [false,false] index2556

private def index2558 : Formula × Formula := cutRight [false,false] index2556

private theorem indexEq2557 : cutSame index2557 := by
  decide +kernel

private def index2559 : Formula × Formula := cutLeft [false,false,true,false,false] index2558

private def index2560 : Formula × Formula := cutRight [false,false,true,false,false] index2558

private theorem indexEq2559 : cutSame index2559 := by
  decide +kernel

private def index2561 : Formula × Formula := cutLeft [false,false] index2560

private def index2562 : Formula × Formula := cutRight [false,false] index2560

private theorem indexEq2561 : cutSame index2561 := by
  decide +kernel

private def index2563 : Formula × Formula := cutLeft [false,false] index2562

private def index2564 : Formula × Formula := cutRight [false,false] index2562

private theorem indexEq2563 : cutSame index2563 := by
  decide +kernel

private def index2565 : Formula × Formula := cutLeft [false,false] index2564

private def index2566 : Formula × Formula := cutRight [false,false] index2564

private def index2567 : Formula × Formula := cutLeft [true] index2565

private def index2568 : Formula × Formula := cutRight [true] index2565

private theorem indexEq2567 : cutSame index2567 := by
  decide +kernel

private def index2569 : Formula × Formula := cutLeft [true] index2568

private def index2570 : Formula × Formula := cutRight [true] index2568

private theorem indexEq2569 : cutSame index2569 := by
  decide +kernel

private def index2571 : Formula × Formula := cutLeft [true] index2570

private def index2572 : Formula × Formula := cutRight [true] index2570

private theorem indexEq2571 : cutSame index2571 := by
  decide +kernel

private def index2573 : Formula × Formula := cutLeft [true] index2572

private def index2574 : Formula × Formula := cutRight [true] index2572

private theorem indexEq2573 : cutSame index2573 := by
  decide +kernel

private def index2575 : Formula × Formula := cutLeft [false] index2574

private def index2576 : Formula × Formula := cutRight [false] index2574

private theorem indexEq2575 : cutSame index2575 := by
  decide +kernel

private def index2577 : Formula × Formula := cutLeft [false,false] index2576

private def index2578 : Formula × Formula := cutRight [false,false] index2576

private theorem indexEq2577 : cutSame index2577 := by
  decide +kernel

private def index2579 : Formula × Formula := cutLeft [false,false,true,false,false] index2578

private def index2580 : Formula × Formula := cutRight [false,false,true,false,false] index2578

private theorem indexEq2579 : cutSame index2579 := by
  decide +kernel

private def index2581 : Formula × Formula := cutLeft [false,false] index2580

private def index2582 : Formula × Formula := cutRight [false,false] index2580

private theorem indexEq2581 : cutSame index2581 := by
  decide +kernel

private def index2583 : Formula × Formula := cutLeft [false,false] index2582

private def index2584 : Formula × Formula := cutRight [false,false] index2582

private theorem indexEq2583 : cutSame index2583 := by
  decide +kernel

private def index2585 : Formula × Formula := cutLeft [false,false] index2584

private def index2586 : Formula × Formula := cutRight [false,false] index2584

private def index2587 : Formula × Formula := cutLeft [true] index2585

private def index2588 : Formula × Formula := cutRight [true] index2585

private theorem indexEq2587 : cutSame index2587 := by
  decide +kernel

private def index2589 : Formula × Formula := cutLeft [true] index2588

private def index2590 : Formula × Formula := cutRight [true] index2588

private theorem indexEq2589 : cutSame index2589 := by
  decide +kernel

private def index2591 : Formula × Formula := cutLeft [true] index2590

private def index2592 : Formula × Formula := cutRight [true] index2590

private theorem indexEq2591 : cutSame index2591 := by
  decide +kernel

private theorem indexEq2592 : cutSame index2592 := by
  decide +kernel

private theorem indexEq2590 : cutSame index2590 :=
  cutJoin [true] index2590 (by rfl) (by rfl) indexEq2591 indexEq2592

private theorem indexEq2588 : cutSame index2588 :=
  cutJoin [true] index2588 (by rfl) (by rfl) indexEq2589 indexEq2590

private theorem indexEq2585 : cutSame index2585 :=
  cutJoin [true] index2585 (by rfl) (by rfl) indexEq2587 indexEq2588

private theorem indexEq2586 : cutSame index2586 := by
  decide +kernel

private theorem indexEq2584 : cutSame index2584 :=
  cutJoin [false,false] index2584 (by rfl) (by rfl) indexEq2585 indexEq2586

private theorem indexEq2582 : cutSame index2582 :=
  cutJoin [false,false] index2582 (by rfl) (by rfl) indexEq2583 indexEq2584

private theorem indexEq2580 : cutSame index2580 :=
  cutJoin [false,false] index2580 (by rfl) (by rfl) indexEq2581 indexEq2582

private theorem indexEq2578 : cutSame index2578 :=
  cutJoin [false,false,true,false,false] index2578 (by rfl) (by rfl) indexEq2579 indexEq2580

private theorem indexEq2576 : cutSame index2576 :=
  cutJoin [false,false] index2576 (by rfl) (by rfl) indexEq2577 indexEq2578

private theorem indexEq2574 : cutSame index2574 :=
  cutJoin [false] index2574 (by rfl) (by rfl) indexEq2575 indexEq2576

private theorem indexEq2572 : cutSame index2572 :=
  cutJoin [true] index2572 (by rfl) (by rfl) indexEq2573 indexEq2574

private theorem indexEq2570 : cutSame index2570 :=
  cutJoin [true] index2570 (by rfl) (by rfl) indexEq2571 indexEq2572

private theorem indexEq2568 : cutSame index2568 :=
  cutJoin [true] index2568 (by rfl) (by rfl) indexEq2569 indexEq2570

private theorem indexEq2565 : cutSame index2565 :=
  cutJoin [true] index2565 (by rfl) (by rfl) indexEq2567 indexEq2568

private theorem indexEq2566 : cutSame index2566 := by
  decide +kernel

private theorem indexEq2564 : cutSame index2564 :=
  cutJoin [false,false] index2564 (by rfl) (by rfl) indexEq2565 indexEq2566

private theorem indexEq2562 : cutSame index2562 :=
  cutJoin [false,false] index2562 (by rfl) (by rfl) indexEq2563 indexEq2564

private theorem indexEq2560 : cutSame index2560 :=
  cutJoin [false,false] index2560 (by rfl) (by rfl) indexEq2561 indexEq2562

private theorem indexEq2558 : cutSame index2558 :=
  cutJoin [false,false,true,false,false] index2558 (by rfl) (by rfl) indexEq2559 indexEq2560

private theorem indexEq2556 : cutSame index2556 :=
  cutJoin [false,false] index2556 (by rfl) (by rfl) indexEq2557 indexEq2558

private theorem indexEq2554 : cutSame index2554 :=
  cutJoin [false,false] index2554 (by rfl) (by rfl) indexEq2555 indexEq2556

private theorem indexEq2552 : cutSame index2552 :=
  cutJoin [false,false] index2552 (by rfl) (by rfl) indexEq2553 indexEq2554

private theorem indexEq2549 : cutSame index2549 :=
  cutJoin [false,true,false,false,true,false,false] index2549 (by rfl) (by rfl) indexEq2551 indexEq2552

private def index2593 : Formula × Formula := cutLeft [false,false] index2550

private def index2594 : Formula × Formula := cutRight [false,false] index2550

private theorem indexEq2593 : cutSame index2593 := by
  decide +kernel

private def index2595 : Formula × Formula := cutLeft [false,false] index2594

private def index2596 : Formula × Formula := cutRight [false,false] index2594

private theorem indexEq2595 : cutSame index2595 := by
  decide +kernel

private def index2597 : Formula × Formula := cutLeft [false,false] index2596

private def index2598 : Formula × Formula := cutRight [false,false] index2596

private theorem indexEq2597 : cutSame index2597 := by
  decide +kernel

private def index2599 : Formula × Formula := cutLeft [false,false,true,false,false] index2598

private def index2600 : Formula × Formula := cutRight [false,false,true,false,false] index2598

private theorem indexEq2599 : cutSame index2599 := by
  decide +kernel

private def index2601 : Formula × Formula := cutLeft [false,false] index2600

private def index2602 : Formula × Formula := cutRight [false,false] index2600

private theorem indexEq2601 : cutSame index2601 := by
  decide +kernel

private def index2603 : Formula × Formula := cutLeft [false,false] index2602

private def index2604 : Formula × Formula := cutRight [false,false] index2602

private theorem indexEq2603 : cutSame index2603 := by
  decide +kernel

private def index2605 : Formula × Formula := cutLeft [false,false] index2604

private def index2606 : Formula × Formula := cutRight [false,false] index2604

private def index2607 : Formula × Formula := cutLeft [true] index2605

private def index2608 : Formula × Formula := cutRight [true] index2605

private theorem indexEq2607 : cutSame index2607 := by
  decide +kernel

private def index2609 : Formula × Formula := cutLeft [true] index2608

private def index2610 : Formula × Formula := cutRight [true] index2608

private theorem indexEq2609 : cutSame index2609 := by
  decide +kernel

private def index2611 : Formula × Formula := cutLeft [true] index2610

private def index2612 : Formula × Formula := cutRight [true] index2610

private theorem indexEq2611 : cutSame index2611 := by
  decide +kernel

private theorem indexEq2612 : cutSame index2612 := by
  decide +kernel

private theorem indexEq2610 : cutSame index2610 :=
  cutJoin [true] index2610 (by rfl) (by rfl) indexEq2611 indexEq2612

private theorem indexEq2608 : cutSame index2608 :=
  cutJoin [true] index2608 (by rfl) (by rfl) indexEq2609 indexEq2610

private theorem indexEq2605 : cutSame index2605 :=
  cutJoin [true] index2605 (by rfl) (by rfl) indexEq2607 indexEq2608

private theorem indexEq2606 : cutSame index2606 := by
  decide +kernel

private theorem indexEq2604 : cutSame index2604 :=
  cutJoin [false,false] index2604 (by rfl) (by rfl) indexEq2605 indexEq2606

private theorem indexEq2602 : cutSame index2602 :=
  cutJoin [false,false] index2602 (by rfl) (by rfl) indexEq2603 indexEq2604

private theorem indexEq2600 : cutSame index2600 :=
  cutJoin [false,false] index2600 (by rfl) (by rfl) indexEq2601 indexEq2602

private theorem indexEq2598 : cutSame index2598 :=
  cutJoin [false,false,true,false,false] index2598 (by rfl) (by rfl) indexEq2599 indexEq2600

private theorem indexEq2596 : cutSame index2596 :=
  cutJoin [false,false] index2596 (by rfl) (by rfl) indexEq2597 indexEq2598

private theorem indexEq2594 : cutSame index2594 :=
  cutJoin [false,false] index2594 (by rfl) (by rfl) indexEq2595 indexEq2596

private theorem indexEq2550 : cutSame index2550 :=
  cutJoin [false,false] index2550 (by rfl) (by rfl) indexEq2593 indexEq2594

private theorem indexEq2547 : cutSame index2547 :=
  cutJoin [false,true,false,false,true,false,false] index2547 (by rfl) (by rfl) indexEq2549 indexEq2550

private theorem indexEq2548 : cutSame index2548 := by
  decide +kernel

private theorem indexEq2546 : cutSame index2546 :=
  cutJoin [false,false] index2546 (by rfl) (by rfl) indexEq2547 indexEq2548

private theorem indexEq2543 : cutSame index2543 :=
  cutJoin [false,true,false,false,true,false,false] index2543 (by rfl) (by rfl) indexEq2545 indexEq2546

private def index2613 : Formula × Formula := cutLeft [false,false] index2544

private def index2614 : Formula × Formula := cutRight [false,false] index2544

private theorem indexEq2613 : cutSame index2613 := by
  decide +kernel

private def index2615 : Formula × Formula := cutLeft [false,false] index2614

private def index2616 : Formula × Formula := cutRight [false,false] index2614

private theorem indexEq2615 : cutSame index2615 := by
  decide +kernel

private def index2617 : Formula × Formula := cutLeft [false,false,true,false,false] index2616

private def index2618 : Formula × Formula := cutRight [false,false,true,false,false] index2616

private theorem indexEq2617 : cutSame index2617 := by
  decide +kernel

private def index2619 : Formula × Formula := cutLeft [false,false] index2618

private def index2620 : Formula × Formula := cutRight [false,false] index2618

private theorem indexEq2619 : cutSame index2619 := by
  decide +kernel

private def index2621 : Formula × Formula := cutLeft [false,false] index2620

private def index2622 : Formula × Formula := cutRight [false,false] index2620

private theorem indexEq2621 : cutSame index2621 := by
  decide +kernel

private def index2623 : Formula × Formula := cutLeft [false,false] index2622

private def index2624 : Formula × Formula := cutRight [false,false] index2622

private def index2625 : Formula × Formula := cutLeft [true] index2623

private def index2626 : Formula × Formula := cutRight [true] index2623

private theorem indexEq2625 : cutSame index2625 := by
  decide +kernel

private def index2627 : Formula × Formula := cutLeft [true] index2626

private def index2628 : Formula × Formula := cutRight [true] index2626

private theorem indexEq2627 : cutSame index2627 := by
  decide +kernel

private def index2629 : Formula × Formula := cutLeft [true] index2628

private def index2630 : Formula × Formula := cutRight [true] index2628

private theorem indexEq2629 : cutSame index2629 := by
  decide +kernel

private def index2631 : Formula × Formula := cutLeft [true] index2630

private def index2632 : Formula × Formula := cutRight [true] index2630

private theorem indexEq2631 : cutSame index2631 := by
  decide +kernel

private def index2633 : Formula × Formula := cutLeft [false] index2632

private def index2634 : Formula × Formula := cutRight [false] index2632

private theorem indexEq2633 : cutSame index2633 := by
  decide +kernel

private def index2635 : Formula × Formula := cutLeft [false,false] index2634

private def index2636 : Formula × Formula := cutRight [false,false] index2634

private theorem indexEq2635 : cutSame index2635 := by
  decide +kernel

private def index2637 : Formula × Formula := cutLeft [false,false,true,false,false] index2636

private def index2638 : Formula × Formula := cutRight [false,false,true,false,false] index2636

private theorem indexEq2637 : cutSame index2637 := by
  decide +kernel

private def index2639 : Formula × Formula := cutLeft [false,false] index2638

private def index2640 : Formula × Formula := cutRight [false,false] index2638

private theorem indexEq2639 : cutSame index2639 := by
  decide +kernel

private def index2641 : Formula × Formula := cutLeft [false,false] index2640

private def index2642 : Formula × Formula := cutRight [false,false] index2640

private theorem indexEq2641 : cutSame index2641 := by
  decide +kernel

private def index2643 : Formula × Formula := cutLeft [false,false] index2642

private def index2644 : Formula × Formula := cutRight [false,false] index2642

private def index2645 : Formula × Formula := cutLeft [true] index2643

private def index2646 : Formula × Formula := cutRight [true] index2643

private theorem indexEq2645 : cutSame index2645 := by
  decide +kernel

private def index2647 : Formula × Formula := cutLeft [true] index2646

private def index2648 : Formula × Formula := cutRight [true] index2646

private theorem indexEq2647 : cutSame index2647 := by
  decide +kernel

private def index2649 : Formula × Formula := cutLeft [true] index2648

private def index2650 : Formula × Formula := cutRight [true] index2648

private theorem indexEq2649 : cutSame index2649 := by
  decide +kernel

private theorem indexEq2650 : cutSame index2650 := by
  decide +kernel

private theorem indexEq2648 : cutSame index2648 :=
  cutJoin [true] index2648 (by rfl) (by rfl) indexEq2649 indexEq2650

private theorem indexEq2646 : cutSame index2646 :=
  cutJoin [true] index2646 (by rfl) (by rfl) indexEq2647 indexEq2648

private theorem indexEq2643 : cutSame index2643 :=
  cutJoin [true] index2643 (by rfl) (by rfl) indexEq2645 indexEq2646

private theorem indexEq2644 : cutSame index2644 := by
  decide +kernel

private theorem indexEq2642 : cutSame index2642 :=
  cutJoin [false,false] index2642 (by rfl) (by rfl) indexEq2643 indexEq2644

private theorem indexEq2640 : cutSame index2640 :=
  cutJoin [false,false] index2640 (by rfl) (by rfl) indexEq2641 indexEq2642

private theorem indexEq2638 : cutSame index2638 :=
  cutJoin [false,false] index2638 (by rfl) (by rfl) indexEq2639 indexEq2640

private theorem indexEq2636 : cutSame index2636 :=
  cutJoin [false,false,true,false,false] index2636 (by rfl) (by rfl) indexEq2637 indexEq2638

private theorem indexEq2634 : cutSame index2634 :=
  cutJoin [false,false] index2634 (by rfl) (by rfl) indexEq2635 indexEq2636

private theorem indexEq2632 : cutSame index2632 :=
  cutJoin [false] index2632 (by rfl) (by rfl) indexEq2633 indexEq2634

private theorem indexEq2630 : cutSame index2630 :=
  cutJoin [true] index2630 (by rfl) (by rfl) indexEq2631 indexEq2632

private theorem indexEq2628 : cutSame index2628 :=
  cutJoin [true] index2628 (by rfl) (by rfl) indexEq2629 indexEq2630

private theorem indexEq2626 : cutSame index2626 :=
  cutJoin [true] index2626 (by rfl) (by rfl) indexEq2627 indexEq2628

private theorem indexEq2623 : cutSame index2623 :=
  cutJoin [true] index2623 (by rfl) (by rfl) indexEq2625 indexEq2626

private theorem indexEq2624 : cutSame index2624 := by
  decide +kernel

private theorem indexEq2622 : cutSame index2622 :=
  cutJoin [false,false] index2622 (by rfl) (by rfl) indexEq2623 indexEq2624

private theorem indexEq2620 : cutSame index2620 :=
  cutJoin [false,false] index2620 (by rfl) (by rfl) indexEq2621 indexEq2622

private theorem indexEq2618 : cutSame index2618 :=
  cutJoin [false,false] index2618 (by rfl) (by rfl) indexEq2619 indexEq2620

private theorem indexEq2616 : cutSame index2616 :=
  cutJoin [false,false,true,false,false] index2616 (by rfl) (by rfl) indexEq2617 indexEq2618

private theorem indexEq2614 : cutSame index2614 :=
  cutJoin [false,false] index2614 (by rfl) (by rfl) indexEq2615 indexEq2616

private theorem indexEq2544 : cutSame index2544 :=
  cutJoin [false,false] index2544 (by rfl) (by rfl) indexEq2613 indexEq2614

private theorem indexEq2498 : cutSame index2498 :=
  cutJoin [false,false] index2498 (by rfl) (by rfl) indexEq2543 indexEq2544

private theorem indexEq2495 : cutSame index2495 :=
  cutJoin [false,true,false,false,true,false,false] index2495 (by rfl) (by rfl) indexEq2497 indexEq2498

private def index2651 : Formula × Formula := cutLeft [false,false] index2496

private def index2652 : Formula × Formula := cutRight [false,false] index2496

private def index2653 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2651

private def index2654 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2651

private theorem indexEq2653 : cutSame index2653 := by
  decide +kernel

private def index2655 : Formula × Formula := cutLeft [false,false] index2654

private def index2656 : Formula × Formula := cutRight [false,false] index2654

private def index2657 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2655

private def index2658 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2655

private def index2659 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2657

private def index2660 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2657

private def index2661 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2659

private def index2662 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2659

private theorem indexEq2661 : cutSame index2661 := by
  decide +kernel

private def index2663 : Formula × Formula := cutLeft [false,false] index2662

private def index2664 : Formula × Formula := cutRight [false,false] index2662

private theorem indexEq2663 : cutSame index2663 := by
  decide +kernel

private def index2665 : Formula × Formula := cutLeft [false,false] index2664

private def index2666 : Formula × Formula := cutRight [false,false] index2664

private theorem indexEq2665 : cutSame index2665 := by
  decide +kernel

private def index2667 : Formula × Formula := cutLeft [false,false] index2666

private def index2668 : Formula × Formula := cutRight [false,false] index2666

private theorem indexEq2667 : cutSame index2667 := by
  decide +kernel

private def index2669 : Formula × Formula := cutLeft [false,false,true,false,false] index2668

private def index2670 : Formula × Formula := cutRight [false,false,true,false,false] index2668

private theorem indexEq2669 : cutSame index2669 := by
  decide +kernel

private def index2671 : Formula × Formula := cutLeft [false,false] index2670

private def index2672 : Formula × Formula := cutRight [false,false] index2670

private theorem indexEq2671 : cutSame index2671 := by
  decide +kernel

private def index2673 : Formula × Formula := cutLeft [false,false] index2672

private def index2674 : Formula × Formula := cutRight [false,false] index2672

private theorem indexEq2673 : cutSame index2673 := by
  decide +kernel

private def index2675 : Formula × Formula := cutLeft [false,false] index2674

private def index2676 : Formula × Formula := cutRight [false,false] index2674

private def index2677 : Formula × Formula := cutLeft [true] index2675

private def index2678 : Formula × Formula := cutRight [true] index2675

private theorem indexEq2677 : cutSame index2677 := by
  decide +kernel

private def index2679 : Formula × Formula := cutLeft [true] index2678

private def index2680 : Formula × Formula := cutRight [true] index2678

private theorem indexEq2679 : cutSame index2679 := by
  decide +kernel

private def index2681 : Formula × Formula := cutLeft [true] index2680

private def index2682 : Formula × Formula := cutRight [true] index2680

private theorem indexEq2681 : cutSame index2681 := by
  decide +kernel

private def index2683 : Formula × Formula := cutLeft [true] index2682

private def index2684 : Formula × Formula := cutRight [true] index2682

private theorem indexEq2683 : cutSame index2683 := by
  decide +kernel

private def index2685 : Formula × Formula := cutLeft [false] index2684

private def index2686 : Formula × Formula := cutRight [false] index2684

private theorem indexEq2685 : cutSame index2685 := by
  decide +kernel

private def index2687 : Formula × Formula := cutLeft [false,false] index2686

private def index2688 : Formula × Formula := cutRight [false,false] index2686

private theorem indexEq2687 : cutSame index2687 := by
  decide +kernel

private def index2689 : Formula × Formula := cutLeft [false,false,true,false,false] index2688

private def index2690 : Formula × Formula := cutRight [false,false,true,false,false] index2688

private theorem indexEq2689 : cutSame index2689 := by
  decide +kernel

private def index2691 : Formula × Formula := cutLeft [false,false] index2690

private def index2692 : Formula × Formula := cutRight [false,false] index2690

private theorem indexEq2691 : cutSame index2691 := by
  decide +kernel

private def index2693 : Formula × Formula := cutLeft [false,false] index2692

private def index2694 : Formula × Formula := cutRight [false,false] index2692

private theorem indexEq2693 : cutSame index2693 := by
  decide +kernel

private def index2695 : Formula × Formula := cutLeft [false,false] index2694

private def index2696 : Formula × Formula := cutRight [false,false] index2694

private def index2697 : Formula × Formula := cutLeft [true] index2695

private def index2698 : Formula × Formula := cutRight [true] index2695

private theorem indexEq2697 : cutSame index2697 := by
  decide +kernel

private def index2699 : Formula × Formula := cutLeft [true] index2698

private def index2700 : Formula × Formula := cutRight [true] index2698

private theorem indexEq2699 : cutSame index2699 := by
  decide +kernel

private def index2701 : Formula × Formula := cutLeft [true] index2700

private def index2702 : Formula × Formula := cutRight [true] index2700

private theorem indexEq2701 : cutSame index2701 := by
  decide +kernel

private theorem indexEq2702 : cutSame index2702 := by
  decide +kernel

private theorem indexEq2700 : cutSame index2700 :=
  cutJoin [true] index2700 (by rfl) (by rfl) indexEq2701 indexEq2702

private theorem indexEq2698 : cutSame index2698 :=
  cutJoin [true] index2698 (by rfl) (by rfl) indexEq2699 indexEq2700

private theorem indexEq2695 : cutSame index2695 :=
  cutJoin [true] index2695 (by rfl) (by rfl) indexEq2697 indexEq2698

private theorem indexEq2696 : cutSame index2696 := by
  decide +kernel

private theorem indexEq2694 : cutSame index2694 :=
  cutJoin [false,false] index2694 (by rfl) (by rfl) indexEq2695 indexEq2696

private theorem indexEq2692 : cutSame index2692 :=
  cutJoin [false,false] index2692 (by rfl) (by rfl) indexEq2693 indexEq2694

private theorem indexEq2690 : cutSame index2690 :=
  cutJoin [false,false] index2690 (by rfl) (by rfl) indexEq2691 indexEq2692

private theorem indexEq2688 : cutSame index2688 :=
  cutJoin [false,false,true,false,false] index2688 (by rfl) (by rfl) indexEq2689 indexEq2690

private theorem indexEq2686 : cutSame index2686 :=
  cutJoin [false,false] index2686 (by rfl) (by rfl) indexEq2687 indexEq2688

private theorem indexEq2684 : cutSame index2684 :=
  cutJoin [false] index2684 (by rfl) (by rfl) indexEq2685 indexEq2686

private theorem indexEq2682 : cutSame index2682 :=
  cutJoin [true] index2682 (by rfl) (by rfl) indexEq2683 indexEq2684

private theorem indexEq2680 : cutSame index2680 :=
  cutJoin [true] index2680 (by rfl) (by rfl) indexEq2681 indexEq2682

private theorem indexEq2678 : cutSame index2678 :=
  cutJoin [true] index2678 (by rfl) (by rfl) indexEq2679 indexEq2680

private theorem indexEq2675 : cutSame index2675 :=
  cutJoin [true] index2675 (by rfl) (by rfl) indexEq2677 indexEq2678

private theorem indexEq2676 : cutSame index2676 := by
  decide +kernel

private theorem indexEq2674 : cutSame index2674 :=
  cutJoin [false,false] index2674 (by rfl) (by rfl) indexEq2675 indexEq2676

private theorem indexEq2672 : cutSame index2672 :=
  cutJoin [false,false] index2672 (by rfl) (by rfl) indexEq2673 indexEq2674

private theorem indexEq2670 : cutSame index2670 :=
  cutJoin [false,false] index2670 (by rfl) (by rfl) indexEq2671 indexEq2672

private theorem indexEq2668 : cutSame index2668 :=
  cutJoin [false,false,true,false,false] index2668 (by rfl) (by rfl) indexEq2669 indexEq2670

private theorem indexEq2666 : cutSame index2666 :=
  cutJoin [false,false] index2666 (by rfl) (by rfl) indexEq2667 indexEq2668

private theorem indexEq2664 : cutSame index2664 :=
  cutJoin [false,false] index2664 (by rfl) (by rfl) indexEq2665 indexEq2666

private theorem indexEq2662 : cutSame index2662 :=
  cutJoin [false,false] index2662 (by rfl) (by rfl) indexEq2663 indexEq2664

private theorem indexEq2659 : cutSame index2659 :=
  cutJoin [false,true,false,false,true,false,false] index2659 (by rfl) (by rfl) indexEq2661 indexEq2662

private theorem indexEq2660 : cutSame index2660 := by
  decide +kernel

private theorem indexEq2657 : cutSame index2657 :=
  cutJoin [false,true,false,false,true,false,false] index2657 (by rfl) (by rfl) indexEq2659 indexEq2660

private def index2703 : Formula × Formula := cutLeft [false,false] index2658

private def index2704 : Formula × Formula := cutRight [false,false] index2658

private theorem indexEq2703 : cutSame index2703 := by
  decide +kernel

private def index2705 : Formula × Formula := cutLeft [false,false] index2704

private def index2706 : Formula × Formula := cutRight [false,false] index2704

private theorem indexEq2705 : cutSame index2705 := by
  decide +kernel

private def index2707 : Formula × Formula := cutLeft [false,false] index2706

private def index2708 : Formula × Formula := cutRight [false,false] index2706

private theorem indexEq2707 : cutSame index2707 := by
  decide +kernel

private def index2709 : Formula × Formula := cutLeft [false,false,true,false,false] index2708

private def index2710 : Formula × Formula := cutRight [false,false,true,false,false] index2708

private theorem indexEq2709 : cutSame index2709 := by
  decide +kernel

private def index2711 : Formula × Formula := cutLeft [false,false] index2710

private def index2712 : Formula × Formula := cutRight [false,false] index2710

private theorem indexEq2711 : cutSame index2711 := by
  decide +kernel

private def index2713 : Formula × Formula := cutLeft [false,false] index2712

private def index2714 : Formula × Formula := cutRight [false,false] index2712

private theorem indexEq2713 : cutSame index2713 := by
  decide +kernel

private def index2715 : Formula × Formula := cutLeft [false,false] index2714

private def index2716 : Formula × Formula := cutRight [false,false] index2714

private def index2717 : Formula × Formula := cutLeft [true] index2715

private def index2718 : Formula × Formula := cutRight [true] index2715

private theorem indexEq2717 : cutSame index2717 := by
  decide +kernel

private def index2719 : Formula × Formula := cutLeft [true] index2718

private def index2720 : Formula × Formula := cutRight [true] index2718

private theorem indexEq2719 : cutSame index2719 := by
  decide +kernel

private def index2721 : Formula × Formula := cutLeft [true] index2720

private def index2722 : Formula × Formula := cutRight [true] index2720

private theorem indexEq2721 : cutSame index2721 := by
  decide +kernel

private theorem indexEq2722 : cutSame index2722 := by
  decide +kernel

private theorem indexEq2720 : cutSame index2720 :=
  cutJoin [true] index2720 (by rfl) (by rfl) indexEq2721 indexEq2722

private theorem indexEq2718 : cutSame index2718 :=
  cutJoin [true] index2718 (by rfl) (by rfl) indexEq2719 indexEq2720

private theorem indexEq2715 : cutSame index2715 :=
  cutJoin [true] index2715 (by rfl) (by rfl) indexEq2717 indexEq2718

private theorem indexEq2716 : cutSame index2716 := by
  decide +kernel

private theorem indexEq2714 : cutSame index2714 :=
  cutJoin [false,false] index2714 (by rfl) (by rfl) indexEq2715 indexEq2716

private theorem indexEq2712 : cutSame index2712 :=
  cutJoin [false,false] index2712 (by rfl) (by rfl) indexEq2713 indexEq2714

private theorem indexEq2710 : cutSame index2710 :=
  cutJoin [false,false] index2710 (by rfl) (by rfl) indexEq2711 indexEq2712

private theorem indexEq2708 : cutSame index2708 :=
  cutJoin [false,false,true,false,false] index2708 (by rfl) (by rfl) indexEq2709 indexEq2710

private theorem indexEq2706 : cutSame index2706 :=
  cutJoin [false,false] index2706 (by rfl) (by rfl) indexEq2707 indexEq2708

private theorem indexEq2704 : cutSame index2704 :=
  cutJoin [false,false] index2704 (by rfl) (by rfl) indexEq2705 indexEq2706

private theorem indexEq2658 : cutSame index2658 :=
  cutJoin [false,false] index2658 (by rfl) (by rfl) indexEq2703 indexEq2704

private theorem indexEq2655 : cutSame index2655 :=
  cutJoin [false,true,false,false,true,false,false] index2655 (by rfl) (by rfl) indexEq2657 indexEq2658

private theorem indexEq2656 : cutSame index2656 := by
  decide +kernel

private theorem indexEq2654 : cutSame index2654 :=
  cutJoin [false,false] index2654 (by rfl) (by rfl) indexEq2655 indexEq2656

private theorem indexEq2651 : cutSame index2651 :=
  cutJoin [false,true,false,false,true,false,false] index2651 (by rfl) (by rfl) indexEq2653 indexEq2654

private def index2723 : Formula × Formula := cutLeft [false,false] index2652

private def index2724 : Formula × Formula := cutRight [false,false] index2652

private theorem indexEq2723 : cutSame index2723 := by
  decide +kernel

private def index2725 : Formula × Formula := cutLeft [false,false] index2724

private def index2726 : Formula × Formula := cutRight [false,false] index2724

private theorem indexEq2725 : cutSame index2725 := by
  decide +kernel

private def index2727 : Formula × Formula := cutLeft [false,false,true,false,false] index2726

private def index2728 : Formula × Formula := cutRight [false,false,true,false,false] index2726

private theorem indexEq2727 : cutSame index2727 := by
  decide +kernel

private def index2729 : Formula × Formula := cutLeft [false,false] index2728

private def index2730 : Formula × Formula := cutRight [false,false] index2728

private theorem indexEq2729 : cutSame index2729 := by
  decide +kernel

private def index2731 : Formula × Formula := cutLeft [false,false] index2730

private def index2732 : Formula × Formula := cutRight [false,false] index2730

private theorem indexEq2731 : cutSame index2731 := by
  decide +kernel

private def index2733 : Formula × Formula := cutLeft [false,false] index2732

private def index2734 : Formula × Formula := cutRight [false,false] index2732

private def index2735 : Formula × Formula := cutLeft [true] index2733

private def index2736 : Formula × Formula := cutRight [true] index2733

private theorem indexEq2735 : cutSame index2735 := by
  decide +kernel

private def index2737 : Formula × Formula := cutLeft [true] index2736

private def index2738 : Formula × Formula := cutRight [true] index2736

private theorem indexEq2737 : cutSame index2737 := by
  decide +kernel

private def index2739 : Formula × Formula := cutLeft [true] index2738

private def index2740 : Formula × Formula := cutRight [true] index2738

private theorem indexEq2739 : cutSame index2739 := by
  decide +kernel

private theorem indexEq2740 : cutSame index2740 := by
  decide +kernel

private theorem indexEq2738 : cutSame index2738 :=
  cutJoin [true] index2738 (by rfl) (by rfl) indexEq2739 indexEq2740

private theorem indexEq2736 : cutSame index2736 :=
  cutJoin [true] index2736 (by rfl) (by rfl) indexEq2737 indexEq2738

private theorem indexEq2733 : cutSame index2733 :=
  cutJoin [true] index2733 (by rfl) (by rfl) indexEq2735 indexEq2736

private theorem indexEq2734 : cutSame index2734 := by
  decide +kernel

private theorem indexEq2732 : cutSame index2732 :=
  cutJoin [false,false] index2732 (by rfl) (by rfl) indexEq2733 indexEq2734

private theorem indexEq2730 : cutSame index2730 :=
  cutJoin [false,false] index2730 (by rfl) (by rfl) indexEq2731 indexEq2732

private theorem indexEq2728 : cutSame index2728 :=
  cutJoin [false,false] index2728 (by rfl) (by rfl) indexEq2729 indexEq2730

private theorem indexEq2726 : cutSame index2726 :=
  cutJoin [false,false,true,false,false] index2726 (by rfl) (by rfl) indexEq2727 indexEq2728

private theorem indexEq2724 : cutSame index2724 :=
  cutJoin [false,false] index2724 (by rfl) (by rfl) indexEq2725 indexEq2726

private theorem indexEq2652 : cutSame index2652 :=
  cutJoin [false,false] index2652 (by rfl) (by rfl) indexEq2723 indexEq2724

private theorem indexEq2496 : cutSame index2496 :=
  cutJoin [false,false] index2496 (by rfl) (by rfl) indexEq2651 indexEq2652

private theorem indexEq2493 : cutSame index2493 :=
  cutJoin [false,true,false,false,true,false,false] index2493 (by rfl) (by rfl) indexEq2495 indexEq2496

private theorem indexEq2494 : cutSame index2494 := by
  decide +kernel

private theorem indexEq2492 : cutSame index2492 :=
  cutJoin [false,false] index2492 (by rfl) (by rfl) indexEq2493 indexEq2494

private theorem indexEq2489 : cutSame index2489 :=
  cutJoin [false,true,false,false,true,false,false] index2489 (by rfl) (by rfl) indexEq2491 indexEq2492

private theorem indexEq2490 : cutSame index2490 := by
  decide +kernel

private theorem indexEq2488 : cutSame index2488 :=
  cutJoin [false,false] index2488 (by rfl) (by rfl) indexEq2489 indexEq2490

private theorem indexEq2328 : cutSame index2328 :=
  cutJoin [false,false,true,false,false,true,false,false] index2328 (by rfl) (by rfl) indexEq2487 indexEq2488

private theorem indexEq2326 : cutSame index2326 :=
  cutJoin [false,false] index2326 (by rfl) (by rfl) indexEq2327 indexEq2328

private theorem indexEq2324 : cutSame index2324 :=
  cutJoin [false,false,true] index2324 (by rfl) (by rfl) indexEq2325 indexEq2326

private theorem indexEq2322 : cutSame index2322 :=
  cutJoin [false,false] index2322 (by rfl) (by rfl) indexEq2323 indexEq2324

private theorem indexEq2272 : cutSame index2272 :=
  cutJoin [false,false,true] index2272 (by rfl) (by rfl) indexEq2321 indexEq2322

private theorem indexEq2269 : cutSame index2269 :=
  cutJoin [false] index2269 (by rfl) (by rfl) indexEq2271 indexEq2272

private def index2741 : Formula × Formula := cutLeft [false,false] index2270

private def index2742 : Formula × Formula := cutRight [false,false] index2270

private def index2743 : Formula × Formula := cutLeft [false] index2741

private def index2744 : Formula × Formula := cutRight [false] index2741

private def index2745 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2743

private def index2746 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2743

private theorem indexEq2745 : cutSame index2745 := by
  decide +kernel

private def index2747 : Formula × Formula := cutLeft [false,false] index2746

private def index2748 : Formula × Formula := cutRight [false,false] index2746

private def index2749 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2747

private def index2750 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2747

private def index2751 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2749

private def index2752 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2749

private theorem indexEq2751 : cutSame index2751 := by
  decide +kernel

private def index2753 : Formula × Formula := cutLeft [false,false] index2752

private def index2754 : Formula × Formula := cutRight [false,false] index2752

private theorem indexEq2753 : cutSame index2753 := by
  decide +kernel

private def index2755 : Formula × Formula := cutLeft [false,false] index2754

private def index2756 : Formula × Formula := cutRight [false,false] index2754

private theorem indexEq2755 : cutSame index2755 := by
  decide +kernel

private def index2757 : Formula × Formula := cutLeft [false,false] index2756

private def index2758 : Formula × Formula := cutRight [false,false] index2756

private theorem indexEq2757 : cutSame index2757 := by
  decide +kernel

private def index2759 : Formula × Formula := cutLeft [false,false,true,false,false] index2758

private def index2760 : Formula × Formula := cutRight [false,false,true,false,false] index2758

private theorem indexEq2759 : cutSame index2759 := by
  decide +kernel

private def index2761 : Formula × Formula := cutLeft [false,false] index2760

private def index2762 : Formula × Formula := cutRight [false,false] index2760

private theorem indexEq2761 : cutSame index2761 := by
  decide +kernel

private def index2763 : Formula × Formula := cutLeft [false,false] index2762

private def index2764 : Formula × Formula := cutRight [false,false] index2762

private theorem indexEq2763 : cutSame index2763 := by
  decide +kernel

private def index2765 : Formula × Formula := cutLeft [false,false] index2764

private def index2766 : Formula × Formula := cutRight [false,false] index2764

private def index2767 : Formula × Formula := cutLeft [true] index2765

private def index2768 : Formula × Formula := cutRight [true] index2765

private theorem indexEq2767 : cutSame index2767 := by
  decide +kernel

private def index2769 : Formula × Formula := cutLeft [true] index2768

private def index2770 : Formula × Formula := cutRight [true] index2768

private theorem indexEq2769 : cutSame index2769 := by
  decide +kernel

private def index2771 : Formula × Formula := cutLeft [true] index2770

private def index2772 : Formula × Formula := cutRight [true] index2770

private theorem indexEq2771 : cutSame index2771 := by
  decide +kernel

private def index2773 : Formula × Formula := cutLeft [true] index2772

private def index2774 : Formula × Formula := cutRight [true] index2772

private theorem indexEq2773 : cutSame index2773 := by
  decide +kernel

private def index2775 : Formula × Formula := cutLeft [false] index2774

private def index2776 : Formula × Formula := cutRight [false] index2774

private theorem indexEq2775 : cutSame index2775 := by
  decide +kernel

private def index2777 : Formula × Formula := cutLeft [false,false] index2776

private def index2778 : Formula × Formula := cutRight [false,false] index2776

private theorem indexEq2777 : cutSame index2777 := by
  decide +kernel

private def index2779 : Formula × Formula := cutLeft [false,false,true,false,false] index2778

private def index2780 : Formula × Formula := cutRight [false,false,true,false,false] index2778

private theorem indexEq2779 : cutSame index2779 := by
  decide +kernel

private def index2781 : Formula × Formula := cutLeft [false,false] index2780

private def index2782 : Formula × Formula := cutRight [false,false] index2780

private theorem indexEq2781 : cutSame index2781 := by
  decide +kernel

private def index2783 : Formula × Formula := cutLeft [false,false] index2782

private def index2784 : Formula × Formula := cutRight [false,false] index2782

private theorem indexEq2783 : cutSame index2783 := by
  decide +kernel

private def index2785 : Formula × Formula := cutLeft [false,false] index2784

private def index2786 : Formula × Formula := cutRight [false,false] index2784

private def index2787 : Formula × Formula := cutLeft [true] index2785

private def index2788 : Formula × Formula := cutRight [true] index2785

private theorem indexEq2787 : cutSame index2787 := by
  decide +kernel

private def index2789 : Formula × Formula := cutLeft [true] index2788

private def index2790 : Formula × Formula := cutRight [true] index2788

private theorem indexEq2789 : cutSame index2789 := by
  decide +kernel

private def index2791 : Formula × Formula := cutLeft [true] index2790

private def index2792 : Formula × Formula := cutRight [true] index2790

private theorem indexEq2791 : cutSame index2791 := by
  decide +kernel

private theorem indexEq2792 : cutSame index2792 := by
  decide +kernel

private theorem indexEq2790 : cutSame index2790 :=
  cutJoin [true] index2790 (by rfl) (by rfl) indexEq2791 indexEq2792

private theorem indexEq2788 : cutSame index2788 :=
  cutJoin [true] index2788 (by rfl) (by rfl) indexEq2789 indexEq2790

private theorem indexEq2785 : cutSame index2785 :=
  cutJoin [true] index2785 (by rfl) (by rfl) indexEq2787 indexEq2788

private theorem indexEq2786 : cutSame index2786 := by
  decide +kernel

private theorem indexEq2784 : cutSame index2784 :=
  cutJoin [false,false] index2784 (by rfl) (by rfl) indexEq2785 indexEq2786

private theorem indexEq2782 : cutSame index2782 :=
  cutJoin [false,false] index2782 (by rfl) (by rfl) indexEq2783 indexEq2784

private theorem indexEq2780 : cutSame index2780 :=
  cutJoin [false,false] index2780 (by rfl) (by rfl) indexEq2781 indexEq2782

private theorem indexEq2778 : cutSame index2778 :=
  cutJoin [false,false,true,false,false] index2778 (by rfl) (by rfl) indexEq2779 indexEq2780

private theorem indexEq2776 : cutSame index2776 :=
  cutJoin [false,false] index2776 (by rfl) (by rfl) indexEq2777 indexEq2778

private theorem indexEq2774 : cutSame index2774 :=
  cutJoin [false] index2774 (by rfl) (by rfl) indexEq2775 indexEq2776

private theorem indexEq2772 : cutSame index2772 :=
  cutJoin [true] index2772 (by rfl) (by rfl) indexEq2773 indexEq2774

private theorem indexEq2770 : cutSame index2770 :=
  cutJoin [true] index2770 (by rfl) (by rfl) indexEq2771 indexEq2772

private theorem indexEq2768 : cutSame index2768 :=
  cutJoin [true] index2768 (by rfl) (by rfl) indexEq2769 indexEq2770

private theorem indexEq2765 : cutSame index2765 :=
  cutJoin [true] index2765 (by rfl) (by rfl) indexEq2767 indexEq2768

private theorem indexEq2766 : cutSame index2766 := by
  decide +kernel

private theorem indexEq2764 : cutSame index2764 :=
  cutJoin [false,false] index2764 (by rfl) (by rfl) indexEq2765 indexEq2766

private theorem indexEq2762 : cutSame index2762 :=
  cutJoin [false,false] index2762 (by rfl) (by rfl) indexEq2763 indexEq2764

private theorem indexEq2760 : cutSame index2760 :=
  cutJoin [false,false] index2760 (by rfl) (by rfl) indexEq2761 indexEq2762

private theorem indexEq2758 : cutSame index2758 :=
  cutJoin [false,false,true,false,false] index2758 (by rfl) (by rfl) indexEq2759 indexEq2760

private theorem indexEq2756 : cutSame index2756 :=
  cutJoin [false,false] index2756 (by rfl) (by rfl) indexEq2757 indexEq2758

private theorem indexEq2754 : cutSame index2754 :=
  cutJoin [false,false] index2754 (by rfl) (by rfl) indexEq2755 indexEq2756

private theorem indexEq2752 : cutSame index2752 :=
  cutJoin [false,false] index2752 (by rfl) (by rfl) indexEq2753 indexEq2754

private theorem indexEq2749 : cutSame index2749 :=
  cutJoin [false,true,false,false,true,false,false] index2749 (by rfl) (by rfl) indexEq2751 indexEq2752

private theorem indexEq2750 : cutSame index2750 := by
  decide +kernel

private theorem indexEq2747 : cutSame index2747 :=
  cutJoin [false,true,false,false,true,false,false] index2747 (by rfl) (by rfl) indexEq2749 indexEq2750

private theorem indexEq2748 : cutSame index2748 := by
  decide +kernel

private theorem indexEq2746 : cutSame index2746 :=
  cutJoin [false,false] index2746 (by rfl) (by rfl) indexEq2747 indexEq2748

private theorem indexEq2743 : cutSame index2743 :=
  cutJoin [false,true,false,false,true,false,false] index2743 (by rfl) (by rfl) indexEq2745 indexEq2746

private def index2793 : Formula × Formula := cutLeft [false,false,true] index2744

private def index2794 : Formula × Formula := cutRight [false,false,true] index2744

private theorem indexEq2793 : cutSame index2793 := by
  decide +kernel

private def index2795 : Formula × Formula := cutLeft [false,false] index2794

private def index2796 : Formula × Formula := cutRight [false,false] index2794

private theorem indexEq2795 : cutSame index2795 := by
  decide +kernel

private def index2797 : Formula × Formula := cutLeft [false,false,true] index2796

private def index2798 : Formula × Formula := cutRight [false,false,true] index2796

private theorem indexEq2797 : cutSame index2797 := by
  decide +kernel

private def index2799 : Formula × Formula := cutLeft [false,false] index2798

private def index2800 : Formula × Formula := cutRight [false,false] index2798

private def index2801 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2799

private def index2802 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2799

private theorem indexEq2801 : cutSame index2801 := by
  decide +kernel

private def index2803 : Formula × Formula := cutLeft [false,false] index2802

private def index2804 : Formula × Formula := cutRight [false,false] index2802

private def index2805 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2803

private def index2806 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2803

private def index2807 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2805

private def index2808 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2805

private def index2809 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2807

private def index2810 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2807

private theorem indexEq2809 : cutSame index2809 := by
  decide +kernel

private def index2811 : Formula × Formula := cutLeft [false,false] index2810

private def index2812 : Formula × Formula := cutRight [false,false] index2810

private theorem indexEq2811 : cutSame index2811 := by
  decide +kernel

private def index2813 : Formula × Formula := cutLeft [false,false] index2812

private def index2814 : Formula × Formula := cutRight [false,false] index2812

private theorem indexEq2813 : cutSame index2813 := by
  decide +kernel

private def index2815 : Formula × Formula := cutLeft [false,false] index2814

private def index2816 : Formula × Formula := cutRight [false,false] index2814

private theorem indexEq2815 : cutSame index2815 := by
  decide +kernel

private def index2817 : Formula × Formula := cutLeft [false,false,true,false,false] index2816

private def index2818 : Formula × Formula := cutRight [false,false,true,false,false] index2816

private theorem indexEq2817 : cutSame index2817 := by
  decide +kernel

private def index2819 : Formula × Formula := cutLeft [false,false] index2818

private def index2820 : Formula × Formula := cutRight [false,false] index2818

private theorem indexEq2819 : cutSame index2819 := by
  decide +kernel

private def index2821 : Formula × Formula := cutLeft [false,false] index2820

private def index2822 : Formula × Formula := cutRight [false,false] index2820

private theorem indexEq2821 : cutSame index2821 := by
  decide +kernel

private def index2823 : Formula × Formula := cutLeft [false,false] index2822

private def index2824 : Formula × Formula := cutRight [false,false] index2822

private def index2825 : Formula × Formula := cutLeft [true] index2823

private def index2826 : Formula × Formula := cutRight [true] index2823

private theorem indexEq2825 : cutSame index2825 := by
  decide +kernel

private def index2827 : Formula × Formula := cutLeft [true] index2826

private def index2828 : Formula × Formula := cutRight [true] index2826

private theorem indexEq2827 : cutSame index2827 := by
  decide +kernel

private def index2829 : Formula × Formula := cutLeft [true] index2828

private def index2830 : Formula × Formula := cutRight [true] index2828

private theorem indexEq2829 : cutSame index2829 := by
  decide +kernel

private def index2831 : Formula × Formula := cutLeft [true] index2830

private def index2832 : Formula × Formula := cutRight [true] index2830

private theorem indexEq2831 : cutSame index2831 := by
  decide +kernel

private def index2833 : Formula × Formula := cutLeft [false] index2832

private def index2834 : Formula × Formula := cutRight [false] index2832

private theorem indexEq2833 : cutSame index2833 := by
  decide +kernel

private def index2835 : Formula × Formula := cutLeft [false,false] index2834

private def index2836 : Formula × Formula := cutRight [false,false] index2834

private theorem indexEq2835 : cutSame index2835 := by
  decide +kernel

private def index2837 : Formula × Formula := cutLeft [false,false,true,false,false] index2836

private def index2838 : Formula × Formula := cutRight [false,false,true,false,false] index2836

private theorem indexEq2837 : cutSame index2837 := by
  decide +kernel

private def index2839 : Formula × Formula := cutLeft [false,false] index2838

private def index2840 : Formula × Formula := cutRight [false,false] index2838

private theorem indexEq2839 : cutSame index2839 := by
  decide +kernel

private def index2841 : Formula × Formula := cutLeft [false,false] index2840

private def index2842 : Formula × Formula := cutRight [false,false] index2840

private theorem indexEq2841 : cutSame index2841 := by
  decide +kernel

private def index2843 : Formula × Formula := cutLeft [false,false] index2842

private def index2844 : Formula × Formula := cutRight [false,false] index2842

private def index2845 : Formula × Formula := cutLeft [true] index2843

private def index2846 : Formula × Formula := cutRight [true] index2843

private theorem indexEq2845 : cutSame index2845 := by
  decide +kernel

private def index2847 : Formula × Formula := cutLeft [true] index2846

private def index2848 : Formula × Formula := cutRight [true] index2846

private theorem indexEq2847 : cutSame index2847 := by
  decide +kernel

private def index2849 : Formula × Formula := cutLeft [true] index2848

private def index2850 : Formula × Formula := cutRight [true] index2848

private theorem indexEq2849 : cutSame index2849 := by
  decide +kernel

private theorem indexEq2850 : cutSame index2850 := by
  decide +kernel

private theorem indexEq2848 : cutSame index2848 :=
  cutJoin [true] index2848 (by rfl) (by rfl) indexEq2849 indexEq2850

private theorem indexEq2846 : cutSame index2846 :=
  cutJoin [true] index2846 (by rfl) (by rfl) indexEq2847 indexEq2848

private theorem indexEq2843 : cutSame index2843 :=
  cutJoin [true] index2843 (by rfl) (by rfl) indexEq2845 indexEq2846

private theorem indexEq2844 : cutSame index2844 := by
  decide +kernel

private theorem indexEq2842 : cutSame index2842 :=
  cutJoin [false,false] index2842 (by rfl) (by rfl) indexEq2843 indexEq2844

private theorem indexEq2840 : cutSame index2840 :=
  cutJoin [false,false] index2840 (by rfl) (by rfl) indexEq2841 indexEq2842

private theorem indexEq2838 : cutSame index2838 :=
  cutJoin [false,false] index2838 (by rfl) (by rfl) indexEq2839 indexEq2840

private theorem indexEq2836 : cutSame index2836 :=
  cutJoin [false,false,true,false,false] index2836 (by rfl) (by rfl) indexEq2837 indexEq2838

private theorem indexEq2834 : cutSame index2834 :=
  cutJoin [false,false] index2834 (by rfl) (by rfl) indexEq2835 indexEq2836

private theorem indexEq2832 : cutSame index2832 :=
  cutJoin [false] index2832 (by rfl) (by rfl) indexEq2833 indexEq2834

private theorem indexEq2830 : cutSame index2830 :=
  cutJoin [true] index2830 (by rfl) (by rfl) indexEq2831 indexEq2832

private theorem indexEq2828 : cutSame index2828 :=
  cutJoin [true] index2828 (by rfl) (by rfl) indexEq2829 indexEq2830

private theorem indexEq2826 : cutSame index2826 :=
  cutJoin [true] index2826 (by rfl) (by rfl) indexEq2827 indexEq2828

private theorem indexEq2823 : cutSame index2823 :=
  cutJoin [true] index2823 (by rfl) (by rfl) indexEq2825 indexEq2826

private theorem indexEq2824 : cutSame index2824 := by
  decide +kernel

private theorem indexEq2822 : cutSame index2822 :=
  cutJoin [false,false] index2822 (by rfl) (by rfl) indexEq2823 indexEq2824

private theorem indexEq2820 : cutSame index2820 :=
  cutJoin [false,false] index2820 (by rfl) (by rfl) indexEq2821 indexEq2822

private theorem indexEq2818 : cutSame index2818 :=
  cutJoin [false,false] index2818 (by rfl) (by rfl) indexEq2819 indexEq2820

private theorem indexEq2816 : cutSame index2816 :=
  cutJoin [false,false,true,false,false] index2816 (by rfl) (by rfl) indexEq2817 indexEq2818

private theorem indexEq2814 : cutSame index2814 :=
  cutJoin [false,false] index2814 (by rfl) (by rfl) indexEq2815 indexEq2816

private theorem indexEq2812 : cutSame index2812 :=
  cutJoin [false,false] index2812 (by rfl) (by rfl) indexEq2813 indexEq2814

private theorem indexEq2810 : cutSame index2810 :=
  cutJoin [false,false] index2810 (by rfl) (by rfl) indexEq2811 indexEq2812

private theorem indexEq2807 : cutSame index2807 :=
  cutJoin [false,true,false,false,true,false,false] index2807 (by rfl) (by rfl) indexEq2809 indexEq2810

private theorem indexEq2808 : cutSame index2808 := by
  decide +kernel

private theorem indexEq2805 : cutSame index2805 :=
  cutJoin [false,true,false,false,true,false,false] index2805 (by rfl) (by rfl) indexEq2807 indexEq2808

private def index2851 : Formula × Formula := cutLeft [false,false] index2806

private def index2852 : Formula × Formula := cutRight [false,false] index2806

private def index2853 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2851

private def index2854 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2851

private theorem indexEq2853 : cutSame index2853 := by
  decide +kernel

private def index2855 : Formula × Formula := cutLeft [false,false] index2854

private def index2856 : Formula × Formula := cutRight [false,false] index2854

private def index2857 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2855

private def index2858 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2855

private def index2859 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2857

private def index2860 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2857

private theorem indexEq2859 : cutSame index2859 := by
  decide +kernel

private def index2861 : Formula × Formula := cutLeft [false,false] index2860

private def index2862 : Formula × Formula := cutRight [false,false] index2860

private theorem indexEq2861 : cutSame index2861 := by
  decide +kernel

private def index2863 : Formula × Formula := cutLeft [false,false] index2862

private def index2864 : Formula × Formula := cutRight [false,false] index2862

private theorem indexEq2863 : cutSame index2863 := by
  decide +kernel

private def index2865 : Formula × Formula := cutLeft [false,false] index2864

private def index2866 : Formula × Formula := cutRight [false,false] index2864

private theorem indexEq2865 : cutSame index2865 := by
  decide +kernel

private def index2867 : Formula × Formula := cutLeft [false,false,true,false,false] index2866

private def index2868 : Formula × Formula := cutRight [false,false,true,false,false] index2866

private theorem indexEq2867 : cutSame index2867 := by
  decide +kernel

private def index2869 : Formula × Formula := cutLeft [false,false] index2868

private def index2870 : Formula × Formula := cutRight [false,false] index2868

private theorem indexEq2869 : cutSame index2869 := by
  decide +kernel

private def index2871 : Formula × Formula := cutLeft [false,false] index2870

private def index2872 : Formula × Formula := cutRight [false,false] index2870

private theorem indexEq2871 : cutSame index2871 := by
  decide +kernel

private def index2873 : Formula × Formula := cutLeft [false,false] index2872

private def index2874 : Formula × Formula := cutRight [false,false] index2872

private def index2875 : Formula × Formula := cutLeft [true] index2873

private def index2876 : Formula × Formula := cutRight [true] index2873

private theorem indexEq2875 : cutSame index2875 := by
  decide +kernel

private def index2877 : Formula × Formula := cutLeft [true] index2876

private def index2878 : Formula × Formula := cutRight [true] index2876

private theorem indexEq2877 : cutSame index2877 := by
  decide +kernel

private def index2879 : Formula × Formula := cutLeft [true] index2878

private def index2880 : Formula × Formula := cutRight [true] index2878

private theorem indexEq2879 : cutSame index2879 := by
  decide +kernel

private def index2881 : Formula × Formula := cutLeft [true] index2880

private def index2882 : Formula × Formula := cutRight [true] index2880

private theorem indexEq2881 : cutSame index2881 := by
  decide +kernel

private def index2883 : Formula × Formula := cutLeft [false] index2882

private def index2884 : Formula × Formula := cutRight [false] index2882

private theorem indexEq2883 : cutSame index2883 := by
  decide +kernel

private def index2885 : Formula × Formula := cutLeft [false,false] index2884

private def index2886 : Formula × Formula := cutRight [false,false] index2884

private theorem indexEq2885 : cutSame index2885 := by
  decide +kernel

private def index2887 : Formula × Formula := cutLeft [false,false,true,false,false] index2886

private def index2888 : Formula × Formula := cutRight [false,false,true,false,false] index2886

private theorem indexEq2887 : cutSame index2887 := by
  decide +kernel

private def index2889 : Formula × Formula := cutLeft [false,false] index2888

private def index2890 : Formula × Formula := cutRight [false,false] index2888

private theorem indexEq2889 : cutSame index2889 := by
  decide +kernel

private def index2891 : Formula × Formula := cutLeft [false,false] index2890

private def index2892 : Formula × Formula := cutRight [false,false] index2890

private theorem indexEq2891 : cutSame index2891 := by
  decide +kernel

private def index2893 : Formula × Formula := cutLeft [false,false] index2892

private def index2894 : Formula × Formula := cutRight [false,false] index2892

private def index2895 : Formula × Formula := cutLeft [true] index2893

private def index2896 : Formula × Formula := cutRight [true] index2893

private theorem indexEq2895 : cutSame index2895 := by
  decide +kernel

private def index2897 : Formula × Formula := cutLeft [true] index2896

private def index2898 : Formula × Formula := cutRight [true] index2896

private theorem indexEq2897 : cutSame index2897 := by
  decide +kernel

private def index2899 : Formula × Formula := cutLeft [true] index2898

private def index2900 : Formula × Formula := cutRight [true] index2898

private theorem indexEq2899 : cutSame index2899 := by
  decide +kernel

private theorem indexEq2900 : cutSame index2900 := by
  decide +kernel

private theorem indexEq2898 : cutSame index2898 :=
  cutJoin [true] index2898 (by rfl) (by rfl) indexEq2899 indexEq2900

private theorem indexEq2896 : cutSame index2896 :=
  cutJoin [true] index2896 (by rfl) (by rfl) indexEq2897 indexEq2898

private theorem indexEq2893 : cutSame index2893 :=
  cutJoin [true] index2893 (by rfl) (by rfl) indexEq2895 indexEq2896

private theorem indexEq2894 : cutSame index2894 := by
  decide +kernel

private theorem indexEq2892 : cutSame index2892 :=
  cutJoin [false,false] index2892 (by rfl) (by rfl) indexEq2893 indexEq2894

private theorem indexEq2890 : cutSame index2890 :=
  cutJoin [false,false] index2890 (by rfl) (by rfl) indexEq2891 indexEq2892

private theorem indexEq2888 : cutSame index2888 :=
  cutJoin [false,false] index2888 (by rfl) (by rfl) indexEq2889 indexEq2890

private theorem indexEq2886 : cutSame index2886 :=
  cutJoin [false,false,true,false,false] index2886 (by rfl) (by rfl) indexEq2887 indexEq2888

private theorem indexEq2884 : cutSame index2884 :=
  cutJoin [false,false] index2884 (by rfl) (by rfl) indexEq2885 indexEq2886

private theorem indexEq2882 : cutSame index2882 :=
  cutJoin [false] index2882 (by rfl) (by rfl) indexEq2883 indexEq2884

private theorem indexEq2880 : cutSame index2880 :=
  cutJoin [true] index2880 (by rfl) (by rfl) indexEq2881 indexEq2882

private theorem indexEq2878 : cutSame index2878 :=
  cutJoin [true] index2878 (by rfl) (by rfl) indexEq2879 indexEq2880

private theorem indexEq2876 : cutSame index2876 :=
  cutJoin [true] index2876 (by rfl) (by rfl) indexEq2877 indexEq2878

private theorem indexEq2873 : cutSame index2873 :=
  cutJoin [true] index2873 (by rfl) (by rfl) indexEq2875 indexEq2876

private theorem indexEq2874 : cutSame index2874 := by
  decide +kernel

private theorem indexEq2872 : cutSame index2872 :=
  cutJoin [false,false] index2872 (by rfl) (by rfl) indexEq2873 indexEq2874

private theorem indexEq2870 : cutSame index2870 :=
  cutJoin [false,false] index2870 (by rfl) (by rfl) indexEq2871 indexEq2872

private theorem indexEq2868 : cutSame index2868 :=
  cutJoin [false,false] index2868 (by rfl) (by rfl) indexEq2869 indexEq2870

private theorem indexEq2866 : cutSame index2866 :=
  cutJoin [false,false,true,false,false] index2866 (by rfl) (by rfl) indexEq2867 indexEq2868

private theorem indexEq2864 : cutSame index2864 :=
  cutJoin [false,false] index2864 (by rfl) (by rfl) indexEq2865 indexEq2866

private theorem indexEq2862 : cutSame index2862 :=
  cutJoin [false,false] index2862 (by rfl) (by rfl) indexEq2863 indexEq2864

private theorem indexEq2860 : cutSame index2860 :=
  cutJoin [false,false] index2860 (by rfl) (by rfl) indexEq2861 indexEq2862

private theorem indexEq2857 : cutSame index2857 :=
  cutJoin [false,true,false,false,true,false,false] index2857 (by rfl) (by rfl) indexEq2859 indexEq2860

private def index2901 : Formula × Formula := cutLeft [false,false] index2858

private def index2902 : Formula × Formula := cutRight [false,false] index2858

private theorem indexEq2901 : cutSame index2901 := by
  decide +kernel

private def index2903 : Formula × Formula := cutLeft [false,false] index2902

private def index2904 : Formula × Formula := cutRight [false,false] index2902

private theorem indexEq2903 : cutSame index2903 := by
  decide +kernel

private def index2905 : Formula × Formula := cutLeft [false,false] index2904

private def index2906 : Formula × Formula := cutRight [false,false] index2904

private theorem indexEq2905 : cutSame index2905 := by
  decide +kernel

private def index2907 : Formula × Formula := cutLeft [false,false,true,false,false] index2906

private def index2908 : Formula × Formula := cutRight [false,false,true,false,false] index2906

private theorem indexEq2907 : cutSame index2907 := by
  decide +kernel

private def index2909 : Formula × Formula := cutLeft [false,false] index2908

private def index2910 : Formula × Formula := cutRight [false,false] index2908

private theorem indexEq2909 : cutSame index2909 := by
  decide +kernel

private def index2911 : Formula × Formula := cutLeft [false,false] index2910

private def index2912 : Formula × Formula := cutRight [false,false] index2910

private theorem indexEq2911 : cutSame index2911 := by
  decide +kernel

private def index2913 : Formula × Formula := cutLeft [false,false] index2912

private def index2914 : Formula × Formula := cutRight [false,false] index2912

private def index2915 : Formula × Formula := cutLeft [true] index2913

private def index2916 : Formula × Formula := cutRight [true] index2913

private theorem indexEq2915 : cutSame index2915 := by
  decide +kernel

private def index2917 : Formula × Formula := cutLeft [true] index2916

private def index2918 : Formula × Formula := cutRight [true] index2916

private theorem indexEq2917 : cutSame index2917 := by
  decide +kernel

private def index2919 : Formula × Formula := cutLeft [true] index2918

private def index2920 : Formula × Formula := cutRight [true] index2918

private theorem indexEq2919 : cutSame index2919 := by
  decide +kernel

private theorem indexEq2920 : cutSame index2920 := by
  decide +kernel

private theorem indexEq2918 : cutSame index2918 :=
  cutJoin [true] index2918 (by rfl) (by rfl) indexEq2919 indexEq2920

private theorem indexEq2916 : cutSame index2916 :=
  cutJoin [true] index2916 (by rfl) (by rfl) indexEq2917 indexEq2918

private theorem indexEq2913 : cutSame index2913 :=
  cutJoin [true] index2913 (by rfl) (by rfl) indexEq2915 indexEq2916

private theorem indexEq2914 : cutSame index2914 := by
  decide +kernel

private theorem indexEq2912 : cutSame index2912 :=
  cutJoin [false,false] index2912 (by rfl) (by rfl) indexEq2913 indexEq2914

private theorem indexEq2910 : cutSame index2910 :=
  cutJoin [false,false] index2910 (by rfl) (by rfl) indexEq2911 indexEq2912

private theorem indexEq2908 : cutSame index2908 :=
  cutJoin [false,false] index2908 (by rfl) (by rfl) indexEq2909 indexEq2910

private theorem indexEq2906 : cutSame index2906 :=
  cutJoin [false,false,true,false,false] index2906 (by rfl) (by rfl) indexEq2907 indexEq2908

private theorem indexEq2904 : cutSame index2904 :=
  cutJoin [false,false] index2904 (by rfl) (by rfl) indexEq2905 indexEq2906

private theorem indexEq2902 : cutSame index2902 :=
  cutJoin [false,false] index2902 (by rfl) (by rfl) indexEq2903 indexEq2904

private theorem indexEq2858 : cutSame index2858 :=
  cutJoin [false,false] index2858 (by rfl) (by rfl) indexEq2901 indexEq2902

private theorem indexEq2855 : cutSame index2855 :=
  cutJoin [false,true,false,false,true,false,false] index2855 (by rfl) (by rfl) indexEq2857 indexEq2858

private theorem indexEq2856 : cutSame index2856 := by
  decide +kernel

private theorem indexEq2854 : cutSame index2854 :=
  cutJoin [false,false] index2854 (by rfl) (by rfl) indexEq2855 indexEq2856

private theorem indexEq2851 : cutSame index2851 :=
  cutJoin [false,true,false,false,true,false,false] index2851 (by rfl) (by rfl) indexEq2853 indexEq2854

private def index2921 : Formula × Formula := cutLeft [false,false] index2852

private def index2922 : Formula × Formula := cutRight [false,false] index2852

private theorem indexEq2921 : cutSame index2921 := by
  decide +kernel

private def index2923 : Formula × Formula := cutLeft [false,false] index2922

private def index2924 : Formula × Formula := cutRight [false,false] index2922

private theorem indexEq2923 : cutSame index2923 := by
  decide +kernel

private def index2925 : Formula × Formula := cutLeft [false,false,true,false,false] index2924

private def index2926 : Formula × Formula := cutRight [false,false,true,false,false] index2924

private theorem indexEq2925 : cutSame index2925 := by
  decide +kernel

private def index2927 : Formula × Formula := cutLeft [false,false] index2926

private def index2928 : Formula × Formula := cutRight [false,false] index2926

private theorem indexEq2927 : cutSame index2927 := by
  decide +kernel

private def index2929 : Formula × Formula := cutLeft [false,false] index2928

private def index2930 : Formula × Formula := cutRight [false,false] index2928

private theorem indexEq2929 : cutSame index2929 := by
  decide +kernel

private def index2931 : Formula × Formula := cutLeft [false,false] index2930

private def index2932 : Formula × Formula := cutRight [false,false] index2930

private def index2933 : Formula × Formula := cutLeft [true] index2931

private def index2934 : Formula × Formula := cutRight [true] index2931

private theorem indexEq2933 : cutSame index2933 := by
  decide +kernel

private def index2935 : Formula × Formula := cutLeft [true] index2934

private def index2936 : Formula × Formula := cutRight [true] index2934

private theorem indexEq2935 : cutSame index2935 := by
  decide +kernel

private def index2937 : Formula × Formula := cutLeft [true] index2936

private def index2938 : Formula × Formula := cutRight [true] index2936

private theorem indexEq2937 : cutSame index2937 := by
  decide +kernel

private def index2939 : Formula × Formula := cutLeft [true] index2938

private def index2940 : Formula × Formula := cutRight [true] index2938

private theorem indexEq2939 : cutSame index2939 := by
  decide +kernel

private def index2941 : Formula × Formula := cutLeft [false] index2940

private def index2942 : Formula × Formula := cutRight [false] index2940

private theorem indexEq2941 : cutSame index2941 := by
  decide +kernel

private def index2943 : Formula × Formula := cutLeft [false,false] index2942

private def index2944 : Formula × Formula := cutRight [false,false] index2942

private theorem indexEq2943 : cutSame index2943 := by
  decide +kernel

private def index2945 : Formula × Formula := cutLeft [false,false,true,false,false] index2944

private def index2946 : Formula × Formula := cutRight [false,false,true,false,false] index2944

private theorem indexEq2945 : cutSame index2945 := by
  decide +kernel

private def index2947 : Formula × Formula := cutLeft [false,false] index2946

private def index2948 : Formula × Formula := cutRight [false,false] index2946

private theorem indexEq2947 : cutSame index2947 := by
  decide +kernel

private def index2949 : Formula × Formula := cutLeft [false,false] index2948

private def index2950 : Formula × Formula := cutRight [false,false] index2948

private theorem indexEq2949 : cutSame index2949 := by
  decide +kernel

private def index2951 : Formula × Formula := cutLeft [false,false] index2950

private def index2952 : Formula × Formula := cutRight [false,false] index2950

private def index2953 : Formula × Formula := cutLeft [true] index2951

private def index2954 : Formula × Formula := cutRight [true] index2951

private theorem indexEq2953 : cutSame index2953 := by
  decide +kernel

private def index2955 : Formula × Formula := cutLeft [true] index2954

private def index2956 : Formula × Formula := cutRight [true] index2954

private theorem indexEq2955 : cutSame index2955 := by
  decide +kernel

private def index2957 : Formula × Formula := cutLeft [true] index2956

private def index2958 : Formula × Formula := cutRight [true] index2956

private theorem indexEq2957 : cutSame index2957 := by
  decide +kernel

private theorem indexEq2958 : cutSame index2958 := by
  decide +kernel

private theorem indexEq2956 : cutSame index2956 :=
  cutJoin [true] index2956 (by rfl) (by rfl) indexEq2957 indexEq2958

private theorem indexEq2954 : cutSame index2954 :=
  cutJoin [true] index2954 (by rfl) (by rfl) indexEq2955 indexEq2956

private theorem indexEq2951 : cutSame index2951 :=
  cutJoin [true] index2951 (by rfl) (by rfl) indexEq2953 indexEq2954

private theorem indexEq2952 : cutSame index2952 := by
  decide +kernel

private theorem indexEq2950 : cutSame index2950 :=
  cutJoin [false,false] index2950 (by rfl) (by rfl) indexEq2951 indexEq2952

private theorem indexEq2948 : cutSame index2948 :=
  cutJoin [false,false] index2948 (by rfl) (by rfl) indexEq2949 indexEq2950

private theorem indexEq2946 : cutSame index2946 :=
  cutJoin [false,false] index2946 (by rfl) (by rfl) indexEq2947 indexEq2948

private theorem indexEq2944 : cutSame index2944 :=
  cutJoin [false,false,true,false,false] index2944 (by rfl) (by rfl) indexEq2945 indexEq2946

private theorem indexEq2942 : cutSame index2942 :=
  cutJoin [false,false] index2942 (by rfl) (by rfl) indexEq2943 indexEq2944

private theorem indexEq2940 : cutSame index2940 :=
  cutJoin [false] index2940 (by rfl) (by rfl) indexEq2941 indexEq2942

private theorem indexEq2938 : cutSame index2938 :=
  cutJoin [true] index2938 (by rfl) (by rfl) indexEq2939 indexEq2940

private theorem indexEq2936 : cutSame index2936 :=
  cutJoin [true] index2936 (by rfl) (by rfl) indexEq2937 indexEq2938

private theorem indexEq2934 : cutSame index2934 :=
  cutJoin [true] index2934 (by rfl) (by rfl) indexEq2935 indexEq2936

private theorem indexEq2931 : cutSame index2931 :=
  cutJoin [true] index2931 (by rfl) (by rfl) indexEq2933 indexEq2934

private theorem indexEq2932 : cutSame index2932 := by
  decide +kernel

private theorem indexEq2930 : cutSame index2930 :=
  cutJoin [false,false] index2930 (by rfl) (by rfl) indexEq2931 indexEq2932

private theorem indexEq2928 : cutSame index2928 :=
  cutJoin [false,false] index2928 (by rfl) (by rfl) indexEq2929 indexEq2930

private theorem indexEq2926 : cutSame index2926 :=
  cutJoin [false,false] index2926 (by rfl) (by rfl) indexEq2927 indexEq2928

private theorem indexEq2924 : cutSame index2924 :=
  cutJoin [false,false,true,false,false] index2924 (by rfl) (by rfl) indexEq2925 indexEq2926

private theorem indexEq2922 : cutSame index2922 :=
  cutJoin [false,false] index2922 (by rfl) (by rfl) indexEq2923 indexEq2924

private theorem indexEq2852 : cutSame index2852 :=
  cutJoin [false,false] index2852 (by rfl) (by rfl) indexEq2921 indexEq2922

private theorem indexEq2806 : cutSame index2806 :=
  cutJoin [false,false] index2806 (by rfl) (by rfl) indexEq2851 indexEq2852

private theorem indexEq2803 : cutSame index2803 :=
  cutJoin [false,true,false,false,true,false,false] index2803 (by rfl) (by rfl) indexEq2805 indexEq2806

private theorem indexEq2804 : cutSame index2804 := by
  decide +kernel

private theorem indexEq2802 : cutSame index2802 :=
  cutJoin [false,false] index2802 (by rfl) (by rfl) indexEq2803 indexEq2804

private theorem indexEq2799 : cutSame index2799 :=
  cutJoin [false,true,false,false,true,false,false] index2799 (by rfl) (by rfl) indexEq2801 indexEq2802

private def index2959 : Formula × Formula := cutLeft [false,false,true,false,false,true,false,false] index2800

private def index2960 : Formula × Formula := cutRight [false,false,true,false,false,true,false,false] index2800

private theorem indexEq2959 : cutSame index2959 := by
  decide +kernel

private def index2961 : Formula × Formula := cutLeft [false,false] index2960

private def index2962 : Formula × Formula := cutRight [false,false] index2960

private def index2963 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2961

private def index2964 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2961

private theorem indexEq2963 : cutSame index2963 := by
  decide +kernel

private def index2965 : Formula × Formula := cutLeft [false,false] index2964

private def index2966 : Formula × Formula := cutRight [false,false] index2964

private def index2967 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2965

private def index2968 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2965

private def index2969 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2967

private def index2970 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2967

private def index2971 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2969

private def index2972 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2969

private def index2973 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index2971

private def index2974 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index2971

private theorem indexEq2973 : cutSame index2973 := by
  decide +kernel

private def index2975 : Formula × Formula := cutLeft [false,false] index2974

private def index2976 : Formula × Formula := cutRight [false,false] index2974

private theorem indexEq2975 : cutSame index2975 := by
  decide +kernel

private def index2977 : Formula × Formula := cutLeft [false,false] index2976

private def index2978 : Formula × Formula := cutRight [false,false] index2976

private theorem indexEq2977 : cutSame index2977 := by
  decide +kernel

private def index2979 : Formula × Formula := cutLeft [false,false] index2978

private def index2980 : Formula × Formula := cutRight [false,false] index2978

private theorem indexEq2979 : cutSame index2979 := by
  decide +kernel

private def index2981 : Formula × Formula := cutLeft [false,false,true,false,false] index2980

private def index2982 : Formula × Formula := cutRight [false,false,true,false,false] index2980

private theorem indexEq2981 : cutSame index2981 := by
  decide +kernel

private def index2983 : Formula × Formula := cutLeft [false,false] index2982

private def index2984 : Formula × Formula := cutRight [false,false] index2982

private theorem indexEq2983 : cutSame index2983 := by
  decide +kernel

private def index2985 : Formula × Formula := cutLeft [false,false] index2984

private def index2986 : Formula × Formula := cutRight [false,false] index2984

private theorem indexEq2985 : cutSame index2985 := by
  decide +kernel

private def index2987 : Formula × Formula := cutLeft [false,false] index2986

private def index2988 : Formula × Formula := cutRight [false,false] index2986

private def index2989 : Formula × Formula := cutLeft [true] index2987

private def index2990 : Formula × Formula := cutRight [true] index2987

private theorem indexEq2989 : cutSame index2989 := by
  decide +kernel

private def index2991 : Formula × Formula := cutLeft [true] index2990

private def index2992 : Formula × Formula := cutRight [true] index2990

private theorem indexEq2991 : cutSame index2991 := by
  decide +kernel

private def index2993 : Formula × Formula := cutLeft [true] index2992

private def index2994 : Formula × Formula := cutRight [true] index2992

private theorem indexEq2993 : cutSame index2993 := by
  decide +kernel

private def index2995 : Formula × Formula := cutLeft [true] index2994

private def index2996 : Formula × Formula := cutRight [true] index2994

private theorem indexEq2995 : cutSame index2995 := by
  decide +kernel

private def index2997 : Formula × Formula := cutLeft [false] index2996

private def index2998 : Formula × Formula := cutRight [false] index2996

private theorem indexEq2997 : cutSame index2997 := by
  decide +kernel

private def index2999 : Formula × Formula := cutLeft [false,false] index2998

private def index3000 : Formula × Formula := cutRight [false,false] index2998

private theorem indexEq2999 : cutSame index2999 := by
  decide +kernel

private def index3001 : Formula × Formula := cutLeft [false,false,true,false,false] index3000

private def index3002 : Formula × Formula := cutRight [false,false,true,false,false] index3000

private theorem indexEq3001 : cutSame index3001 := by
  decide +kernel

private def index3003 : Formula × Formula := cutLeft [false,false] index3002

private def index3004 : Formula × Formula := cutRight [false,false] index3002

private theorem indexEq3003 : cutSame index3003 := by
  decide +kernel

private def index3005 : Formula × Formula := cutLeft [false,false] index3004

private def index3006 : Formula × Formula := cutRight [false,false] index3004

private theorem indexEq3005 : cutSame index3005 := by
  decide +kernel

private def index3007 : Formula × Formula := cutLeft [false,false] index3006

private def index3008 : Formula × Formula := cutRight [false,false] index3006

private def index3009 : Formula × Formula := cutLeft [true] index3007

private def index3010 : Formula × Formula := cutRight [true] index3007

private theorem indexEq3009 : cutSame index3009 := by
  decide +kernel

private def index3011 : Formula × Formula := cutLeft [true] index3010

private def index3012 : Formula × Formula := cutRight [true] index3010

private theorem indexEq3011 : cutSame index3011 := by
  decide +kernel

private def index3013 : Formula × Formula := cutLeft [true] index3012

private def index3014 : Formula × Formula := cutRight [true] index3012

private theorem indexEq3013 : cutSame index3013 := by
  decide +kernel

private theorem indexEq3014 : cutSame index3014 := by
  decide +kernel

private theorem indexEq3012 : cutSame index3012 :=
  cutJoin [true] index3012 (by rfl) (by rfl) indexEq3013 indexEq3014

private theorem indexEq3010 : cutSame index3010 :=
  cutJoin [true] index3010 (by rfl) (by rfl) indexEq3011 indexEq3012

private theorem indexEq3007 : cutSame index3007 :=
  cutJoin [true] index3007 (by rfl) (by rfl) indexEq3009 indexEq3010

private theorem indexEq3008 : cutSame index3008 := by
  decide +kernel

private theorem indexEq3006 : cutSame index3006 :=
  cutJoin [false,false] index3006 (by rfl) (by rfl) indexEq3007 indexEq3008

private theorem indexEq3004 : cutSame index3004 :=
  cutJoin [false,false] index3004 (by rfl) (by rfl) indexEq3005 indexEq3006

private theorem indexEq3002 : cutSame index3002 :=
  cutJoin [false,false] index3002 (by rfl) (by rfl) indexEq3003 indexEq3004

private theorem indexEq3000 : cutSame index3000 :=
  cutJoin [false,false,true,false,false] index3000 (by rfl) (by rfl) indexEq3001 indexEq3002

private theorem indexEq2998 : cutSame index2998 :=
  cutJoin [false,false] index2998 (by rfl) (by rfl) indexEq2999 indexEq3000

private theorem indexEq2996 : cutSame index2996 :=
  cutJoin [false] index2996 (by rfl) (by rfl) indexEq2997 indexEq2998

private theorem indexEq2994 : cutSame index2994 :=
  cutJoin [true] index2994 (by rfl) (by rfl) indexEq2995 indexEq2996

private theorem indexEq2992 : cutSame index2992 :=
  cutJoin [true] index2992 (by rfl) (by rfl) indexEq2993 indexEq2994

private theorem indexEq2990 : cutSame index2990 :=
  cutJoin [true] index2990 (by rfl) (by rfl) indexEq2991 indexEq2992

private theorem indexEq2987 : cutSame index2987 :=
  cutJoin [true] index2987 (by rfl) (by rfl) indexEq2989 indexEq2990

private theorem indexEq2988 : cutSame index2988 := by
  decide +kernel

private theorem indexEq2986 : cutSame index2986 :=
  cutJoin [false,false] index2986 (by rfl) (by rfl) indexEq2987 indexEq2988

private theorem indexEq2984 : cutSame index2984 :=
  cutJoin [false,false] index2984 (by rfl) (by rfl) indexEq2985 indexEq2986

private theorem indexEq2982 : cutSame index2982 :=
  cutJoin [false,false] index2982 (by rfl) (by rfl) indexEq2983 indexEq2984

private theorem indexEq2980 : cutSame index2980 :=
  cutJoin [false,false,true,false,false] index2980 (by rfl) (by rfl) indexEq2981 indexEq2982

private theorem indexEq2978 : cutSame index2978 :=
  cutJoin [false,false] index2978 (by rfl) (by rfl) indexEq2979 indexEq2980

private theorem indexEq2976 : cutSame index2976 :=
  cutJoin [false,false] index2976 (by rfl) (by rfl) indexEq2977 indexEq2978

private theorem indexEq2974 : cutSame index2974 :=
  cutJoin [false,false] index2974 (by rfl) (by rfl) indexEq2975 indexEq2976

private theorem indexEq2971 : cutSame index2971 :=
  cutJoin [false,true,false,false,true,false,false] index2971 (by rfl) (by rfl) indexEq2973 indexEq2974

private theorem indexEq2972 : cutSame index2972 := by
  decide +kernel

private theorem indexEq2969 : cutSame index2969 :=
  cutJoin [false,true,false,false,true,false,false] index2969 (by rfl) (by rfl) indexEq2971 indexEq2972

private def index3015 : Formula × Formula := cutLeft [false,false] index2970

private def index3016 : Formula × Formula := cutRight [false,false] index2970

private def index3017 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3015

private def index3018 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3015

private theorem indexEq3017 : cutSame index3017 := by
  decide +kernel

private def index3019 : Formula × Formula := cutLeft [false,false] index3018

private def index3020 : Formula × Formula := cutRight [false,false] index3018

private def index3021 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3019

private def index3022 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3019

private def index3023 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3021

private def index3024 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3021

private theorem indexEq3023 : cutSame index3023 := by
  decide +kernel

private def index3025 : Formula × Formula := cutLeft [false,false] index3024

private def index3026 : Formula × Formula := cutRight [false,false] index3024

private theorem indexEq3025 : cutSame index3025 := by
  decide +kernel

private def index3027 : Formula × Formula := cutLeft [false,false] index3026

private def index3028 : Formula × Formula := cutRight [false,false] index3026

private theorem indexEq3027 : cutSame index3027 := by
  decide +kernel

private def index3029 : Formula × Formula := cutLeft [false,false] index3028

private def index3030 : Formula × Formula := cutRight [false,false] index3028

private theorem indexEq3029 : cutSame index3029 := by
  decide +kernel

private def index3031 : Formula × Formula := cutLeft [false,false,true,false,false] index3030

private def index3032 : Formula × Formula := cutRight [false,false,true,false,false] index3030

private theorem indexEq3031 : cutSame index3031 := by
  decide +kernel

private def index3033 : Formula × Formula := cutLeft [false,false] index3032

private def index3034 : Formula × Formula := cutRight [false,false] index3032

private theorem indexEq3033 : cutSame index3033 := by
  decide +kernel

private def index3035 : Formula × Formula := cutLeft [false,false] index3034

private def index3036 : Formula × Formula := cutRight [false,false] index3034

private theorem indexEq3035 : cutSame index3035 := by
  decide +kernel

private def index3037 : Formula × Formula := cutLeft [false,false] index3036

private def index3038 : Formula × Formula := cutRight [false,false] index3036

private def index3039 : Formula × Formula := cutLeft [true] index3037

private def index3040 : Formula × Formula := cutRight [true] index3037

private theorem indexEq3039 : cutSame index3039 := by
  decide +kernel

private def index3041 : Formula × Formula := cutLeft [true] index3040

private def index3042 : Formula × Formula := cutRight [true] index3040

private theorem indexEq3041 : cutSame index3041 := by
  decide +kernel

private def index3043 : Formula × Formula := cutLeft [true] index3042

private def index3044 : Formula × Formula := cutRight [true] index3042

private theorem indexEq3043 : cutSame index3043 := by
  decide +kernel

private def index3045 : Formula × Formula := cutLeft [true] index3044

private def index3046 : Formula × Formula := cutRight [true] index3044

private theorem indexEq3045 : cutSame index3045 := by
  decide +kernel

private def index3047 : Formula × Formula := cutLeft [false] index3046

private def index3048 : Formula × Formula := cutRight [false] index3046

private theorem indexEq3047 : cutSame index3047 := by
  decide +kernel

private def index3049 : Formula × Formula := cutLeft [false,false] index3048

private def index3050 : Formula × Formula := cutRight [false,false] index3048

private theorem indexEq3049 : cutSame index3049 := by
  decide +kernel

private def index3051 : Formula × Formula := cutLeft [false,false,true,false,false] index3050

private def index3052 : Formula × Formula := cutRight [false,false,true,false,false] index3050

private theorem indexEq3051 : cutSame index3051 := by
  decide +kernel

private def index3053 : Formula × Formula := cutLeft [false,false] index3052

private def index3054 : Formula × Formula := cutRight [false,false] index3052

private theorem indexEq3053 : cutSame index3053 := by
  decide +kernel

private def index3055 : Formula × Formula := cutLeft [false,false] index3054

private def index3056 : Formula × Formula := cutRight [false,false] index3054

private theorem indexEq3055 : cutSame index3055 := by
  decide +kernel

private def index3057 : Formula × Formula := cutLeft [false,false] index3056

private def index3058 : Formula × Formula := cutRight [false,false] index3056

private def index3059 : Formula × Formula := cutLeft [true] index3057

private def index3060 : Formula × Formula := cutRight [true] index3057

private theorem indexEq3059 : cutSame index3059 := by
  decide +kernel

private def index3061 : Formula × Formula := cutLeft [true] index3060

private def index3062 : Formula × Formula := cutRight [true] index3060

private theorem indexEq3061 : cutSame index3061 := by
  decide +kernel

private def index3063 : Formula × Formula := cutLeft [true] index3062

private def index3064 : Formula × Formula := cutRight [true] index3062

private theorem indexEq3063 : cutSame index3063 := by
  decide +kernel

private theorem indexEq3064 : cutSame index3064 := by
  decide +kernel

private theorem indexEq3062 : cutSame index3062 :=
  cutJoin [true] index3062 (by rfl) (by rfl) indexEq3063 indexEq3064

private theorem indexEq3060 : cutSame index3060 :=
  cutJoin [true] index3060 (by rfl) (by rfl) indexEq3061 indexEq3062

private theorem indexEq3057 : cutSame index3057 :=
  cutJoin [true] index3057 (by rfl) (by rfl) indexEq3059 indexEq3060

private theorem indexEq3058 : cutSame index3058 := by
  decide +kernel

private theorem indexEq3056 : cutSame index3056 :=
  cutJoin [false,false] index3056 (by rfl) (by rfl) indexEq3057 indexEq3058

private theorem indexEq3054 : cutSame index3054 :=
  cutJoin [false,false] index3054 (by rfl) (by rfl) indexEq3055 indexEq3056

private theorem indexEq3052 : cutSame index3052 :=
  cutJoin [false,false] index3052 (by rfl) (by rfl) indexEq3053 indexEq3054

private theorem indexEq3050 : cutSame index3050 :=
  cutJoin [false,false,true,false,false] index3050 (by rfl) (by rfl) indexEq3051 indexEq3052

private theorem indexEq3048 : cutSame index3048 :=
  cutJoin [false,false] index3048 (by rfl) (by rfl) indexEq3049 indexEq3050

private theorem indexEq3046 : cutSame index3046 :=
  cutJoin [false] index3046 (by rfl) (by rfl) indexEq3047 indexEq3048

private theorem indexEq3044 : cutSame index3044 :=
  cutJoin [true] index3044 (by rfl) (by rfl) indexEq3045 indexEq3046

private theorem indexEq3042 : cutSame index3042 :=
  cutJoin [true] index3042 (by rfl) (by rfl) indexEq3043 indexEq3044

private theorem indexEq3040 : cutSame index3040 :=
  cutJoin [true] index3040 (by rfl) (by rfl) indexEq3041 indexEq3042

private theorem indexEq3037 : cutSame index3037 :=
  cutJoin [true] index3037 (by rfl) (by rfl) indexEq3039 indexEq3040

private theorem indexEq3038 : cutSame index3038 := by
  decide +kernel

private theorem indexEq3036 : cutSame index3036 :=
  cutJoin [false,false] index3036 (by rfl) (by rfl) indexEq3037 indexEq3038

private theorem indexEq3034 : cutSame index3034 :=
  cutJoin [false,false] index3034 (by rfl) (by rfl) indexEq3035 indexEq3036

private theorem indexEq3032 : cutSame index3032 :=
  cutJoin [false,false] index3032 (by rfl) (by rfl) indexEq3033 indexEq3034

private theorem indexEq3030 : cutSame index3030 :=
  cutJoin [false,false,true,false,false] index3030 (by rfl) (by rfl) indexEq3031 indexEq3032

private theorem indexEq3028 : cutSame index3028 :=
  cutJoin [false,false] index3028 (by rfl) (by rfl) indexEq3029 indexEq3030

private theorem indexEq3026 : cutSame index3026 :=
  cutJoin [false,false] index3026 (by rfl) (by rfl) indexEq3027 indexEq3028

private theorem indexEq3024 : cutSame index3024 :=
  cutJoin [false,false] index3024 (by rfl) (by rfl) indexEq3025 indexEq3026

private theorem indexEq3021 : cutSame index3021 :=
  cutJoin [false,true,false,false,true,false,false] index3021 (by rfl) (by rfl) indexEq3023 indexEq3024

private def index3065 : Formula × Formula := cutLeft [false,false] index3022

private def index3066 : Formula × Formula := cutRight [false,false] index3022

private theorem indexEq3065 : cutSame index3065 := by
  decide +kernel

private def index3067 : Formula × Formula := cutLeft [false,false] index3066

private def index3068 : Formula × Formula := cutRight [false,false] index3066

private theorem indexEq3067 : cutSame index3067 := by
  decide +kernel

private def index3069 : Formula × Formula := cutLeft [false,false] index3068

private def index3070 : Formula × Formula := cutRight [false,false] index3068

private theorem indexEq3069 : cutSame index3069 := by
  decide +kernel

private def index3071 : Formula × Formula := cutLeft [false,false,true,false,false] index3070

private def index3072 : Formula × Formula := cutRight [false,false,true,false,false] index3070

private theorem indexEq3071 : cutSame index3071 := by
  decide +kernel

private def index3073 : Formula × Formula := cutLeft [false,false] index3072

private def index3074 : Formula × Formula := cutRight [false,false] index3072

private theorem indexEq3073 : cutSame index3073 := by
  decide +kernel

private def index3075 : Formula × Formula := cutLeft [false,false] index3074

private def index3076 : Formula × Formula := cutRight [false,false] index3074

private theorem indexEq3075 : cutSame index3075 := by
  decide +kernel

private def index3077 : Formula × Formula := cutLeft [false,false] index3076

private def index3078 : Formula × Formula := cutRight [false,false] index3076

private def index3079 : Formula × Formula := cutLeft [true] index3077

private def index3080 : Formula × Formula := cutRight [true] index3077

private theorem indexEq3079 : cutSame index3079 := by
  decide +kernel

private def index3081 : Formula × Formula := cutLeft [true] index3080

private def index3082 : Formula × Formula := cutRight [true] index3080

private theorem indexEq3081 : cutSame index3081 := by
  decide +kernel

private def index3083 : Formula × Formula := cutLeft [true] index3082

private def index3084 : Formula × Formula := cutRight [true] index3082

private theorem indexEq3083 : cutSame index3083 := by
  decide +kernel

private theorem indexEq3084 : cutSame index3084 := by
  decide +kernel

private theorem indexEq3082 : cutSame index3082 :=
  cutJoin [true] index3082 (by rfl) (by rfl) indexEq3083 indexEq3084

private theorem indexEq3080 : cutSame index3080 :=
  cutJoin [true] index3080 (by rfl) (by rfl) indexEq3081 indexEq3082

private theorem indexEq3077 : cutSame index3077 :=
  cutJoin [true] index3077 (by rfl) (by rfl) indexEq3079 indexEq3080

private theorem indexEq3078 : cutSame index3078 := by
  decide +kernel

private theorem indexEq3076 : cutSame index3076 :=
  cutJoin [false,false] index3076 (by rfl) (by rfl) indexEq3077 indexEq3078

private theorem indexEq3074 : cutSame index3074 :=
  cutJoin [false,false] index3074 (by rfl) (by rfl) indexEq3075 indexEq3076

private theorem indexEq3072 : cutSame index3072 :=
  cutJoin [false,false] index3072 (by rfl) (by rfl) indexEq3073 indexEq3074

private theorem indexEq3070 : cutSame index3070 :=
  cutJoin [false,false,true,false,false] index3070 (by rfl) (by rfl) indexEq3071 indexEq3072

private theorem indexEq3068 : cutSame index3068 :=
  cutJoin [false,false] index3068 (by rfl) (by rfl) indexEq3069 indexEq3070

private theorem indexEq3066 : cutSame index3066 :=
  cutJoin [false,false] index3066 (by rfl) (by rfl) indexEq3067 indexEq3068

private theorem indexEq3022 : cutSame index3022 :=
  cutJoin [false,false] index3022 (by rfl) (by rfl) indexEq3065 indexEq3066

private theorem indexEq3019 : cutSame index3019 :=
  cutJoin [false,true,false,false,true,false,false] index3019 (by rfl) (by rfl) indexEq3021 indexEq3022

private theorem indexEq3020 : cutSame index3020 := by
  decide +kernel

private theorem indexEq3018 : cutSame index3018 :=
  cutJoin [false,false] index3018 (by rfl) (by rfl) indexEq3019 indexEq3020

private theorem indexEq3015 : cutSame index3015 :=
  cutJoin [false,true,false,false,true,false,false] index3015 (by rfl) (by rfl) indexEq3017 indexEq3018

private def index3085 : Formula × Formula := cutLeft [false,false] index3016

private def index3086 : Formula × Formula := cutRight [false,false] index3016

private theorem indexEq3085 : cutSame index3085 := by
  decide +kernel

private def index3087 : Formula × Formula := cutLeft [false,false] index3086

private def index3088 : Formula × Formula := cutRight [false,false] index3086

private theorem indexEq3087 : cutSame index3087 := by
  decide +kernel

private def index3089 : Formula × Formula := cutLeft [false,false,true,false,false] index3088

private def index3090 : Formula × Formula := cutRight [false,false,true,false,false] index3088

private theorem indexEq3089 : cutSame index3089 := by
  decide +kernel

private def index3091 : Formula × Formula := cutLeft [false,false] index3090

private def index3092 : Formula × Formula := cutRight [false,false] index3090

private theorem indexEq3091 : cutSame index3091 := by
  decide +kernel

private def index3093 : Formula × Formula := cutLeft [false,false] index3092

private def index3094 : Formula × Formula := cutRight [false,false] index3092

private theorem indexEq3093 : cutSame index3093 := by
  decide +kernel

private def index3095 : Formula × Formula := cutLeft [false,false] index3094

private def index3096 : Formula × Formula := cutRight [false,false] index3094

private def index3097 : Formula × Formula := cutLeft [true] index3095

private def index3098 : Formula × Formula := cutRight [true] index3095

private theorem indexEq3097 : cutSame index3097 := by
  decide +kernel

private def index3099 : Formula × Formula := cutLeft [true] index3098

private def index3100 : Formula × Formula := cutRight [true] index3098

private theorem indexEq3099 : cutSame index3099 := by
  decide +kernel

private def index3101 : Formula × Formula := cutLeft [true] index3100

private def index3102 : Formula × Formula := cutRight [true] index3100

private theorem indexEq3101 : cutSame index3101 := by
  decide +kernel

private def index3103 : Formula × Formula := cutLeft [true] index3102

private def index3104 : Formula × Formula := cutRight [true] index3102

private theorem indexEq3103 : cutSame index3103 := by
  decide +kernel

private def index3105 : Formula × Formula := cutLeft [false] index3104

private def index3106 : Formula × Formula := cutRight [false] index3104

private theorem indexEq3105 : cutSame index3105 := by
  decide +kernel

private def index3107 : Formula × Formula := cutLeft [false,false] index3106

private def index3108 : Formula × Formula := cutRight [false,false] index3106

private theorem indexEq3107 : cutSame index3107 := by
  decide +kernel

private def index3109 : Formula × Formula := cutLeft [false,false,true,false,false] index3108

private def index3110 : Formula × Formula := cutRight [false,false,true,false,false] index3108

private theorem indexEq3109 : cutSame index3109 := by
  decide +kernel

private def index3111 : Formula × Formula := cutLeft [false,false] index3110

private def index3112 : Formula × Formula := cutRight [false,false] index3110

private theorem indexEq3111 : cutSame index3111 := by
  decide +kernel

private def index3113 : Formula × Formula := cutLeft [false,false] index3112

private def index3114 : Formula × Formula := cutRight [false,false] index3112

private theorem indexEq3113 : cutSame index3113 := by
  decide +kernel

private def index3115 : Formula × Formula := cutLeft [false,false] index3114

private def index3116 : Formula × Formula := cutRight [false,false] index3114

private def index3117 : Formula × Formula := cutLeft [true] index3115

private def index3118 : Formula × Formula := cutRight [true] index3115

private theorem indexEq3117 : cutSame index3117 := by
  decide +kernel

private def index3119 : Formula × Formula := cutLeft [true] index3118

private def index3120 : Formula × Formula := cutRight [true] index3118

private theorem indexEq3119 : cutSame index3119 := by
  decide +kernel

private def index3121 : Formula × Formula := cutLeft [true] index3120

private def index3122 : Formula × Formula := cutRight [true] index3120

private theorem indexEq3121 : cutSame index3121 := by
  decide +kernel

private theorem indexEq3122 : cutSame index3122 := by
  decide +kernel

private theorem indexEq3120 : cutSame index3120 :=
  cutJoin [true] index3120 (by rfl) (by rfl) indexEq3121 indexEq3122

private theorem indexEq3118 : cutSame index3118 :=
  cutJoin [true] index3118 (by rfl) (by rfl) indexEq3119 indexEq3120

private theorem indexEq3115 : cutSame index3115 :=
  cutJoin [true] index3115 (by rfl) (by rfl) indexEq3117 indexEq3118

private theorem indexEq3116 : cutSame index3116 := by
  decide +kernel

private theorem indexEq3114 : cutSame index3114 :=
  cutJoin [false,false] index3114 (by rfl) (by rfl) indexEq3115 indexEq3116

private theorem indexEq3112 : cutSame index3112 :=
  cutJoin [false,false] index3112 (by rfl) (by rfl) indexEq3113 indexEq3114

private theorem indexEq3110 : cutSame index3110 :=
  cutJoin [false,false] index3110 (by rfl) (by rfl) indexEq3111 indexEq3112

private theorem indexEq3108 : cutSame index3108 :=
  cutJoin [false,false,true,false,false] index3108 (by rfl) (by rfl) indexEq3109 indexEq3110

private theorem indexEq3106 : cutSame index3106 :=
  cutJoin [false,false] index3106 (by rfl) (by rfl) indexEq3107 indexEq3108

private theorem indexEq3104 : cutSame index3104 :=
  cutJoin [false] index3104 (by rfl) (by rfl) indexEq3105 indexEq3106

private theorem indexEq3102 : cutSame index3102 :=
  cutJoin [true] index3102 (by rfl) (by rfl) indexEq3103 indexEq3104

private theorem indexEq3100 : cutSame index3100 :=
  cutJoin [true] index3100 (by rfl) (by rfl) indexEq3101 indexEq3102

private theorem indexEq3098 : cutSame index3098 :=
  cutJoin [true] index3098 (by rfl) (by rfl) indexEq3099 indexEq3100

private theorem indexEq3095 : cutSame index3095 :=
  cutJoin [true] index3095 (by rfl) (by rfl) indexEq3097 indexEq3098

private theorem indexEq3096 : cutSame index3096 := by
  decide +kernel

private theorem indexEq3094 : cutSame index3094 :=
  cutJoin [false,false] index3094 (by rfl) (by rfl) indexEq3095 indexEq3096

private theorem indexEq3092 : cutSame index3092 :=
  cutJoin [false,false] index3092 (by rfl) (by rfl) indexEq3093 indexEq3094

private theorem indexEq3090 : cutSame index3090 :=
  cutJoin [false,false] index3090 (by rfl) (by rfl) indexEq3091 indexEq3092

private theorem indexEq3088 : cutSame index3088 :=
  cutJoin [false,false,true,false,false] index3088 (by rfl) (by rfl) indexEq3089 indexEq3090

private theorem indexEq3086 : cutSame index3086 :=
  cutJoin [false,false] index3086 (by rfl) (by rfl) indexEq3087 indexEq3088

private theorem indexEq3016 : cutSame index3016 :=
  cutJoin [false,false] index3016 (by rfl) (by rfl) indexEq3085 indexEq3086

private theorem indexEq2970 : cutSame index2970 :=
  cutJoin [false,false] index2970 (by rfl) (by rfl) indexEq3015 indexEq3016

private theorem indexEq2967 : cutSame index2967 :=
  cutJoin [false,true,false,false,true,false,false] index2967 (by rfl) (by rfl) indexEq2969 indexEq2970

private def index3123 : Formula × Formula := cutLeft [false,false] index2968

private def index3124 : Formula × Formula := cutRight [false,false] index2968

private def index3125 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3123

private def index3126 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3123

private theorem indexEq3125 : cutSame index3125 := by
  decide +kernel

private def index3127 : Formula × Formula := cutLeft [false,false] index3126

private def index3128 : Formula × Formula := cutRight [false,false] index3126

private def index3129 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3127

private def index3130 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3127

private def index3131 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3129

private def index3132 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3129

private def index3133 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3131

private def index3134 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3131

private theorem indexEq3133 : cutSame index3133 := by
  decide +kernel

private def index3135 : Formula × Formula := cutLeft [false,false] index3134

private def index3136 : Formula × Formula := cutRight [false,false] index3134

private theorem indexEq3135 : cutSame index3135 := by
  decide +kernel

private def index3137 : Formula × Formula := cutLeft [false,false] index3136

private def index3138 : Formula × Formula := cutRight [false,false] index3136

private theorem indexEq3137 : cutSame index3137 := by
  decide +kernel

private def index3139 : Formula × Formula := cutLeft [false,false] index3138

private def index3140 : Formula × Formula := cutRight [false,false] index3138

private theorem indexEq3139 : cutSame index3139 := by
  decide +kernel

private def index3141 : Formula × Formula := cutLeft [false,false,true,false,false] index3140

private def index3142 : Formula × Formula := cutRight [false,false,true,false,false] index3140

private theorem indexEq3141 : cutSame index3141 := by
  decide +kernel

private def index3143 : Formula × Formula := cutLeft [false,false] index3142

private def index3144 : Formula × Formula := cutRight [false,false] index3142

private theorem indexEq3143 : cutSame index3143 := by
  decide +kernel

private def index3145 : Formula × Formula := cutLeft [false,false] index3144

private def index3146 : Formula × Formula := cutRight [false,false] index3144

private theorem indexEq3145 : cutSame index3145 := by
  decide +kernel

private def index3147 : Formula × Formula := cutLeft [false,false] index3146

private def index3148 : Formula × Formula := cutRight [false,false] index3146

private def index3149 : Formula × Formula := cutLeft [true] index3147

private def index3150 : Formula × Formula := cutRight [true] index3147

private theorem indexEq3149 : cutSame index3149 := by
  decide +kernel

private def index3151 : Formula × Formula := cutLeft [true] index3150

private def index3152 : Formula × Formula := cutRight [true] index3150

private theorem indexEq3151 : cutSame index3151 := by
  decide +kernel

private def index3153 : Formula × Formula := cutLeft [true] index3152

private def index3154 : Formula × Formula := cutRight [true] index3152

private theorem indexEq3153 : cutSame index3153 := by
  decide +kernel

private def index3155 : Formula × Formula := cutLeft [true] index3154

private def index3156 : Formula × Formula := cutRight [true] index3154

private theorem indexEq3155 : cutSame index3155 := by
  decide +kernel

private def index3157 : Formula × Formula := cutLeft [false] index3156

private def index3158 : Formula × Formula := cutRight [false] index3156

private theorem indexEq3157 : cutSame index3157 := by
  decide +kernel

private def index3159 : Formula × Formula := cutLeft [false,false] index3158

private def index3160 : Formula × Formula := cutRight [false,false] index3158

private theorem indexEq3159 : cutSame index3159 := by
  decide +kernel

private def index3161 : Formula × Formula := cutLeft [false,false,true,false,false] index3160

private def index3162 : Formula × Formula := cutRight [false,false,true,false,false] index3160

private theorem indexEq3161 : cutSame index3161 := by
  decide +kernel

private def index3163 : Formula × Formula := cutLeft [false,false] index3162

private def index3164 : Formula × Formula := cutRight [false,false] index3162

private theorem indexEq3163 : cutSame index3163 := by
  decide +kernel

private def index3165 : Formula × Formula := cutLeft [false,false] index3164

private def index3166 : Formula × Formula := cutRight [false,false] index3164

private theorem indexEq3165 : cutSame index3165 := by
  decide +kernel

private def index3167 : Formula × Formula := cutLeft [false,false] index3166

private def index3168 : Formula × Formula := cutRight [false,false] index3166

private def index3169 : Formula × Formula := cutLeft [true] index3167

private def index3170 : Formula × Formula := cutRight [true] index3167

private theorem indexEq3169 : cutSame index3169 := by
  decide +kernel

private def index3171 : Formula × Formula := cutLeft [true] index3170

private def index3172 : Formula × Formula := cutRight [true] index3170

private theorem indexEq3171 : cutSame index3171 := by
  decide +kernel

private def index3173 : Formula × Formula := cutLeft [true] index3172

private def index3174 : Formula × Formula := cutRight [true] index3172

private theorem indexEq3173 : cutSame index3173 := by
  decide +kernel

private theorem indexEq3174 : cutSame index3174 := by
  decide +kernel

private theorem indexEq3172 : cutSame index3172 :=
  cutJoin [true] index3172 (by rfl) (by rfl) indexEq3173 indexEq3174

private theorem indexEq3170 : cutSame index3170 :=
  cutJoin [true] index3170 (by rfl) (by rfl) indexEq3171 indexEq3172

private theorem indexEq3167 : cutSame index3167 :=
  cutJoin [true] index3167 (by rfl) (by rfl) indexEq3169 indexEq3170

private theorem indexEq3168 : cutSame index3168 := by
  decide +kernel

private theorem indexEq3166 : cutSame index3166 :=
  cutJoin [false,false] index3166 (by rfl) (by rfl) indexEq3167 indexEq3168

private theorem indexEq3164 : cutSame index3164 :=
  cutJoin [false,false] index3164 (by rfl) (by rfl) indexEq3165 indexEq3166

private theorem indexEq3162 : cutSame index3162 :=
  cutJoin [false,false] index3162 (by rfl) (by rfl) indexEq3163 indexEq3164

private theorem indexEq3160 : cutSame index3160 :=
  cutJoin [false,false,true,false,false] index3160 (by rfl) (by rfl) indexEq3161 indexEq3162

private theorem indexEq3158 : cutSame index3158 :=
  cutJoin [false,false] index3158 (by rfl) (by rfl) indexEq3159 indexEq3160

private theorem indexEq3156 : cutSame index3156 :=
  cutJoin [false] index3156 (by rfl) (by rfl) indexEq3157 indexEq3158

private theorem indexEq3154 : cutSame index3154 :=
  cutJoin [true] index3154 (by rfl) (by rfl) indexEq3155 indexEq3156

private theorem indexEq3152 : cutSame index3152 :=
  cutJoin [true] index3152 (by rfl) (by rfl) indexEq3153 indexEq3154

private theorem indexEq3150 : cutSame index3150 :=
  cutJoin [true] index3150 (by rfl) (by rfl) indexEq3151 indexEq3152

private theorem indexEq3147 : cutSame index3147 :=
  cutJoin [true] index3147 (by rfl) (by rfl) indexEq3149 indexEq3150

private theorem indexEq3148 : cutSame index3148 := by
  decide +kernel

private theorem indexEq3146 : cutSame index3146 :=
  cutJoin [false,false] index3146 (by rfl) (by rfl) indexEq3147 indexEq3148

private theorem indexEq3144 : cutSame index3144 :=
  cutJoin [false,false] index3144 (by rfl) (by rfl) indexEq3145 indexEq3146

private theorem indexEq3142 : cutSame index3142 :=
  cutJoin [false,false] index3142 (by rfl) (by rfl) indexEq3143 indexEq3144

private theorem indexEq3140 : cutSame index3140 :=
  cutJoin [false,false,true,false,false] index3140 (by rfl) (by rfl) indexEq3141 indexEq3142

private theorem indexEq3138 : cutSame index3138 :=
  cutJoin [false,false] index3138 (by rfl) (by rfl) indexEq3139 indexEq3140

private theorem indexEq3136 : cutSame index3136 :=
  cutJoin [false,false] index3136 (by rfl) (by rfl) indexEq3137 indexEq3138

private theorem indexEq3134 : cutSame index3134 :=
  cutJoin [false,false] index3134 (by rfl) (by rfl) indexEq3135 indexEq3136

private theorem indexEq3131 : cutSame index3131 :=
  cutJoin [false,true,false,false,true,false,false] index3131 (by rfl) (by rfl) indexEq3133 indexEq3134

private theorem indexEq3132 : cutSame index3132 := by
  decide +kernel

private theorem indexEq3129 : cutSame index3129 :=
  cutJoin [false,true,false,false,true,false,false] index3129 (by rfl) (by rfl) indexEq3131 indexEq3132

private def index3175 : Formula × Formula := cutLeft [false,false] index3130

private def index3176 : Formula × Formula := cutRight [false,false] index3130

private theorem indexEq3175 : cutSame index3175 := by
  decide +kernel

private def index3177 : Formula × Formula := cutLeft [false,false] index3176

private def index3178 : Formula × Formula := cutRight [false,false] index3176

private theorem indexEq3177 : cutSame index3177 := by
  decide +kernel

private def index3179 : Formula × Formula := cutLeft [false,false] index3178

private def index3180 : Formula × Formula := cutRight [false,false] index3178

private theorem indexEq3179 : cutSame index3179 := by
  decide +kernel

private def index3181 : Formula × Formula := cutLeft [false,false,true,false,false] index3180

private def index3182 : Formula × Formula := cutRight [false,false,true,false,false] index3180

private theorem indexEq3181 : cutSame index3181 := by
  decide +kernel

private def index3183 : Formula × Formula := cutLeft [false,false] index3182

private def index3184 : Formula × Formula := cutRight [false,false] index3182

private theorem indexEq3183 : cutSame index3183 := by
  decide +kernel

private def index3185 : Formula × Formula := cutLeft [false,false] index3184

private def index3186 : Formula × Formula := cutRight [false,false] index3184

private theorem indexEq3185 : cutSame index3185 := by
  decide +kernel

private def index3187 : Formula × Formula := cutLeft [false,false] index3186

private def index3188 : Formula × Formula := cutRight [false,false] index3186

private def index3189 : Formula × Formula := cutLeft [true] index3187

private def index3190 : Formula × Formula := cutRight [true] index3187

private theorem indexEq3189 : cutSame index3189 := by
  decide +kernel

private def index3191 : Formula × Formula := cutLeft [true] index3190

private def index3192 : Formula × Formula := cutRight [true] index3190

private theorem indexEq3191 : cutSame index3191 := by
  decide +kernel

private def index3193 : Formula × Formula := cutLeft [true] index3192

private def index3194 : Formula × Formula := cutRight [true] index3192

private theorem indexEq3193 : cutSame index3193 := by
  decide +kernel

private theorem indexEq3194 : cutSame index3194 := by
  decide +kernel

private theorem indexEq3192 : cutSame index3192 :=
  cutJoin [true] index3192 (by rfl) (by rfl) indexEq3193 indexEq3194

private theorem indexEq3190 : cutSame index3190 :=
  cutJoin [true] index3190 (by rfl) (by rfl) indexEq3191 indexEq3192

private theorem indexEq3187 : cutSame index3187 :=
  cutJoin [true] index3187 (by rfl) (by rfl) indexEq3189 indexEq3190

private theorem indexEq3188 : cutSame index3188 := by
  decide +kernel

private theorem indexEq3186 : cutSame index3186 :=
  cutJoin [false,false] index3186 (by rfl) (by rfl) indexEq3187 indexEq3188

private theorem indexEq3184 : cutSame index3184 :=
  cutJoin [false,false] index3184 (by rfl) (by rfl) indexEq3185 indexEq3186

private theorem indexEq3182 : cutSame index3182 :=
  cutJoin [false,false] index3182 (by rfl) (by rfl) indexEq3183 indexEq3184

private theorem indexEq3180 : cutSame index3180 :=
  cutJoin [false,false,true,false,false] index3180 (by rfl) (by rfl) indexEq3181 indexEq3182

private theorem indexEq3178 : cutSame index3178 :=
  cutJoin [false,false] index3178 (by rfl) (by rfl) indexEq3179 indexEq3180

private theorem indexEq3176 : cutSame index3176 :=
  cutJoin [false,false] index3176 (by rfl) (by rfl) indexEq3177 indexEq3178

private theorem indexEq3130 : cutSame index3130 :=
  cutJoin [false,false] index3130 (by rfl) (by rfl) indexEq3175 indexEq3176

private theorem indexEq3127 : cutSame index3127 :=
  cutJoin [false,true,false,false,true,false,false] index3127 (by rfl) (by rfl) indexEq3129 indexEq3130

private theorem indexEq3128 : cutSame index3128 := by
  decide +kernel

private theorem indexEq3126 : cutSame index3126 :=
  cutJoin [false,false] index3126 (by rfl) (by rfl) indexEq3127 indexEq3128

private theorem indexEq3123 : cutSame index3123 :=
  cutJoin [false,true,false,false,true,false,false] index3123 (by rfl) (by rfl) indexEq3125 indexEq3126

private def index3195 : Formula × Formula := cutLeft [false,false] index3124

private def index3196 : Formula × Formula := cutRight [false,false] index3124

private theorem indexEq3195 : cutSame index3195 := by
  decide +kernel

private def index3197 : Formula × Formula := cutLeft [false,false] index3196

private def index3198 : Formula × Formula := cutRight [false,false] index3196

private theorem indexEq3197 : cutSame index3197 := by
  decide +kernel

private def index3199 : Formula × Formula := cutLeft [false,false,true,false,false] index3198

private def index3200 : Formula × Formula := cutRight [false,false,true,false,false] index3198

private theorem indexEq3199 : cutSame index3199 := by
  decide +kernel

private def index3201 : Formula × Formula := cutLeft [false,false] index3200

private def index3202 : Formula × Formula := cutRight [false,false] index3200

private theorem indexEq3201 : cutSame index3201 := by
  decide +kernel

private def index3203 : Formula × Formula := cutLeft [false,false] index3202

private def index3204 : Formula × Formula := cutRight [false,false] index3202

private theorem indexEq3203 : cutSame index3203 := by
  decide +kernel

private def index3205 : Formula × Formula := cutLeft [false,false] index3204

private def index3206 : Formula × Formula := cutRight [false,false] index3204

private def index3207 : Formula × Formula := cutLeft [true] index3205

private def index3208 : Formula × Formula := cutRight [true] index3205

private theorem indexEq3207 : cutSame index3207 := by
  decide +kernel

private def index3209 : Formula × Formula := cutLeft [true] index3208

private def index3210 : Formula × Formula := cutRight [true] index3208

private theorem indexEq3209 : cutSame index3209 := by
  decide +kernel

private def index3211 : Formula × Formula := cutLeft [true] index3210

private def index3212 : Formula × Formula := cutRight [true] index3210

private theorem indexEq3211 : cutSame index3211 := by
  decide +kernel

private theorem indexEq3212 : cutSame index3212 := by
  decide +kernel

private theorem indexEq3210 : cutSame index3210 :=
  cutJoin [true] index3210 (by rfl) (by rfl) indexEq3211 indexEq3212

private theorem indexEq3208 : cutSame index3208 :=
  cutJoin [true] index3208 (by rfl) (by rfl) indexEq3209 indexEq3210

private theorem indexEq3205 : cutSame index3205 :=
  cutJoin [true] index3205 (by rfl) (by rfl) indexEq3207 indexEq3208

private theorem indexEq3206 : cutSame index3206 := by
  decide +kernel

private theorem indexEq3204 : cutSame index3204 :=
  cutJoin [false,false] index3204 (by rfl) (by rfl) indexEq3205 indexEq3206

private theorem indexEq3202 : cutSame index3202 :=
  cutJoin [false,false] index3202 (by rfl) (by rfl) indexEq3203 indexEq3204

private theorem indexEq3200 : cutSame index3200 :=
  cutJoin [false,false] index3200 (by rfl) (by rfl) indexEq3201 indexEq3202

private theorem indexEq3198 : cutSame index3198 :=
  cutJoin [false,false,true,false,false] index3198 (by rfl) (by rfl) indexEq3199 indexEq3200

private theorem indexEq3196 : cutSame index3196 :=
  cutJoin [false,false] index3196 (by rfl) (by rfl) indexEq3197 indexEq3198

private theorem indexEq3124 : cutSame index3124 :=
  cutJoin [false,false] index3124 (by rfl) (by rfl) indexEq3195 indexEq3196

private theorem indexEq2968 : cutSame index2968 :=
  cutJoin [false,false] index2968 (by rfl) (by rfl) indexEq3123 indexEq3124

private theorem indexEq2965 : cutSame index2965 :=
  cutJoin [false,true,false,false,true,false,false] index2965 (by rfl) (by rfl) indexEq2967 indexEq2968

private theorem indexEq2966 : cutSame index2966 := by
  decide +kernel

private theorem indexEq2964 : cutSame index2964 :=
  cutJoin [false,false] index2964 (by rfl) (by rfl) indexEq2965 indexEq2966

private theorem indexEq2961 : cutSame index2961 :=
  cutJoin [false,true,false,false,true,false,false] index2961 (by rfl) (by rfl) indexEq2963 indexEq2964

private theorem indexEq2962 : cutSame index2962 := by
  decide +kernel

private theorem indexEq2960 : cutSame index2960 :=
  cutJoin [false,false] index2960 (by rfl) (by rfl) indexEq2961 indexEq2962

private theorem indexEq2800 : cutSame index2800 :=
  cutJoin [false,false,true,false,false,true,false,false] index2800 (by rfl) (by rfl) indexEq2959 indexEq2960

private theorem indexEq2798 : cutSame index2798 :=
  cutJoin [false,false] index2798 (by rfl) (by rfl) indexEq2799 indexEq2800

private theorem indexEq2796 : cutSame index2796 :=
  cutJoin [false,false,true] index2796 (by rfl) (by rfl) indexEq2797 indexEq2798

private theorem indexEq2794 : cutSame index2794 :=
  cutJoin [false,false] index2794 (by rfl) (by rfl) indexEq2795 indexEq2796

private theorem indexEq2744 : cutSame index2744 :=
  cutJoin [false,false,true] index2744 (by rfl) (by rfl) indexEq2793 indexEq2794

private theorem indexEq2741 : cutSame index2741 :=
  cutJoin [false] index2741 (by rfl) (by rfl) indexEq2743 indexEq2744

private def index3213 : Formula × Formula := cutLeft [false,false] index2742

private def index3214 : Formula × Formula := cutRight [false,false] index2742

private def index3215 : Formula × Formula := cutLeft [false] index3213

private def index3216 : Formula × Formula := cutRight [false] index3213

private def index3217 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3215

private def index3218 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3215

private theorem indexEq3217 : cutSame index3217 := by
  decide +kernel

private def index3219 : Formula × Formula := cutLeft [false,false] index3218

private def index3220 : Formula × Formula := cutRight [false,false] index3218

private def index3221 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3219

private def index3222 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3219

private def index3223 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3221

private def index3224 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3221

private theorem indexEq3223 : cutSame index3223 := by
  decide +kernel

private def index3225 : Formula × Formula := cutLeft [false,false] index3224

private def index3226 : Formula × Formula := cutRight [false,false] index3224

private theorem indexEq3225 : cutSame index3225 := by
  decide +kernel

private def index3227 : Formula × Formula := cutLeft [false,false] index3226

private def index3228 : Formula × Formula := cutRight [false,false] index3226

private theorem indexEq3227 : cutSame index3227 := by
  decide +kernel

private def index3229 : Formula × Formula := cutLeft [false,false] index3228

private def index3230 : Formula × Formula := cutRight [false,false] index3228

private theorem indexEq3229 : cutSame index3229 := by
  decide +kernel

private def index3231 : Formula × Formula := cutLeft [false,false,true,false,false] index3230

private def index3232 : Formula × Formula := cutRight [false,false,true,false,false] index3230

private theorem indexEq3231 : cutSame index3231 := by
  decide +kernel

private def index3233 : Formula × Formula := cutLeft [false,false] index3232

private def index3234 : Formula × Formula := cutRight [false,false] index3232

private theorem indexEq3233 : cutSame index3233 := by
  decide +kernel

private def index3235 : Formula × Formula := cutLeft [false,false] index3234

private def index3236 : Formula × Formula := cutRight [false,false] index3234

private theorem indexEq3235 : cutSame index3235 := by
  decide +kernel

private def index3237 : Formula × Formula := cutLeft [false,false] index3236

private def index3238 : Formula × Formula := cutRight [false,false] index3236

private def index3239 : Formula × Formula := cutLeft [true] index3237

private def index3240 : Formula × Formula := cutRight [true] index3237

private theorem indexEq3239 : cutSame index3239 := by
  decide +kernel

private def index3241 : Formula × Formula := cutLeft [true] index3240

private def index3242 : Formula × Formula := cutRight [true] index3240

private theorem indexEq3241 : cutSame index3241 := by
  decide +kernel

private def index3243 : Formula × Formula := cutLeft [true] index3242

private def index3244 : Formula × Formula := cutRight [true] index3242

private theorem indexEq3243 : cutSame index3243 := by
  decide +kernel

private def index3245 : Formula × Formula := cutLeft [true] index3244

private def index3246 : Formula × Formula := cutRight [true] index3244

private theorem indexEq3245 : cutSame index3245 := by
  decide +kernel

private def index3247 : Formula × Formula := cutLeft [false] index3246

private def index3248 : Formula × Formula := cutRight [false] index3246

private theorem indexEq3247 : cutSame index3247 := by
  decide +kernel

private def index3249 : Formula × Formula := cutLeft [false,false] index3248

private def index3250 : Formula × Formula := cutRight [false,false] index3248

private theorem indexEq3249 : cutSame index3249 := by
  decide +kernel

private def index3251 : Formula × Formula := cutLeft [false,false,true,false,false] index3250

private def index3252 : Formula × Formula := cutRight [false,false,true,false,false] index3250

private theorem indexEq3251 : cutSame index3251 := by
  decide +kernel

private def index3253 : Formula × Formula := cutLeft [false,false] index3252

private def index3254 : Formula × Formula := cutRight [false,false] index3252

private theorem indexEq3253 : cutSame index3253 := by
  decide +kernel

private def index3255 : Formula × Formula := cutLeft [false,false] index3254

private def index3256 : Formula × Formula := cutRight [false,false] index3254

private theorem indexEq3255 : cutSame index3255 := by
  decide +kernel

private def index3257 : Formula × Formula := cutLeft [false,false] index3256

private def index3258 : Formula × Formula := cutRight [false,false] index3256

private def index3259 : Formula × Formula := cutLeft [true] index3257

private def index3260 : Formula × Formula := cutRight [true] index3257

private theorem indexEq3259 : cutSame index3259 := by
  decide +kernel

private def index3261 : Formula × Formula := cutLeft [true] index3260

private def index3262 : Formula × Formula := cutRight [true] index3260

private theorem indexEq3261 : cutSame index3261 := by
  decide +kernel

private def index3263 : Formula × Formula := cutLeft [true] index3262

private def index3264 : Formula × Formula := cutRight [true] index3262

private theorem indexEq3263 : cutSame index3263 := by
  decide +kernel

private theorem indexEq3264 : cutSame index3264 := by
  decide +kernel

private theorem indexEq3262 : cutSame index3262 :=
  cutJoin [true] index3262 (by rfl) (by rfl) indexEq3263 indexEq3264

private theorem indexEq3260 : cutSame index3260 :=
  cutJoin [true] index3260 (by rfl) (by rfl) indexEq3261 indexEq3262

private theorem indexEq3257 : cutSame index3257 :=
  cutJoin [true] index3257 (by rfl) (by rfl) indexEq3259 indexEq3260

private theorem indexEq3258 : cutSame index3258 := by
  decide +kernel

private theorem indexEq3256 : cutSame index3256 :=
  cutJoin [false,false] index3256 (by rfl) (by rfl) indexEq3257 indexEq3258

private theorem indexEq3254 : cutSame index3254 :=
  cutJoin [false,false] index3254 (by rfl) (by rfl) indexEq3255 indexEq3256

private theorem indexEq3252 : cutSame index3252 :=
  cutJoin [false,false] index3252 (by rfl) (by rfl) indexEq3253 indexEq3254

private theorem indexEq3250 : cutSame index3250 :=
  cutJoin [false,false,true,false,false] index3250 (by rfl) (by rfl) indexEq3251 indexEq3252

private theorem indexEq3248 : cutSame index3248 :=
  cutJoin [false,false] index3248 (by rfl) (by rfl) indexEq3249 indexEq3250

private theorem indexEq3246 : cutSame index3246 :=
  cutJoin [false] index3246 (by rfl) (by rfl) indexEq3247 indexEq3248

private theorem indexEq3244 : cutSame index3244 :=
  cutJoin [true] index3244 (by rfl) (by rfl) indexEq3245 indexEq3246

private theorem indexEq3242 : cutSame index3242 :=
  cutJoin [true] index3242 (by rfl) (by rfl) indexEq3243 indexEq3244

private theorem indexEq3240 : cutSame index3240 :=
  cutJoin [true] index3240 (by rfl) (by rfl) indexEq3241 indexEq3242

private theorem indexEq3237 : cutSame index3237 :=
  cutJoin [true] index3237 (by rfl) (by rfl) indexEq3239 indexEq3240

private theorem indexEq3238 : cutSame index3238 := by
  decide +kernel

private theorem indexEq3236 : cutSame index3236 :=
  cutJoin [false,false] index3236 (by rfl) (by rfl) indexEq3237 indexEq3238

private theorem indexEq3234 : cutSame index3234 :=
  cutJoin [false,false] index3234 (by rfl) (by rfl) indexEq3235 indexEq3236

private theorem indexEq3232 : cutSame index3232 :=
  cutJoin [false,false] index3232 (by rfl) (by rfl) indexEq3233 indexEq3234

private theorem indexEq3230 : cutSame index3230 :=
  cutJoin [false,false,true,false,false] index3230 (by rfl) (by rfl) indexEq3231 indexEq3232

private theorem indexEq3228 : cutSame index3228 :=
  cutJoin [false,false] index3228 (by rfl) (by rfl) indexEq3229 indexEq3230

private theorem indexEq3226 : cutSame index3226 :=
  cutJoin [false,false] index3226 (by rfl) (by rfl) indexEq3227 indexEq3228

private theorem indexEq3224 : cutSame index3224 :=
  cutJoin [false,false] index3224 (by rfl) (by rfl) indexEq3225 indexEq3226

private theorem indexEq3221 : cutSame index3221 :=
  cutJoin [false,true,false,false,true,false,false] index3221 (by rfl) (by rfl) indexEq3223 indexEq3224

private theorem indexEq3222 : cutSame index3222 := by
  decide +kernel

private theorem indexEq3219 : cutSame index3219 :=
  cutJoin [false,true,false,false,true,false,false] index3219 (by rfl) (by rfl) indexEq3221 indexEq3222

private theorem indexEq3220 : cutSame index3220 := by
  decide +kernel

private theorem indexEq3218 : cutSame index3218 :=
  cutJoin [false,false] index3218 (by rfl) (by rfl) indexEq3219 indexEq3220

private theorem indexEq3215 : cutSame index3215 :=
  cutJoin [false,true,false,false,true,false,false] index3215 (by rfl) (by rfl) indexEq3217 indexEq3218

private def index3265 : Formula × Formula := cutLeft [false,false,true] index3216

private def index3266 : Formula × Formula := cutRight [false,false,true] index3216

private theorem indexEq3265 : cutSame index3265 := by
  decide +kernel

private def index3267 : Formula × Formula := cutLeft [false,false] index3266

private def index3268 : Formula × Formula := cutRight [false,false] index3266

private theorem indexEq3267 : cutSame index3267 := by
  decide +kernel

private def index3269 : Formula × Formula := cutLeft [false,false,true] index3268

private def index3270 : Formula × Formula := cutRight [false,false,true] index3268

private theorem indexEq3269 : cutSame index3269 := by
  decide +kernel

private def index3271 : Formula × Formula := cutLeft [false,false] index3270

private def index3272 : Formula × Formula := cutRight [false,false] index3270

private def index3273 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3271

private def index3274 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3271

private theorem indexEq3273 : cutSame index3273 := by
  decide +kernel

private def index3275 : Formula × Formula := cutLeft [false,false] index3274

private def index3276 : Formula × Formula := cutRight [false,false] index3274

private def index3277 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3275

private def index3278 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3275

private def index3279 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3277

private def index3280 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3277

private def index3281 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3279

private def index3282 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3279

private theorem indexEq3281 : cutSame index3281 := by
  decide +kernel

private def index3283 : Formula × Formula := cutLeft [false,false] index3282

private def index3284 : Formula × Formula := cutRight [false,false] index3282

private theorem indexEq3283 : cutSame index3283 := by
  decide +kernel

private def index3285 : Formula × Formula := cutLeft [false,false] index3284

private def index3286 : Formula × Formula := cutRight [false,false] index3284

private theorem indexEq3285 : cutSame index3285 := by
  decide +kernel

private def index3287 : Formula × Formula := cutLeft [false,false] index3286

private def index3288 : Formula × Formula := cutRight [false,false] index3286

private theorem indexEq3287 : cutSame index3287 := by
  decide +kernel

private def index3289 : Formula × Formula := cutLeft [false,false,true,false,false] index3288

private def index3290 : Formula × Formula := cutRight [false,false,true,false,false] index3288

private theorem indexEq3289 : cutSame index3289 := by
  decide +kernel

private def index3291 : Formula × Formula := cutLeft [false,false] index3290

private def index3292 : Formula × Formula := cutRight [false,false] index3290

private theorem indexEq3291 : cutSame index3291 := by
  decide +kernel

private def index3293 : Formula × Formula := cutLeft [false,false] index3292

private def index3294 : Formula × Formula := cutRight [false,false] index3292

private theorem indexEq3293 : cutSame index3293 := by
  decide +kernel

private def index3295 : Formula × Formula := cutLeft [false,false] index3294

private def index3296 : Formula × Formula := cutRight [false,false] index3294

private def index3297 : Formula × Formula := cutLeft [true] index3295

private def index3298 : Formula × Formula := cutRight [true] index3295

private theorem indexEq3297 : cutSame index3297 := by
  decide +kernel

private def index3299 : Formula × Formula := cutLeft [true] index3298

private def index3300 : Formula × Formula := cutRight [true] index3298

private theorem indexEq3299 : cutSame index3299 := by
  decide +kernel

private def index3301 : Formula × Formula := cutLeft [true] index3300

private def index3302 : Formula × Formula := cutRight [true] index3300

private theorem indexEq3301 : cutSame index3301 := by
  decide +kernel

private def index3303 : Formula × Formula := cutLeft [true] index3302

private def index3304 : Formula × Formula := cutRight [true] index3302

private theorem indexEq3303 : cutSame index3303 := by
  decide +kernel

private def index3305 : Formula × Formula := cutLeft [false] index3304

private def index3306 : Formula × Formula := cutRight [false] index3304

private theorem indexEq3305 : cutSame index3305 := by
  decide +kernel

private def index3307 : Formula × Formula := cutLeft [false,false] index3306

private def index3308 : Formula × Formula := cutRight [false,false] index3306

private theorem indexEq3307 : cutSame index3307 := by
  decide +kernel

private def index3309 : Formula × Formula := cutLeft [false,false,true,false,false] index3308

private def index3310 : Formula × Formula := cutRight [false,false,true,false,false] index3308

private theorem indexEq3309 : cutSame index3309 := by
  decide +kernel

private def index3311 : Formula × Formula := cutLeft [false,false] index3310

private def index3312 : Formula × Formula := cutRight [false,false] index3310

private theorem indexEq3311 : cutSame index3311 := by
  decide +kernel

private def index3313 : Formula × Formula := cutLeft [false,false] index3312

private def index3314 : Formula × Formula := cutRight [false,false] index3312

private theorem indexEq3313 : cutSame index3313 := by
  decide +kernel

private def index3315 : Formula × Formula := cutLeft [false,false] index3314

private def index3316 : Formula × Formula := cutRight [false,false] index3314

private def index3317 : Formula × Formula := cutLeft [true] index3315

private def index3318 : Formula × Formula := cutRight [true] index3315

private theorem indexEq3317 : cutSame index3317 := by
  decide +kernel

private def index3319 : Formula × Formula := cutLeft [true] index3318

private def index3320 : Formula × Formula := cutRight [true] index3318

private theorem indexEq3319 : cutSame index3319 := by
  decide +kernel

private def index3321 : Formula × Formula := cutLeft [true] index3320

private def index3322 : Formula × Formula := cutRight [true] index3320

private theorem indexEq3321 : cutSame index3321 := by
  decide +kernel

private theorem indexEq3322 : cutSame index3322 := by
  decide +kernel

private theorem indexEq3320 : cutSame index3320 :=
  cutJoin [true] index3320 (by rfl) (by rfl) indexEq3321 indexEq3322

private theorem indexEq3318 : cutSame index3318 :=
  cutJoin [true] index3318 (by rfl) (by rfl) indexEq3319 indexEq3320

private theorem indexEq3315 : cutSame index3315 :=
  cutJoin [true] index3315 (by rfl) (by rfl) indexEq3317 indexEq3318

private theorem indexEq3316 : cutSame index3316 := by
  decide +kernel

private theorem indexEq3314 : cutSame index3314 :=
  cutJoin [false,false] index3314 (by rfl) (by rfl) indexEq3315 indexEq3316

private theorem indexEq3312 : cutSame index3312 :=
  cutJoin [false,false] index3312 (by rfl) (by rfl) indexEq3313 indexEq3314

private theorem indexEq3310 : cutSame index3310 :=
  cutJoin [false,false] index3310 (by rfl) (by rfl) indexEq3311 indexEq3312

private theorem indexEq3308 : cutSame index3308 :=
  cutJoin [false,false,true,false,false] index3308 (by rfl) (by rfl) indexEq3309 indexEq3310

private theorem indexEq3306 : cutSame index3306 :=
  cutJoin [false,false] index3306 (by rfl) (by rfl) indexEq3307 indexEq3308

private theorem indexEq3304 : cutSame index3304 :=
  cutJoin [false] index3304 (by rfl) (by rfl) indexEq3305 indexEq3306

private theorem indexEq3302 : cutSame index3302 :=
  cutJoin [true] index3302 (by rfl) (by rfl) indexEq3303 indexEq3304

private theorem indexEq3300 : cutSame index3300 :=
  cutJoin [true] index3300 (by rfl) (by rfl) indexEq3301 indexEq3302

private theorem indexEq3298 : cutSame index3298 :=
  cutJoin [true] index3298 (by rfl) (by rfl) indexEq3299 indexEq3300

private theorem indexEq3295 : cutSame index3295 :=
  cutJoin [true] index3295 (by rfl) (by rfl) indexEq3297 indexEq3298

private theorem indexEq3296 : cutSame index3296 := by
  decide +kernel

private theorem indexEq3294 : cutSame index3294 :=
  cutJoin [false,false] index3294 (by rfl) (by rfl) indexEq3295 indexEq3296

private theorem indexEq3292 : cutSame index3292 :=
  cutJoin [false,false] index3292 (by rfl) (by rfl) indexEq3293 indexEq3294

private theorem indexEq3290 : cutSame index3290 :=
  cutJoin [false,false] index3290 (by rfl) (by rfl) indexEq3291 indexEq3292

private theorem indexEq3288 : cutSame index3288 :=
  cutJoin [false,false,true,false,false] index3288 (by rfl) (by rfl) indexEq3289 indexEq3290

private theorem indexEq3286 : cutSame index3286 :=
  cutJoin [false,false] index3286 (by rfl) (by rfl) indexEq3287 indexEq3288

private theorem indexEq3284 : cutSame index3284 :=
  cutJoin [false,false] index3284 (by rfl) (by rfl) indexEq3285 indexEq3286

private theorem indexEq3282 : cutSame index3282 :=
  cutJoin [false,false] index3282 (by rfl) (by rfl) indexEq3283 indexEq3284

private theorem indexEq3279 : cutSame index3279 :=
  cutJoin [false,true,false,false,true,false,false] index3279 (by rfl) (by rfl) indexEq3281 indexEq3282

private theorem indexEq3280 : cutSame index3280 := by
  decide +kernel

private theorem indexEq3277 : cutSame index3277 :=
  cutJoin [false,true,false,false,true,false,false] index3277 (by rfl) (by rfl) indexEq3279 indexEq3280

private def index3323 : Formula × Formula := cutLeft [false,false] index3278

private def index3324 : Formula × Formula := cutRight [false,false] index3278

private def index3325 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3323

private def index3326 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3323

private theorem indexEq3325 : cutSame index3325 := by
  decide +kernel

private def index3327 : Formula × Formula := cutLeft [false,false] index3326

private def index3328 : Formula × Formula := cutRight [false,false] index3326

private def index3329 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3327

private def index3330 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3327

private def index3331 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3329

private def index3332 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3329

private theorem indexEq3331 : cutSame index3331 := by
  decide +kernel

private def index3333 : Formula × Formula := cutLeft [false,false] index3332

private def index3334 : Formula × Formula := cutRight [false,false] index3332

private theorem indexEq3333 : cutSame index3333 := by
  decide +kernel

private def index3335 : Formula × Formula := cutLeft [false,false] index3334

private def index3336 : Formula × Formula := cutRight [false,false] index3334

private theorem indexEq3335 : cutSame index3335 := by
  decide +kernel

private def index3337 : Formula × Formula := cutLeft [false,false] index3336

private def index3338 : Formula × Formula := cutRight [false,false] index3336

private theorem indexEq3337 : cutSame index3337 := by
  decide +kernel

private def index3339 : Formula × Formula := cutLeft [false,false,true,false,false] index3338

private def index3340 : Formula × Formula := cutRight [false,false,true,false,false] index3338

private theorem indexEq3339 : cutSame index3339 := by
  decide +kernel

private def index3341 : Formula × Formula := cutLeft [false,false] index3340

private def index3342 : Formula × Formula := cutRight [false,false] index3340

private theorem indexEq3341 : cutSame index3341 := by
  decide +kernel

private def index3343 : Formula × Formula := cutLeft [false,false] index3342

private def index3344 : Formula × Formula := cutRight [false,false] index3342

private theorem indexEq3343 : cutSame index3343 := by
  decide +kernel

private def index3345 : Formula × Formula := cutLeft [false,false] index3344

private def index3346 : Formula × Formula := cutRight [false,false] index3344

private def index3347 : Formula × Formula := cutLeft [true] index3345

private def index3348 : Formula × Formula := cutRight [true] index3345

private theorem indexEq3347 : cutSame index3347 := by
  decide +kernel

private def index3349 : Formula × Formula := cutLeft [true] index3348

private def index3350 : Formula × Formula := cutRight [true] index3348

private theorem indexEq3349 : cutSame index3349 := by
  decide +kernel

private def index3351 : Formula × Formula := cutLeft [true] index3350

private def index3352 : Formula × Formula := cutRight [true] index3350

private theorem indexEq3351 : cutSame index3351 := by
  decide +kernel

private def index3353 : Formula × Formula := cutLeft [true] index3352

private def index3354 : Formula × Formula := cutRight [true] index3352

private theorem indexEq3353 : cutSame index3353 := by
  decide +kernel

private def index3355 : Formula × Formula := cutLeft [false] index3354

private def index3356 : Formula × Formula := cutRight [false] index3354

private theorem indexEq3355 : cutSame index3355 := by
  decide +kernel

private def index3357 : Formula × Formula := cutLeft [false,false] index3356

private def index3358 : Formula × Formula := cutRight [false,false] index3356

private theorem indexEq3357 : cutSame index3357 := by
  decide +kernel

private def index3359 : Formula × Formula := cutLeft [false,false,true,false,false] index3358

private def index3360 : Formula × Formula := cutRight [false,false,true,false,false] index3358

private theorem indexEq3359 : cutSame index3359 := by
  decide +kernel

private def index3361 : Formula × Formula := cutLeft [false,false] index3360

private def index3362 : Formula × Formula := cutRight [false,false] index3360

private theorem indexEq3361 : cutSame index3361 := by
  decide +kernel

private def index3363 : Formula × Formula := cutLeft [false,false] index3362

private def index3364 : Formula × Formula := cutRight [false,false] index3362

private theorem indexEq3363 : cutSame index3363 := by
  decide +kernel

private def index3365 : Formula × Formula := cutLeft [false,false] index3364

private def index3366 : Formula × Formula := cutRight [false,false] index3364

private def index3367 : Formula × Formula := cutLeft [true] index3365

private def index3368 : Formula × Formula := cutRight [true] index3365

private theorem indexEq3367 : cutSame index3367 := by
  decide +kernel

private def index3369 : Formula × Formula := cutLeft [true] index3368

private def index3370 : Formula × Formula := cutRight [true] index3368

private theorem indexEq3369 : cutSame index3369 := by
  decide +kernel

private def index3371 : Formula × Formula := cutLeft [true] index3370

private def index3372 : Formula × Formula := cutRight [true] index3370

private theorem indexEq3371 : cutSame index3371 := by
  decide +kernel

private theorem indexEq3372 : cutSame index3372 := by
  decide +kernel

private theorem indexEq3370 : cutSame index3370 :=
  cutJoin [true] index3370 (by rfl) (by rfl) indexEq3371 indexEq3372

private theorem indexEq3368 : cutSame index3368 :=
  cutJoin [true] index3368 (by rfl) (by rfl) indexEq3369 indexEq3370

private theorem indexEq3365 : cutSame index3365 :=
  cutJoin [true] index3365 (by rfl) (by rfl) indexEq3367 indexEq3368

private theorem indexEq3366 : cutSame index3366 := by
  decide +kernel

private theorem indexEq3364 : cutSame index3364 :=
  cutJoin [false,false] index3364 (by rfl) (by rfl) indexEq3365 indexEq3366

private theorem indexEq3362 : cutSame index3362 :=
  cutJoin [false,false] index3362 (by rfl) (by rfl) indexEq3363 indexEq3364

private theorem indexEq3360 : cutSame index3360 :=
  cutJoin [false,false] index3360 (by rfl) (by rfl) indexEq3361 indexEq3362

private theorem indexEq3358 : cutSame index3358 :=
  cutJoin [false,false,true,false,false] index3358 (by rfl) (by rfl) indexEq3359 indexEq3360

private theorem indexEq3356 : cutSame index3356 :=
  cutJoin [false,false] index3356 (by rfl) (by rfl) indexEq3357 indexEq3358

private theorem indexEq3354 : cutSame index3354 :=
  cutJoin [false] index3354 (by rfl) (by rfl) indexEq3355 indexEq3356

private theorem indexEq3352 : cutSame index3352 :=
  cutJoin [true] index3352 (by rfl) (by rfl) indexEq3353 indexEq3354

private theorem indexEq3350 : cutSame index3350 :=
  cutJoin [true] index3350 (by rfl) (by rfl) indexEq3351 indexEq3352

private theorem indexEq3348 : cutSame index3348 :=
  cutJoin [true] index3348 (by rfl) (by rfl) indexEq3349 indexEq3350

private theorem indexEq3345 : cutSame index3345 :=
  cutJoin [true] index3345 (by rfl) (by rfl) indexEq3347 indexEq3348

private theorem indexEq3346 : cutSame index3346 := by
  decide +kernel

private theorem indexEq3344 : cutSame index3344 :=
  cutJoin [false,false] index3344 (by rfl) (by rfl) indexEq3345 indexEq3346

private theorem indexEq3342 : cutSame index3342 :=
  cutJoin [false,false] index3342 (by rfl) (by rfl) indexEq3343 indexEq3344

private theorem indexEq3340 : cutSame index3340 :=
  cutJoin [false,false] index3340 (by rfl) (by rfl) indexEq3341 indexEq3342

private theorem indexEq3338 : cutSame index3338 :=
  cutJoin [false,false,true,false,false] index3338 (by rfl) (by rfl) indexEq3339 indexEq3340

private theorem indexEq3336 : cutSame index3336 :=
  cutJoin [false,false] index3336 (by rfl) (by rfl) indexEq3337 indexEq3338

private theorem indexEq3334 : cutSame index3334 :=
  cutJoin [false,false] index3334 (by rfl) (by rfl) indexEq3335 indexEq3336

private theorem indexEq3332 : cutSame index3332 :=
  cutJoin [false,false] index3332 (by rfl) (by rfl) indexEq3333 indexEq3334

private theorem indexEq3329 : cutSame index3329 :=
  cutJoin [false,true,false,false,true,false,false] index3329 (by rfl) (by rfl) indexEq3331 indexEq3332

private def index3373 : Formula × Formula := cutLeft [false,false] index3330

private def index3374 : Formula × Formula := cutRight [false,false] index3330

private theorem indexEq3373 : cutSame index3373 := by
  decide +kernel

private def index3375 : Formula × Formula := cutLeft [false,false] index3374

private def index3376 : Formula × Formula := cutRight [false,false] index3374

private theorem indexEq3375 : cutSame index3375 := by
  decide +kernel

private def index3377 : Formula × Formula := cutLeft [false,false] index3376

private def index3378 : Formula × Formula := cutRight [false,false] index3376

private theorem indexEq3377 : cutSame index3377 := by
  decide +kernel

private def index3379 : Formula × Formula := cutLeft [false,false,true,false,false] index3378

private def index3380 : Formula × Formula := cutRight [false,false,true,false,false] index3378

private theorem indexEq3379 : cutSame index3379 := by
  decide +kernel

private def index3381 : Formula × Formula := cutLeft [false,false] index3380

private def index3382 : Formula × Formula := cutRight [false,false] index3380

private theorem indexEq3381 : cutSame index3381 := by
  decide +kernel

private def index3383 : Formula × Formula := cutLeft [false,false] index3382

private def index3384 : Formula × Formula := cutRight [false,false] index3382

private theorem indexEq3383 : cutSame index3383 := by
  decide +kernel

private def index3385 : Formula × Formula := cutLeft [false,false] index3384

private def index3386 : Formula × Formula := cutRight [false,false] index3384

private def index3387 : Formula × Formula := cutLeft [true] index3385

private def index3388 : Formula × Formula := cutRight [true] index3385

private theorem indexEq3387 : cutSame index3387 := by
  decide +kernel

private def index3389 : Formula × Formula := cutLeft [true] index3388

private def index3390 : Formula × Formula := cutRight [true] index3388

private theorem indexEq3389 : cutSame index3389 := by
  decide +kernel

private def index3391 : Formula × Formula := cutLeft [true] index3390

private def index3392 : Formula × Formula := cutRight [true] index3390

private theorem indexEq3391 : cutSame index3391 := by
  decide +kernel

private theorem indexEq3392 : cutSame index3392 := by
  decide +kernel

private theorem indexEq3390 : cutSame index3390 :=
  cutJoin [true] index3390 (by rfl) (by rfl) indexEq3391 indexEq3392

private theorem indexEq3388 : cutSame index3388 :=
  cutJoin [true] index3388 (by rfl) (by rfl) indexEq3389 indexEq3390

private theorem indexEq3385 : cutSame index3385 :=
  cutJoin [true] index3385 (by rfl) (by rfl) indexEq3387 indexEq3388

private theorem indexEq3386 : cutSame index3386 := by
  decide +kernel

private theorem indexEq3384 : cutSame index3384 :=
  cutJoin [false,false] index3384 (by rfl) (by rfl) indexEq3385 indexEq3386

private theorem indexEq3382 : cutSame index3382 :=
  cutJoin [false,false] index3382 (by rfl) (by rfl) indexEq3383 indexEq3384

private theorem indexEq3380 : cutSame index3380 :=
  cutJoin [false,false] index3380 (by rfl) (by rfl) indexEq3381 indexEq3382

private theorem indexEq3378 : cutSame index3378 :=
  cutJoin [false,false,true,false,false] index3378 (by rfl) (by rfl) indexEq3379 indexEq3380

private theorem indexEq3376 : cutSame index3376 :=
  cutJoin [false,false] index3376 (by rfl) (by rfl) indexEq3377 indexEq3378

private theorem indexEq3374 : cutSame index3374 :=
  cutJoin [false,false] index3374 (by rfl) (by rfl) indexEq3375 indexEq3376

private theorem indexEq3330 : cutSame index3330 :=
  cutJoin [false,false] index3330 (by rfl) (by rfl) indexEq3373 indexEq3374

private theorem indexEq3327 : cutSame index3327 :=
  cutJoin [false,true,false,false,true,false,false] index3327 (by rfl) (by rfl) indexEq3329 indexEq3330

private theorem indexEq3328 : cutSame index3328 := by
  decide +kernel

private theorem indexEq3326 : cutSame index3326 :=
  cutJoin [false,false] index3326 (by rfl) (by rfl) indexEq3327 indexEq3328

private theorem indexEq3323 : cutSame index3323 :=
  cutJoin [false,true,false,false,true,false,false] index3323 (by rfl) (by rfl) indexEq3325 indexEq3326

private def index3393 : Formula × Formula := cutLeft [false,false] index3324

private def index3394 : Formula × Formula := cutRight [false,false] index3324

private theorem indexEq3393 : cutSame index3393 := by
  decide +kernel

private def index3395 : Formula × Formula := cutLeft [false,false] index3394

private def index3396 : Formula × Formula := cutRight [false,false] index3394

private theorem indexEq3395 : cutSame index3395 := by
  decide +kernel

private def index3397 : Formula × Formula := cutLeft [false,false,true,false,false] index3396

private def index3398 : Formula × Formula := cutRight [false,false,true,false,false] index3396

private theorem indexEq3397 : cutSame index3397 := by
  decide +kernel

private def index3399 : Formula × Formula := cutLeft [false,false] index3398

private def index3400 : Formula × Formula := cutRight [false,false] index3398

private theorem indexEq3399 : cutSame index3399 := by
  decide +kernel

private def index3401 : Formula × Formula := cutLeft [false,false] index3400

private def index3402 : Formula × Formula := cutRight [false,false] index3400

private theorem indexEq3401 : cutSame index3401 := by
  decide +kernel

private def index3403 : Formula × Formula := cutLeft [false,false] index3402

private def index3404 : Formula × Formula := cutRight [false,false] index3402

private def index3405 : Formula × Formula := cutLeft [true] index3403

private def index3406 : Formula × Formula := cutRight [true] index3403

private theorem indexEq3405 : cutSame index3405 := by
  decide +kernel

private def index3407 : Formula × Formula := cutLeft [true] index3406

private def index3408 : Formula × Formula := cutRight [true] index3406

private theorem indexEq3407 : cutSame index3407 := by
  decide +kernel

private def index3409 : Formula × Formula := cutLeft [true] index3408

private def index3410 : Formula × Formula := cutRight [true] index3408

private theorem indexEq3409 : cutSame index3409 := by
  decide +kernel

private def index3411 : Formula × Formula := cutLeft [true] index3410

private def index3412 : Formula × Formula := cutRight [true] index3410

private theorem indexEq3411 : cutSame index3411 := by
  decide +kernel

private def index3413 : Formula × Formula := cutLeft [false] index3412

private def index3414 : Formula × Formula := cutRight [false] index3412

private theorem indexEq3413 : cutSame index3413 := by
  decide +kernel

private def index3415 : Formula × Formula := cutLeft [false,false] index3414

private def index3416 : Formula × Formula := cutRight [false,false] index3414

private theorem indexEq3415 : cutSame index3415 := by
  decide +kernel

private def index3417 : Formula × Formula := cutLeft [false,false,true,false,false] index3416

private def index3418 : Formula × Formula := cutRight [false,false,true,false,false] index3416

private theorem indexEq3417 : cutSame index3417 := by
  decide +kernel

private def index3419 : Formula × Formula := cutLeft [false,false] index3418

private def index3420 : Formula × Formula := cutRight [false,false] index3418

private theorem indexEq3419 : cutSame index3419 := by
  decide +kernel

private def index3421 : Formula × Formula := cutLeft [false,false] index3420

private def index3422 : Formula × Formula := cutRight [false,false] index3420

private theorem indexEq3421 : cutSame index3421 := by
  decide +kernel

private def index3423 : Formula × Formula := cutLeft [false,false] index3422

private def index3424 : Formula × Formula := cutRight [false,false] index3422

private def index3425 : Formula × Formula := cutLeft [true] index3423

private def index3426 : Formula × Formula := cutRight [true] index3423

private theorem indexEq3425 : cutSame index3425 := by
  decide +kernel

private def index3427 : Formula × Formula := cutLeft [true] index3426

private def index3428 : Formula × Formula := cutRight [true] index3426

private theorem indexEq3427 : cutSame index3427 := by
  decide +kernel

private def index3429 : Formula × Formula := cutLeft [true] index3428

private def index3430 : Formula × Formula := cutRight [true] index3428

private theorem indexEq3429 : cutSame index3429 := by
  decide +kernel

private theorem indexEq3430 : cutSame index3430 := by
  decide +kernel

private theorem indexEq3428 : cutSame index3428 :=
  cutJoin [true] index3428 (by rfl) (by rfl) indexEq3429 indexEq3430

private theorem indexEq3426 : cutSame index3426 :=
  cutJoin [true] index3426 (by rfl) (by rfl) indexEq3427 indexEq3428

private theorem indexEq3423 : cutSame index3423 :=
  cutJoin [true] index3423 (by rfl) (by rfl) indexEq3425 indexEq3426

private theorem indexEq3424 : cutSame index3424 := by
  decide +kernel

private theorem indexEq3422 : cutSame index3422 :=
  cutJoin [false,false] index3422 (by rfl) (by rfl) indexEq3423 indexEq3424

private theorem indexEq3420 : cutSame index3420 :=
  cutJoin [false,false] index3420 (by rfl) (by rfl) indexEq3421 indexEq3422

private theorem indexEq3418 : cutSame index3418 :=
  cutJoin [false,false] index3418 (by rfl) (by rfl) indexEq3419 indexEq3420

private theorem indexEq3416 : cutSame index3416 :=
  cutJoin [false,false,true,false,false] index3416 (by rfl) (by rfl) indexEq3417 indexEq3418

private theorem indexEq3414 : cutSame index3414 :=
  cutJoin [false,false] index3414 (by rfl) (by rfl) indexEq3415 indexEq3416

private theorem indexEq3412 : cutSame index3412 :=
  cutJoin [false] index3412 (by rfl) (by rfl) indexEq3413 indexEq3414

private theorem indexEq3410 : cutSame index3410 :=
  cutJoin [true] index3410 (by rfl) (by rfl) indexEq3411 indexEq3412

private theorem indexEq3408 : cutSame index3408 :=
  cutJoin [true] index3408 (by rfl) (by rfl) indexEq3409 indexEq3410

private theorem indexEq3406 : cutSame index3406 :=
  cutJoin [true] index3406 (by rfl) (by rfl) indexEq3407 indexEq3408

private theorem indexEq3403 : cutSame index3403 :=
  cutJoin [true] index3403 (by rfl) (by rfl) indexEq3405 indexEq3406

private theorem indexEq3404 : cutSame index3404 := by
  decide +kernel

private theorem indexEq3402 : cutSame index3402 :=
  cutJoin [false,false] index3402 (by rfl) (by rfl) indexEq3403 indexEq3404

private theorem indexEq3400 : cutSame index3400 :=
  cutJoin [false,false] index3400 (by rfl) (by rfl) indexEq3401 indexEq3402

private theorem indexEq3398 : cutSame index3398 :=
  cutJoin [false,false] index3398 (by rfl) (by rfl) indexEq3399 indexEq3400

private theorem indexEq3396 : cutSame index3396 :=
  cutJoin [false,false,true,false,false] index3396 (by rfl) (by rfl) indexEq3397 indexEq3398

private theorem indexEq3394 : cutSame index3394 :=
  cutJoin [false,false] index3394 (by rfl) (by rfl) indexEq3395 indexEq3396

private theorem indexEq3324 : cutSame index3324 :=
  cutJoin [false,false] index3324 (by rfl) (by rfl) indexEq3393 indexEq3394

private theorem indexEq3278 : cutSame index3278 :=
  cutJoin [false,false] index3278 (by rfl) (by rfl) indexEq3323 indexEq3324

private theorem indexEq3275 : cutSame index3275 :=
  cutJoin [false,true,false,false,true,false,false] index3275 (by rfl) (by rfl) indexEq3277 indexEq3278

private theorem indexEq3276 : cutSame index3276 := by
  decide +kernel

private theorem indexEq3274 : cutSame index3274 :=
  cutJoin [false,false] index3274 (by rfl) (by rfl) indexEq3275 indexEq3276

private theorem indexEq3271 : cutSame index3271 :=
  cutJoin [false,true,false,false,true,false,false] index3271 (by rfl) (by rfl) indexEq3273 indexEq3274

private def index3431 : Formula × Formula := cutLeft [false,false,true,false,false,true,false,false] index3272

private def index3432 : Formula × Formula := cutRight [false,false,true,false,false,true,false,false] index3272

private theorem indexEq3431 : cutSame index3431 := by
  decide +kernel

private def index3433 : Formula × Formula := cutLeft [false,false] index3432

private def index3434 : Formula × Formula := cutRight [false,false] index3432

private def index3435 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3433

private def index3436 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3433

private theorem indexEq3435 : cutSame index3435 := by
  decide +kernel

private def index3437 : Formula × Formula := cutLeft [false,false] index3436

private def index3438 : Formula × Formula := cutRight [false,false] index3436

private def index3439 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3437

private def index3440 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3437

private def index3441 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3439

private def index3442 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3439

private def index3443 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3441

private def index3444 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3441

private def index3445 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3443

private def index3446 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3443

private theorem indexEq3445 : cutSame index3445 := by
  decide +kernel

private def index3447 : Formula × Formula := cutLeft [false,false] index3446

private def index3448 : Formula × Formula := cutRight [false,false] index3446

private theorem indexEq3447 : cutSame index3447 := by
  decide +kernel

private def index3449 : Formula × Formula := cutLeft [false,false] index3448

private def index3450 : Formula × Formula := cutRight [false,false] index3448

private theorem indexEq3449 : cutSame index3449 := by
  decide +kernel

private def index3451 : Formula × Formula := cutLeft [false,false] index3450

private def index3452 : Formula × Formula := cutRight [false,false] index3450

private theorem indexEq3451 : cutSame index3451 := by
  decide +kernel

private def index3453 : Formula × Formula := cutLeft [false,false,true,false,false] index3452

private def index3454 : Formula × Formula := cutRight [false,false,true,false,false] index3452

private theorem indexEq3453 : cutSame index3453 := by
  decide +kernel

private def index3455 : Formula × Formula := cutLeft [false,false] index3454

private def index3456 : Formula × Formula := cutRight [false,false] index3454

private theorem indexEq3455 : cutSame index3455 := by
  decide +kernel

private def index3457 : Formula × Formula := cutLeft [false,false] index3456

private def index3458 : Formula × Formula := cutRight [false,false] index3456

private theorem indexEq3457 : cutSame index3457 := by
  decide +kernel

private def index3459 : Formula × Formula := cutLeft [false,false] index3458

private def index3460 : Formula × Formula := cutRight [false,false] index3458

private def index3461 : Formula × Formula := cutLeft [true] index3459

private def index3462 : Formula × Formula := cutRight [true] index3459

private theorem indexEq3461 : cutSame index3461 := by
  decide +kernel

private def index3463 : Formula × Formula := cutLeft [true] index3462

private def index3464 : Formula × Formula := cutRight [true] index3462

private theorem indexEq3463 : cutSame index3463 := by
  decide +kernel

private def index3465 : Formula × Formula := cutLeft [true] index3464

private def index3466 : Formula × Formula := cutRight [true] index3464

private theorem indexEq3465 : cutSame index3465 := by
  decide +kernel

private def index3467 : Formula × Formula := cutLeft [true] index3466

private def index3468 : Formula × Formula := cutRight [true] index3466

private theorem indexEq3467 : cutSame index3467 := by
  decide +kernel

private def index3469 : Formula × Formula := cutLeft [false] index3468

private def index3470 : Formula × Formula := cutRight [false] index3468

private theorem indexEq3469 : cutSame index3469 := by
  decide +kernel

private def index3471 : Formula × Formula := cutLeft [false,false] index3470

private def index3472 : Formula × Formula := cutRight [false,false] index3470

private theorem indexEq3471 : cutSame index3471 := by
  decide +kernel

private def index3473 : Formula × Formula := cutLeft [false,false,true,false,false] index3472

private def index3474 : Formula × Formula := cutRight [false,false,true,false,false] index3472

private theorem indexEq3473 : cutSame index3473 := by
  decide +kernel

private def index3475 : Formula × Formula := cutLeft [false,false] index3474

private def index3476 : Formula × Formula := cutRight [false,false] index3474

private theorem indexEq3475 : cutSame index3475 := by
  decide +kernel

private def index3477 : Formula × Formula := cutLeft [false,false] index3476

private def index3478 : Formula × Formula := cutRight [false,false] index3476

private theorem indexEq3477 : cutSame index3477 := by
  decide +kernel

private def index3479 : Formula × Formula := cutLeft [false,false] index3478

private def index3480 : Formula × Formula := cutRight [false,false] index3478

private def index3481 : Formula × Formula := cutLeft [true] index3479

private def index3482 : Formula × Formula := cutRight [true] index3479

private theorem indexEq3481 : cutSame index3481 := by
  decide +kernel

private def index3483 : Formula × Formula := cutLeft [true] index3482

private def index3484 : Formula × Formula := cutRight [true] index3482

private theorem indexEq3483 : cutSame index3483 := by
  decide +kernel

private def index3485 : Formula × Formula := cutLeft [true] index3484

private def index3486 : Formula × Formula := cutRight [true] index3484

private theorem indexEq3485 : cutSame index3485 := by
  decide +kernel

private theorem indexEq3486 : cutSame index3486 := by
  decide +kernel

private theorem indexEq3484 : cutSame index3484 :=
  cutJoin [true] index3484 (by rfl) (by rfl) indexEq3485 indexEq3486

private theorem indexEq3482 : cutSame index3482 :=
  cutJoin [true] index3482 (by rfl) (by rfl) indexEq3483 indexEq3484

private theorem indexEq3479 : cutSame index3479 :=
  cutJoin [true] index3479 (by rfl) (by rfl) indexEq3481 indexEq3482

private theorem indexEq3480 : cutSame index3480 := by
  decide +kernel

private theorem indexEq3478 : cutSame index3478 :=
  cutJoin [false,false] index3478 (by rfl) (by rfl) indexEq3479 indexEq3480

private theorem indexEq3476 : cutSame index3476 :=
  cutJoin [false,false] index3476 (by rfl) (by rfl) indexEq3477 indexEq3478

private theorem indexEq3474 : cutSame index3474 :=
  cutJoin [false,false] index3474 (by rfl) (by rfl) indexEq3475 indexEq3476

private theorem indexEq3472 : cutSame index3472 :=
  cutJoin [false,false,true,false,false] index3472 (by rfl) (by rfl) indexEq3473 indexEq3474

private theorem indexEq3470 : cutSame index3470 :=
  cutJoin [false,false] index3470 (by rfl) (by rfl) indexEq3471 indexEq3472

private theorem indexEq3468 : cutSame index3468 :=
  cutJoin [false] index3468 (by rfl) (by rfl) indexEq3469 indexEq3470

private theorem indexEq3466 : cutSame index3466 :=
  cutJoin [true] index3466 (by rfl) (by rfl) indexEq3467 indexEq3468

private theorem indexEq3464 : cutSame index3464 :=
  cutJoin [true] index3464 (by rfl) (by rfl) indexEq3465 indexEq3466

private theorem indexEq3462 : cutSame index3462 :=
  cutJoin [true] index3462 (by rfl) (by rfl) indexEq3463 indexEq3464

private theorem indexEq3459 : cutSame index3459 :=
  cutJoin [true] index3459 (by rfl) (by rfl) indexEq3461 indexEq3462

private theorem indexEq3460 : cutSame index3460 := by
  decide +kernel

private theorem indexEq3458 : cutSame index3458 :=
  cutJoin [false,false] index3458 (by rfl) (by rfl) indexEq3459 indexEq3460

private theorem indexEq3456 : cutSame index3456 :=
  cutJoin [false,false] index3456 (by rfl) (by rfl) indexEq3457 indexEq3458

private theorem indexEq3454 : cutSame index3454 :=
  cutJoin [false,false] index3454 (by rfl) (by rfl) indexEq3455 indexEq3456

private theorem indexEq3452 : cutSame index3452 :=
  cutJoin [false,false,true,false,false] index3452 (by rfl) (by rfl) indexEq3453 indexEq3454

private theorem indexEq3450 : cutSame index3450 :=
  cutJoin [false,false] index3450 (by rfl) (by rfl) indexEq3451 indexEq3452

private theorem indexEq3448 : cutSame index3448 :=
  cutJoin [false,false] index3448 (by rfl) (by rfl) indexEq3449 indexEq3450

private theorem indexEq3446 : cutSame index3446 :=
  cutJoin [false,false] index3446 (by rfl) (by rfl) indexEq3447 indexEq3448

private theorem indexEq3443 : cutSame index3443 :=
  cutJoin [false,true,false,false,true,false,false] index3443 (by rfl) (by rfl) indexEq3445 indexEq3446

private theorem indexEq3444 : cutSame index3444 := by
  decide +kernel

private theorem indexEq3441 : cutSame index3441 :=
  cutJoin [false,true,false,false,true,false,false] index3441 (by rfl) (by rfl) indexEq3443 indexEq3444

private def index3487 : Formula × Formula := cutLeft [false,false] index3442

private def index3488 : Formula × Formula := cutRight [false,false] index3442

private def index3489 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3487

private def index3490 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3487

private theorem indexEq3489 : cutSame index3489 := by
  decide +kernel

private def index3491 : Formula × Formula := cutLeft [false,false] index3490

private def index3492 : Formula × Formula := cutRight [false,false] index3490

private def index3493 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3491

private def index3494 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3491

private def index3495 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3493

private def index3496 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3493

private theorem indexEq3495 : cutSame index3495 := by
  decide +kernel

private def index3497 : Formula × Formula := cutLeft [false,false] index3496

private def index3498 : Formula × Formula := cutRight [false,false] index3496

private theorem indexEq3497 : cutSame index3497 := by
  decide +kernel

private def index3499 : Formula × Formula := cutLeft [false,false] index3498

private def index3500 : Formula × Formula := cutRight [false,false] index3498

private theorem indexEq3499 : cutSame index3499 := by
  decide +kernel

private def index3501 : Formula × Formula := cutLeft [false,false] index3500

private def index3502 : Formula × Formula := cutRight [false,false] index3500

private theorem indexEq3501 : cutSame index3501 := by
  decide +kernel

private def index3503 : Formula × Formula := cutLeft [false,false,true,false,false] index3502

private def index3504 : Formula × Formula := cutRight [false,false,true,false,false] index3502

private theorem indexEq3503 : cutSame index3503 := by
  decide +kernel

private def index3505 : Formula × Formula := cutLeft [false,false] index3504

private def index3506 : Formula × Formula := cutRight [false,false] index3504

private theorem indexEq3505 : cutSame index3505 := by
  decide +kernel

private def index3507 : Formula × Formula := cutLeft [false,false] index3506

private def index3508 : Formula × Formula := cutRight [false,false] index3506

private theorem indexEq3507 : cutSame index3507 := by
  decide +kernel

private def index3509 : Formula × Formula := cutLeft [false,false] index3508

private def index3510 : Formula × Formula := cutRight [false,false] index3508

private def index3511 : Formula × Formula := cutLeft [true] index3509

private def index3512 : Formula × Formula := cutRight [true] index3509

private theorem indexEq3511 : cutSame index3511 := by
  decide +kernel

private def index3513 : Formula × Formula := cutLeft [true] index3512

private def index3514 : Formula × Formula := cutRight [true] index3512

private theorem indexEq3513 : cutSame index3513 := by
  decide +kernel

private def index3515 : Formula × Formula := cutLeft [true] index3514

private def index3516 : Formula × Formula := cutRight [true] index3514

private theorem indexEq3515 : cutSame index3515 := by
  decide +kernel

private def index3517 : Formula × Formula := cutLeft [true] index3516

private def index3518 : Formula × Formula := cutRight [true] index3516

private theorem indexEq3517 : cutSame index3517 := by
  decide +kernel

private def index3519 : Formula × Formula := cutLeft [false] index3518

private def index3520 : Formula × Formula := cutRight [false] index3518

private theorem indexEq3519 : cutSame index3519 := by
  decide +kernel

private def index3521 : Formula × Formula := cutLeft [false,false] index3520

private def index3522 : Formula × Formula := cutRight [false,false] index3520

private theorem indexEq3521 : cutSame index3521 := by
  decide +kernel

private def index3523 : Formula × Formula := cutLeft [false,false,true,false,false] index3522

private def index3524 : Formula × Formula := cutRight [false,false,true,false,false] index3522

private theorem indexEq3523 : cutSame index3523 := by
  decide +kernel

private def index3525 : Formula × Formula := cutLeft [false,false] index3524

private def index3526 : Formula × Formula := cutRight [false,false] index3524

private theorem indexEq3525 : cutSame index3525 := by
  decide +kernel

private def index3527 : Formula × Formula := cutLeft [false,false] index3526

private def index3528 : Formula × Formula := cutRight [false,false] index3526

private theorem indexEq3527 : cutSame index3527 := by
  decide +kernel

private def index3529 : Formula × Formula := cutLeft [false,false] index3528

private def index3530 : Formula × Formula := cutRight [false,false] index3528

private def index3531 : Formula × Formula := cutLeft [true] index3529

private def index3532 : Formula × Formula := cutRight [true] index3529

private theorem indexEq3531 : cutSame index3531 := by
  decide +kernel

private def index3533 : Formula × Formula := cutLeft [true] index3532

private def index3534 : Formula × Formula := cutRight [true] index3532

private theorem indexEq3533 : cutSame index3533 := by
  decide +kernel

private def index3535 : Formula × Formula := cutLeft [true] index3534

private def index3536 : Formula × Formula := cutRight [true] index3534

private theorem indexEq3535 : cutSame index3535 := by
  decide +kernel

private theorem indexEq3536 : cutSame index3536 := by
  decide +kernel

private theorem indexEq3534 : cutSame index3534 :=
  cutJoin [true] index3534 (by rfl) (by rfl) indexEq3535 indexEq3536

private theorem indexEq3532 : cutSame index3532 :=
  cutJoin [true] index3532 (by rfl) (by rfl) indexEq3533 indexEq3534

private theorem indexEq3529 : cutSame index3529 :=
  cutJoin [true] index3529 (by rfl) (by rfl) indexEq3531 indexEq3532

private theorem indexEq3530 : cutSame index3530 := by
  decide +kernel

private theorem indexEq3528 : cutSame index3528 :=
  cutJoin [false,false] index3528 (by rfl) (by rfl) indexEq3529 indexEq3530

private theorem indexEq3526 : cutSame index3526 :=
  cutJoin [false,false] index3526 (by rfl) (by rfl) indexEq3527 indexEq3528

private theorem indexEq3524 : cutSame index3524 :=
  cutJoin [false,false] index3524 (by rfl) (by rfl) indexEq3525 indexEq3526

private theorem indexEq3522 : cutSame index3522 :=
  cutJoin [false,false,true,false,false] index3522 (by rfl) (by rfl) indexEq3523 indexEq3524

private theorem indexEq3520 : cutSame index3520 :=
  cutJoin [false,false] index3520 (by rfl) (by rfl) indexEq3521 indexEq3522

private theorem indexEq3518 : cutSame index3518 :=
  cutJoin [false] index3518 (by rfl) (by rfl) indexEq3519 indexEq3520

private theorem indexEq3516 : cutSame index3516 :=
  cutJoin [true] index3516 (by rfl) (by rfl) indexEq3517 indexEq3518

private theorem indexEq3514 : cutSame index3514 :=
  cutJoin [true] index3514 (by rfl) (by rfl) indexEq3515 indexEq3516

private theorem indexEq3512 : cutSame index3512 :=
  cutJoin [true] index3512 (by rfl) (by rfl) indexEq3513 indexEq3514

private theorem indexEq3509 : cutSame index3509 :=
  cutJoin [true] index3509 (by rfl) (by rfl) indexEq3511 indexEq3512

private theorem indexEq3510 : cutSame index3510 := by
  decide +kernel

private theorem indexEq3508 : cutSame index3508 :=
  cutJoin [false,false] index3508 (by rfl) (by rfl) indexEq3509 indexEq3510

private theorem indexEq3506 : cutSame index3506 :=
  cutJoin [false,false] index3506 (by rfl) (by rfl) indexEq3507 indexEq3508

private theorem indexEq3504 : cutSame index3504 :=
  cutJoin [false,false] index3504 (by rfl) (by rfl) indexEq3505 indexEq3506

private theorem indexEq3502 : cutSame index3502 :=
  cutJoin [false,false,true,false,false] index3502 (by rfl) (by rfl) indexEq3503 indexEq3504

private theorem indexEq3500 : cutSame index3500 :=
  cutJoin [false,false] index3500 (by rfl) (by rfl) indexEq3501 indexEq3502

private theorem indexEq3498 : cutSame index3498 :=
  cutJoin [false,false] index3498 (by rfl) (by rfl) indexEq3499 indexEq3500

private theorem indexEq3496 : cutSame index3496 :=
  cutJoin [false,false] index3496 (by rfl) (by rfl) indexEq3497 indexEq3498

private theorem indexEq3493 : cutSame index3493 :=
  cutJoin [false,true,false,false,true,false,false] index3493 (by rfl) (by rfl) indexEq3495 indexEq3496

private def index3537 : Formula × Formula := cutLeft [false,false] index3494

private def index3538 : Formula × Formula := cutRight [false,false] index3494

private theorem indexEq3537 : cutSame index3537 := by
  decide +kernel

private def index3539 : Formula × Formula := cutLeft [false,false] index3538

private def index3540 : Formula × Formula := cutRight [false,false] index3538

private theorem indexEq3539 : cutSame index3539 := by
  decide +kernel

private def index3541 : Formula × Formula := cutLeft [false,false] index3540

private def index3542 : Formula × Formula := cutRight [false,false] index3540

private theorem indexEq3541 : cutSame index3541 := by
  decide +kernel

private def index3543 : Formula × Formula := cutLeft [false,false,true,false,false] index3542

private def index3544 : Formula × Formula := cutRight [false,false,true,false,false] index3542

private theorem indexEq3543 : cutSame index3543 := by
  decide +kernel

private def index3545 : Formula × Formula := cutLeft [false,false] index3544

private def index3546 : Formula × Formula := cutRight [false,false] index3544

private theorem indexEq3545 : cutSame index3545 := by
  decide +kernel

private def index3547 : Formula × Formula := cutLeft [false,false] index3546

private def index3548 : Formula × Formula := cutRight [false,false] index3546

private theorem indexEq3547 : cutSame index3547 := by
  decide +kernel

private def index3549 : Formula × Formula := cutLeft [false,false] index3548

private def index3550 : Formula × Formula := cutRight [false,false] index3548

private def index3551 : Formula × Formula := cutLeft [true] index3549

private def index3552 : Formula × Formula := cutRight [true] index3549

private theorem indexEq3551 : cutSame index3551 := by
  decide +kernel

private def index3553 : Formula × Formula := cutLeft [true] index3552

private def index3554 : Formula × Formula := cutRight [true] index3552

private theorem indexEq3553 : cutSame index3553 := by
  decide +kernel

private def index3555 : Formula × Formula := cutLeft [true] index3554

private def index3556 : Formula × Formula := cutRight [true] index3554

private theorem indexEq3555 : cutSame index3555 := by
  decide +kernel

private theorem indexEq3556 : cutSame index3556 := by
  decide +kernel

private theorem indexEq3554 : cutSame index3554 :=
  cutJoin [true] index3554 (by rfl) (by rfl) indexEq3555 indexEq3556

private theorem indexEq3552 : cutSame index3552 :=
  cutJoin [true] index3552 (by rfl) (by rfl) indexEq3553 indexEq3554

private theorem indexEq3549 : cutSame index3549 :=
  cutJoin [true] index3549 (by rfl) (by rfl) indexEq3551 indexEq3552

private theorem indexEq3550 : cutSame index3550 := by
  decide +kernel

private theorem indexEq3548 : cutSame index3548 :=
  cutJoin [false,false] index3548 (by rfl) (by rfl) indexEq3549 indexEq3550

private theorem indexEq3546 : cutSame index3546 :=
  cutJoin [false,false] index3546 (by rfl) (by rfl) indexEq3547 indexEq3548

private theorem indexEq3544 : cutSame index3544 :=
  cutJoin [false,false] index3544 (by rfl) (by rfl) indexEq3545 indexEq3546

private theorem indexEq3542 : cutSame index3542 :=
  cutJoin [false,false,true,false,false] index3542 (by rfl) (by rfl) indexEq3543 indexEq3544

private theorem indexEq3540 : cutSame index3540 :=
  cutJoin [false,false] index3540 (by rfl) (by rfl) indexEq3541 indexEq3542

private theorem indexEq3538 : cutSame index3538 :=
  cutJoin [false,false] index3538 (by rfl) (by rfl) indexEq3539 indexEq3540

private theorem indexEq3494 : cutSame index3494 :=
  cutJoin [false,false] index3494 (by rfl) (by rfl) indexEq3537 indexEq3538

private theorem indexEq3491 : cutSame index3491 :=
  cutJoin [false,true,false,false,true,false,false] index3491 (by rfl) (by rfl) indexEq3493 indexEq3494

private theorem indexEq3492 : cutSame index3492 := by
  decide +kernel

private theorem indexEq3490 : cutSame index3490 :=
  cutJoin [false,false] index3490 (by rfl) (by rfl) indexEq3491 indexEq3492

private theorem indexEq3487 : cutSame index3487 :=
  cutJoin [false,true,false,false,true,false,false] index3487 (by rfl) (by rfl) indexEq3489 indexEq3490

private def index3557 : Formula × Formula := cutLeft [false,false] index3488

private def index3558 : Formula × Formula := cutRight [false,false] index3488

private theorem indexEq3557 : cutSame index3557 := by
  decide +kernel

private def index3559 : Formula × Formula := cutLeft [false,false] index3558

private def index3560 : Formula × Formula := cutRight [false,false] index3558

private theorem indexEq3559 : cutSame index3559 := by
  decide +kernel

private def index3561 : Formula × Formula := cutLeft [false,false,true,false,false] index3560

private def index3562 : Formula × Formula := cutRight [false,false,true,false,false] index3560

private theorem indexEq3561 : cutSame index3561 := by
  decide +kernel

private def index3563 : Formula × Formula := cutLeft [false,false] index3562

private def index3564 : Formula × Formula := cutRight [false,false] index3562

private theorem indexEq3563 : cutSame index3563 := by
  decide +kernel

private def index3565 : Formula × Formula := cutLeft [false,false] index3564

private def index3566 : Formula × Formula := cutRight [false,false] index3564

private theorem indexEq3565 : cutSame index3565 := by
  decide +kernel

private def index3567 : Formula × Formula := cutLeft [false,false] index3566

private def index3568 : Formula × Formula := cutRight [false,false] index3566

private def index3569 : Formula × Formula := cutLeft [true] index3567

private def index3570 : Formula × Formula := cutRight [true] index3567

private theorem indexEq3569 : cutSame index3569 := by
  decide +kernel

private def index3571 : Formula × Formula := cutLeft [true] index3570

private def index3572 : Formula × Formula := cutRight [true] index3570

private theorem indexEq3571 : cutSame index3571 := by
  decide +kernel

private def index3573 : Formula × Formula := cutLeft [true] index3572

private def index3574 : Formula × Formula := cutRight [true] index3572

private theorem indexEq3573 : cutSame index3573 := by
  decide +kernel

private def index3575 : Formula × Formula := cutLeft [true] index3574

private def index3576 : Formula × Formula := cutRight [true] index3574

private theorem indexEq3575 : cutSame index3575 := by
  decide +kernel

private def index3577 : Formula × Formula := cutLeft [false] index3576

private def index3578 : Formula × Formula := cutRight [false] index3576

private theorem indexEq3577 : cutSame index3577 := by
  decide +kernel

private def index3579 : Formula × Formula := cutLeft [false,false] index3578

private def index3580 : Formula × Formula := cutRight [false,false] index3578

private theorem indexEq3579 : cutSame index3579 := by
  decide +kernel

private def index3581 : Formula × Formula := cutLeft [false,false,true,false,false] index3580

private def index3582 : Formula × Formula := cutRight [false,false,true,false,false] index3580

private theorem indexEq3581 : cutSame index3581 := by
  decide +kernel

private def index3583 : Formula × Formula := cutLeft [false,false] index3582

private def index3584 : Formula × Formula := cutRight [false,false] index3582

private theorem indexEq3583 : cutSame index3583 := by
  decide +kernel

private def index3585 : Formula × Formula := cutLeft [false,false] index3584

private def index3586 : Formula × Formula := cutRight [false,false] index3584

private theorem indexEq3585 : cutSame index3585 := by
  decide +kernel

private def index3587 : Formula × Formula := cutLeft [false,false] index3586

private def index3588 : Formula × Formula := cutRight [false,false] index3586

private def index3589 : Formula × Formula := cutLeft [true] index3587

private def index3590 : Formula × Formula := cutRight [true] index3587

private theorem indexEq3589 : cutSame index3589 := by
  decide +kernel

private def index3591 : Formula × Formula := cutLeft [true] index3590

private def index3592 : Formula × Formula := cutRight [true] index3590

private theorem indexEq3591 : cutSame index3591 := by
  decide +kernel

private def index3593 : Formula × Formula := cutLeft [true] index3592

private def index3594 : Formula × Formula := cutRight [true] index3592

private theorem indexEq3593 : cutSame index3593 := by
  decide +kernel

private theorem indexEq3594 : cutSame index3594 := by
  decide +kernel

private theorem indexEq3592 : cutSame index3592 :=
  cutJoin [true] index3592 (by rfl) (by rfl) indexEq3593 indexEq3594

private theorem indexEq3590 : cutSame index3590 :=
  cutJoin [true] index3590 (by rfl) (by rfl) indexEq3591 indexEq3592

private theorem indexEq3587 : cutSame index3587 :=
  cutJoin [true] index3587 (by rfl) (by rfl) indexEq3589 indexEq3590

private theorem indexEq3588 : cutSame index3588 := by
  decide +kernel

private theorem indexEq3586 : cutSame index3586 :=
  cutJoin [false,false] index3586 (by rfl) (by rfl) indexEq3587 indexEq3588

private theorem indexEq3584 : cutSame index3584 :=
  cutJoin [false,false] index3584 (by rfl) (by rfl) indexEq3585 indexEq3586

private theorem indexEq3582 : cutSame index3582 :=
  cutJoin [false,false] index3582 (by rfl) (by rfl) indexEq3583 indexEq3584

private theorem indexEq3580 : cutSame index3580 :=
  cutJoin [false,false,true,false,false] index3580 (by rfl) (by rfl) indexEq3581 indexEq3582

private theorem indexEq3578 : cutSame index3578 :=
  cutJoin [false,false] index3578 (by rfl) (by rfl) indexEq3579 indexEq3580

private theorem indexEq3576 : cutSame index3576 :=
  cutJoin [false] index3576 (by rfl) (by rfl) indexEq3577 indexEq3578

private theorem indexEq3574 : cutSame index3574 :=
  cutJoin [true] index3574 (by rfl) (by rfl) indexEq3575 indexEq3576

private theorem indexEq3572 : cutSame index3572 :=
  cutJoin [true] index3572 (by rfl) (by rfl) indexEq3573 indexEq3574

private theorem indexEq3570 : cutSame index3570 :=
  cutJoin [true] index3570 (by rfl) (by rfl) indexEq3571 indexEq3572

private theorem indexEq3567 : cutSame index3567 :=
  cutJoin [true] index3567 (by rfl) (by rfl) indexEq3569 indexEq3570

private theorem indexEq3568 : cutSame index3568 := by
  decide +kernel

private theorem indexEq3566 : cutSame index3566 :=
  cutJoin [false,false] index3566 (by rfl) (by rfl) indexEq3567 indexEq3568

private theorem indexEq3564 : cutSame index3564 :=
  cutJoin [false,false] index3564 (by rfl) (by rfl) indexEq3565 indexEq3566

private theorem indexEq3562 : cutSame index3562 :=
  cutJoin [false,false] index3562 (by rfl) (by rfl) indexEq3563 indexEq3564

private theorem indexEq3560 : cutSame index3560 :=
  cutJoin [false,false,true,false,false] index3560 (by rfl) (by rfl) indexEq3561 indexEq3562

private theorem indexEq3558 : cutSame index3558 :=
  cutJoin [false,false] index3558 (by rfl) (by rfl) indexEq3559 indexEq3560

private theorem indexEq3488 : cutSame index3488 :=
  cutJoin [false,false] index3488 (by rfl) (by rfl) indexEq3557 indexEq3558

private theorem indexEq3442 : cutSame index3442 :=
  cutJoin [false,false] index3442 (by rfl) (by rfl) indexEq3487 indexEq3488

private theorem indexEq3439 : cutSame index3439 :=
  cutJoin [false,true,false,false,true,false,false] index3439 (by rfl) (by rfl) indexEq3441 indexEq3442

private def index3595 : Formula × Formula := cutLeft [false,false] index3440

private def index3596 : Formula × Formula := cutRight [false,false] index3440

private def index3597 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3595

private def index3598 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3595

private theorem indexEq3597 : cutSame index3597 := by
  decide +kernel

private def index3599 : Formula × Formula := cutLeft [false,false] index3598

private def index3600 : Formula × Formula := cutRight [false,false] index3598

private def index3601 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3599

private def index3602 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3599

private def index3603 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3601

private def index3604 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3601

private def index3605 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3603

private def index3606 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3603

private theorem indexEq3605 : cutSame index3605 := by
  decide +kernel

private def index3607 : Formula × Formula := cutLeft [false,false] index3606

private def index3608 : Formula × Formula := cutRight [false,false] index3606

private theorem indexEq3607 : cutSame index3607 := by
  decide +kernel

private def index3609 : Formula × Formula := cutLeft [false,false] index3608

private def index3610 : Formula × Formula := cutRight [false,false] index3608

private theorem indexEq3609 : cutSame index3609 := by
  decide +kernel

private def index3611 : Formula × Formula := cutLeft [false,false] index3610

private def index3612 : Formula × Formula := cutRight [false,false] index3610

private theorem indexEq3611 : cutSame index3611 := by
  decide +kernel

private def index3613 : Formula × Formula := cutLeft [false,false,true,false,false] index3612

private def index3614 : Formula × Formula := cutRight [false,false,true,false,false] index3612

private theorem indexEq3613 : cutSame index3613 := by
  decide +kernel

private def index3615 : Formula × Formula := cutLeft [false,false] index3614

private def index3616 : Formula × Formula := cutRight [false,false] index3614

private theorem indexEq3615 : cutSame index3615 := by
  decide +kernel

private def index3617 : Formula × Formula := cutLeft [false,false] index3616

private def index3618 : Formula × Formula := cutRight [false,false] index3616

private theorem indexEq3617 : cutSame index3617 := by
  decide +kernel

private def index3619 : Formula × Formula := cutLeft [false,false] index3618

private def index3620 : Formula × Formula := cutRight [false,false] index3618

private def index3621 : Formula × Formula := cutLeft [true] index3619

private def index3622 : Formula × Formula := cutRight [true] index3619

private theorem indexEq3621 : cutSame index3621 := by
  decide +kernel

private def index3623 : Formula × Formula := cutLeft [true] index3622

private def index3624 : Formula × Formula := cutRight [true] index3622

private theorem indexEq3623 : cutSame index3623 := by
  decide +kernel

private def index3625 : Formula × Formula := cutLeft [true] index3624

private def index3626 : Formula × Formula := cutRight [true] index3624

private theorem indexEq3625 : cutSame index3625 := by
  decide +kernel

private def index3627 : Formula × Formula := cutLeft [true] index3626

private def index3628 : Formula × Formula := cutRight [true] index3626

private theorem indexEq3627 : cutSame index3627 := by
  decide +kernel

private def index3629 : Formula × Formula := cutLeft [false] index3628

private def index3630 : Formula × Formula := cutRight [false] index3628

private theorem indexEq3629 : cutSame index3629 := by
  decide +kernel

private def index3631 : Formula × Formula := cutLeft [false,false] index3630

private def index3632 : Formula × Formula := cutRight [false,false] index3630

private theorem indexEq3631 : cutSame index3631 := by
  decide +kernel

private def index3633 : Formula × Formula := cutLeft [false,false,true,false,false] index3632

private def index3634 : Formula × Formula := cutRight [false,false,true,false,false] index3632

private theorem indexEq3633 : cutSame index3633 := by
  decide +kernel

private def index3635 : Formula × Formula := cutLeft [false,false] index3634

private def index3636 : Formula × Formula := cutRight [false,false] index3634

private theorem indexEq3635 : cutSame index3635 := by
  decide +kernel

private def index3637 : Formula × Formula := cutLeft [false,false] index3636

private def index3638 : Formula × Formula := cutRight [false,false] index3636

private theorem indexEq3637 : cutSame index3637 := by
  decide +kernel

private def index3639 : Formula × Formula := cutLeft [false,false] index3638

private def index3640 : Formula × Formula := cutRight [false,false] index3638

private def index3641 : Formula × Formula := cutLeft [true] index3639

private def index3642 : Formula × Formula := cutRight [true] index3639

private theorem indexEq3641 : cutSame index3641 := by
  decide +kernel

private def index3643 : Formula × Formula := cutLeft [true] index3642

private def index3644 : Formula × Formula := cutRight [true] index3642

private theorem indexEq3643 : cutSame index3643 := by
  decide +kernel

private def index3645 : Formula × Formula := cutLeft [true] index3644

private def index3646 : Formula × Formula := cutRight [true] index3644

private theorem indexEq3645 : cutSame index3645 := by
  decide +kernel

private theorem indexEq3646 : cutSame index3646 := by
  decide +kernel

private theorem indexEq3644 : cutSame index3644 :=
  cutJoin [true] index3644 (by rfl) (by rfl) indexEq3645 indexEq3646

private theorem indexEq3642 : cutSame index3642 :=
  cutJoin [true] index3642 (by rfl) (by rfl) indexEq3643 indexEq3644

private theorem indexEq3639 : cutSame index3639 :=
  cutJoin [true] index3639 (by rfl) (by rfl) indexEq3641 indexEq3642

private theorem indexEq3640 : cutSame index3640 := by
  decide +kernel

private theorem indexEq3638 : cutSame index3638 :=
  cutJoin [false,false] index3638 (by rfl) (by rfl) indexEq3639 indexEq3640

private theorem indexEq3636 : cutSame index3636 :=
  cutJoin [false,false] index3636 (by rfl) (by rfl) indexEq3637 indexEq3638

private theorem indexEq3634 : cutSame index3634 :=
  cutJoin [false,false] index3634 (by rfl) (by rfl) indexEq3635 indexEq3636

private theorem indexEq3632 : cutSame index3632 :=
  cutJoin [false,false,true,false,false] index3632 (by rfl) (by rfl) indexEq3633 indexEq3634

private theorem indexEq3630 : cutSame index3630 :=
  cutJoin [false,false] index3630 (by rfl) (by rfl) indexEq3631 indexEq3632

private theorem indexEq3628 : cutSame index3628 :=
  cutJoin [false] index3628 (by rfl) (by rfl) indexEq3629 indexEq3630

private theorem indexEq3626 : cutSame index3626 :=
  cutJoin [true] index3626 (by rfl) (by rfl) indexEq3627 indexEq3628

private theorem indexEq3624 : cutSame index3624 :=
  cutJoin [true] index3624 (by rfl) (by rfl) indexEq3625 indexEq3626

private theorem indexEq3622 : cutSame index3622 :=
  cutJoin [true] index3622 (by rfl) (by rfl) indexEq3623 indexEq3624

private theorem indexEq3619 : cutSame index3619 :=
  cutJoin [true] index3619 (by rfl) (by rfl) indexEq3621 indexEq3622

private theorem indexEq3620 : cutSame index3620 := by
  decide +kernel

private theorem indexEq3618 : cutSame index3618 :=
  cutJoin [false,false] index3618 (by rfl) (by rfl) indexEq3619 indexEq3620

private theorem indexEq3616 : cutSame index3616 :=
  cutJoin [false,false] index3616 (by rfl) (by rfl) indexEq3617 indexEq3618

private theorem indexEq3614 : cutSame index3614 :=
  cutJoin [false,false] index3614 (by rfl) (by rfl) indexEq3615 indexEq3616

private theorem indexEq3612 : cutSame index3612 :=
  cutJoin [false,false,true,false,false] index3612 (by rfl) (by rfl) indexEq3613 indexEq3614

private theorem indexEq3610 : cutSame index3610 :=
  cutJoin [false,false] index3610 (by rfl) (by rfl) indexEq3611 indexEq3612

private theorem indexEq3608 : cutSame index3608 :=
  cutJoin [false,false] index3608 (by rfl) (by rfl) indexEq3609 indexEq3610

private theorem indexEq3606 : cutSame index3606 :=
  cutJoin [false,false] index3606 (by rfl) (by rfl) indexEq3607 indexEq3608

private theorem indexEq3603 : cutSame index3603 :=
  cutJoin [false,true,false,false,true,false,false] index3603 (by rfl) (by rfl) indexEq3605 indexEq3606

private theorem indexEq3604 : cutSame index3604 := by
  decide +kernel

private theorem indexEq3601 : cutSame index3601 :=
  cutJoin [false,true,false,false,true,false,false] index3601 (by rfl) (by rfl) indexEq3603 indexEq3604

private def index3647 : Formula × Formula := cutLeft [false,false] index3602

private def index3648 : Formula × Formula := cutRight [false,false] index3602

private theorem indexEq3647 : cutSame index3647 := by
  decide +kernel

private def index3649 : Formula × Formula := cutLeft [false,false] index3648

private def index3650 : Formula × Formula := cutRight [false,false] index3648

private theorem indexEq3649 : cutSame index3649 := by
  decide +kernel

private def index3651 : Formula × Formula := cutLeft [false,false] index3650

private def index3652 : Formula × Formula := cutRight [false,false] index3650

private theorem indexEq3651 : cutSame index3651 := by
  decide +kernel

private def index3653 : Formula × Formula := cutLeft [false,false,true,false,false] index3652

private def index3654 : Formula × Formula := cutRight [false,false,true,false,false] index3652

private theorem indexEq3653 : cutSame index3653 := by
  decide +kernel

private def index3655 : Formula × Formula := cutLeft [false,false] index3654

private def index3656 : Formula × Formula := cutRight [false,false] index3654

private theorem indexEq3655 : cutSame index3655 := by
  decide +kernel

private def index3657 : Formula × Formula := cutLeft [false,false] index3656

private def index3658 : Formula × Formula := cutRight [false,false] index3656

private theorem indexEq3657 : cutSame index3657 := by
  decide +kernel

private def index3659 : Formula × Formula := cutLeft [false,false] index3658

private def index3660 : Formula × Formula := cutRight [false,false] index3658

private def index3661 : Formula × Formula := cutLeft [true] index3659

private def index3662 : Formula × Formula := cutRight [true] index3659

private theorem indexEq3661 : cutSame index3661 := by
  decide +kernel

private def index3663 : Formula × Formula := cutLeft [true] index3662

private def index3664 : Formula × Formula := cutRight [true] index3662

private theorem indexEq3663 : cutSame index3663 := by
  decide +kernel

private def index3665 : Formula × Formula := cutLeft [true] index3664

private def index3666 : Formula × Formula := cutRight [true] index3664

private theorem indexEq3665 : cutSame index3665 := by
  decide +kernel

private theorem indexEq3666 : cutSame index3666 := by
  decide +kernel

private theorem indexEq3664 : cutSame index3664 :=
  cutJoin [true] index3664 (by rfl) (by rfl) indexEq3665 indexEq3666

private theorem indexEq3662 : cutSame index3662 :=
  cutJoin [true] index3662 (by rfl) (by rfl) indexEq3663 indexEq3664

private theorem indexEq3659 : cutSame index3659 :=
  cutJoin [true] index3659 (by rfl) (by rfl) indexEq3661 indexEq3662

private theorem indexEq3660 : cutSame index3660 := by
  decide +kernel

private theorem indexEq3658 : cutSame index3658 :=
  cutJoin [false,false] index3658 (by rfl) (by rfl) indexEq3659 indexEq3660

private theorem indexEq3656 : cutSame index3656 :=
  cutJoin [false,false] index3656 (by rfl) (by rfl) indexEq3657 indexEq3658

private theorem indexEq3654 : cutSame index3654 :=
  cutJoin [false,false] index3654 (by rfl) (by rfl) indexEq3655 indexEq3656

private theorem indexEq3652 : cutSame index3652 :=
  cutJoin [false,false,true,false,false] index3652 (by rfl) (by rfl) indexEq3653 indexEq3654

private theorem indexEq3650 : cutSame index3650 :=
  cutJoin [false,false] index3650 (by rfl) (by rfl) indexEq3651 indexEq3652

private theorem indexEq3648 : cutSame index3648 :=
  cutJoin [false,false] index3648 (by rfl) (by rfl) indexEq3649 indexEq3650

private theorem indexEq3602 : cutSame index3602 :=
  cutJoin [false,false] index3602 (by rfl) (by rfl) indexEq3647 indexEq3648

private theorem indexEq3599 : cutSame index3599 :=
  cutJoin [false,true,false,false,true,false,false] index3599 (by rfl) (by rfl) indexEq3601 indexEq3602

private theorem indexEq3600 : cutSame index3600 := by
  decide +kernel

private theorem indexEq3598 : cutSame index3598 :=
  cutJoin [false,false] index3598 (by rfl) (by rfl) indexEq3599 indexEq3600

private theorem indexEq3595 : cutSame index3595 :=
  cutJoin [false,true,false,false,true,false,false] index3595 (by rfl) (by rfl) indexEq3597 indexEq3598

private def index3667 : Formula × Formula := cutLeft [false,false] index3596

private def index3668 : Formula × Formula := cutRight [false,false] index3596

private theorem indexEq3667 : cutSame index3667 := by
  decide +kernel

private def index3669 : Formula × Formula := cutLeft [false,false] index3668

private def index3670 : Formula × Formula := cutRight [false,false] index3668

private theorem indexEq3669 : cutSame index3669 := by
  decide +kernel

private def index3671 : Formula × Formula := cutLeft [false,false,true,false,false] index3670

private def index3672 : Formula × Formula := cutRight [false,false,true,false,false] index3670

private theorem indexEq3671 : cutSame index3671 := by
  decide +kernel

private def index3673 : Formula × Formula := cutLeft [false,false] index3672

private def index3674 : Formula × Formula := cutRight [false,false] index3672

private theorem indexEq3673 : cutSame index3673 := by
  decide +kernel

private def index3675 : Formula × Formula := cutLeft [false,false] index3674

private def index3676 : Formula × Formula := cutRight [false,false] index3674

private theorem indexEq3675 : cutSame index3675 := by
  decide +kernel

private def index3677 : Formula × Formula := cutLeft [false,false] index3676

private def index3678 : Formula × Formula := cutRight [false,false] index3676

private def index3679 : Formula × Formula := cutLeft [true] index3677

private def index3680 : Formula × Formula := cutRight [true] index3677

private theorem indexEq3679 : cutSame index3679 := by
  decide +kernel

private def index3681 : Formula × Formula := cutLeft [true] index3680

private def index3682 : Formula × Formula := cutRight [true] index3680

private theorem indexEq3681 : cutSame index3681 := by
  decide +kernel

private def index3683 : Formula × Formula := cutLeft [true] index3682

private def index3684 : Formula × Formula := cutRight [true] index3682

private theorem indexEq3683 : cutSame index3683 := by
  decide +kernel

private theorem indexEq3684 : cutSame index3684 := by
  decide +kernel

private theorem indexEq3682 : cutSame index3682 :=
  cutJoin [true] index3682 (by rfl) (by rfl) indexEq3683 indexEq3684

private theorem indexEq3680 : cutSame index3680 :=
  cutJoin [true] index3680 (by rfl) (by rfl) indexEq3681 indexEq3682

private theorem indexEq3677 : cutSame index3677 :=
  cutJoin [true] index3677 (by rfl) (by rfl) indexEq3679 indexEq3680

private theorem indexEq3678 : cutSame index3678 := by
  decide +kernel

private theorem indexEq3676 : cutSame index3676 :=
  cutJoin [false,false] index3676 (by rfl) (by rfl) indexEq3677 indexEq3678

private theorem indexEq3674 : cutSame index3674 :=
  cutJoin [false,false] index3674 (by rfl) (by rfl) indexEq3675 indexEq3676

private theorem indexEq3672 : cutSame index3672 :=
  cutJoin [false,false] index3672 (by rfl) (by rfl) indexEq3673 indexEq3674

private theorem indexEq3670 : cutSame index3670 :=
  cutJoin [false,false,true,false,false] index3670 (by rfl) (by rfl) indexEq3671 indexEq3672

private theorem indexEq3668 : cutSame index3668 :=
  cutJoin [false,false] index3668 (by rfl) (by rfl) indexEq3669 indexEq3670

private theorem indexEq3596 : cutSame index3596 :=
  cutJoin [false,false] index3596 (by rfl) (by rfl) indexEq3667 indexEq3668

private theorem indexEq3440 : cutSame index3440 :=
  cutJoin [false,false] index3440 (by rfl) (by rfl) indexEq3595 indexEq3596

private theorem indexEq3437 : cutSame index3437 :=
  cutJoin [false,true,false,false,true,false,false] index3437 (by rfl) (by rfl) indexEq3439 indexEq3440

private theorem indexEq3438 : cutSame index3438 := by
  decide +kernel

private theorem indexEq3436 : cutSame index3436 :=
  cutJoin [false,false] index3436 (by rfl) (by rfl) indexEq3437 indexEq3438

private theorem indexEq3433 : cutSame index3433 :=
  cutJoin [false,true,false,false,true,false,false] index3433 (by rfl) (by rfl) indexEq3435 indexEq3436

private theorem indexEq3434 : cutSame index3434 := by
  decide +kernel

private theorem indexEq3432 : cutSame index3432 :=
  cutJoin [false,false] index3432 (by rfl) (by rfl) indexEq3433 indexEq3434

private theorem indexEq3272 : cutSame index3272 :=
  cutJoin [false,false,true,false,false,true,false,false] index3272 (by rfl) (by rfl) indexEq3431 indexEq3432

private theorem indexEq3270 : cutSame index3270 :=
  cutJoin [false,false] index3270 (by rfl) (by rfl) indexEq3271 indexEq3272

private theorem indexEq3268 : cutSame index3268 :=
  cutJoin [false,false,true] index3268 (by rfl) (by rfl) indexEq3269 indexEq3270

private theorem indexEq3266 : cutSame index3266 :=
  cutJoin [false,false] index3266 (by rfl) (by rfl) indexEq3267 indexEq3268

private theorem indexEq3216 : cutSame index3216 :=
  cutJoin [false,false,true] index3216 (by rfl) (by rfl) indexEq3265 indexEq3266

private theorem indexEq3213 : cutSame index3213 :=
  cutJoin [false] index3213 (by rfl) (by rfl) indexEq3215 indexEq3216

private def index3685 : Formula × Formula := cutLeft [false,false] index3214

private def index3686 : Formula × Formula := cutRight [false,false] index3214

private def index3687 : Formula × Formula := cutLeft [false] index3685

private def index3688 : Formula × Formula := cutRight [false] index3685

private def index3689 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3687

private def index3690 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3687

private theorem indexEq3689 : cutSame index3689 := by
  decide +kernel

private def index3691 : Formula × Formula := cutLeft [false,false] index3690

private def index3692 : Formula × Formula := cutRight [false,false] index3690

private def index3693 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3691

private def index3694 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3691

private def index3695 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3693

private def index3696 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3693

private theorem indexEq3695 : cutSame index3695 := by
  decide +kernel

private def index3697 : Formula × Formula := cutLeft [false,false] index3696

private def index3698 : Formula × Formula := cutRight [false,false] index3696

private theorem indexEq3697 : cutSame index3697 := by
  decide +kernel

private def index3699 : Formula × Formula := cutLeft [false,false] index3698

private def index3700 : Formula × Formula := cutRight [false,false] index3698

private theorem indexEq3699 : cutSame index3699 := by
  decide +kernel

private def index3701 : Formula × Formula := cutLeft [false,false] index3700

private def index3702 : Formula × Formula := cutRight [false,false] index3700

private theorem indexEq3701 : cutSame index3701 := by
  decide +kernel

private def index3703 : Formula × Formula := cutLeft [false,false,true,false,false] index3702

private def index3704 : Formula × Formula := cutRight [false,false,true,false,false] index3702

private theorem indexEq3703 : cutSame index3703 := by
  decide +kernel

private def index3705 : Formula × Formula := cutLeft [false,false] index3704

private def index3706 : Formula × Formula := cutRight [false,false] index3704

private theorem indexEq3705 : cutSame index3705 := by
  decide +kernel

private def index3707 : Formula × Formula := cutLeft [false,false] index3706

private def index3708 : Formula × Formula := cutRight [false,false] index3706

private theorem indexEq3707 : cutSame index3707 := by
  decide +kernel

private def index3709 : Formula × Formula := cutLeft [false,false] index3708

private def index3710 : Formula × Formula := cutRight [false,false] index3708

private def index3711 : Formula × Formula := cutLeft [true] index3709

private def index3712 : Formula × Formula := cutRight [true] index3709

private theorem indexEq3711 : cutSame index3711 := by
  decide +kernel

private def index3713 : Formula × Formula := cutLeft [true] index3712

private def index3714 : Formula × Formula := cutRight [true] index3712

private theorem indexEq3713 : cutSame index3713 := by
  decide +kernel

private def index3715 : Formula × Formula := cutLeft [true] index3714

private def index3716 : Formula × Formula := cutRight [true] index3714

private theorem indexEq3715 : cutSame index3715 := by
  decide +kernel

private def index3717 : Formula × Formula := cutLeft [true] index3716

private def index3718 : Formula × Formula := cutRight [true] index3716

private theorem indexEq3717 : cutSame index3717 := by
  decide +kernel

private def index3719 : Formula × Formula := cutLeft [false] index3718

private def index3720 : Formula × Formula := cutRight [false] index3718

private theorem indexEq3719 : cutSame index3719 := by
  decide +kernel

private def index3721 : Formula × Formula := cutLeft [false,false] index3720

private def index3722 : Formula × Formula := cutRight [false,false] index3720

private theorem indexEq3721 : cutSame index3721 := by
  decide +kernel

private def index3723 : Formula × Formula := cutLeft [false,false,true,false,false] index3722

private def index3724 : Formula × Formula := cutRight [false,false,true,false,false] index3722

private theorem indexEq3723 : cutSame index3723 := by
  decide +kernel

private def index3725 : Formula × Formula := cutLeft [false,false] index3724

private def index3726 : Formula × Formula := cutRight [false,false] index3724

private theorem indexEq3725 : cutSame index3725 := by
  decide +kernel

private def index3727 : Formula × Formula := cutLeft [false,false] index3726

private def index3728 : Formula × Formula := cutRight [false,false] index3726

private theorem indexEq3727 : cutSame index3727 := by
  decide +kernel

private def index3729 : Formula × Formula := cutLeft [false,false] index3728

private def index3730 : Formula × Formula := cutRight [false,false] index3728

private def index3731 : Formula × Formula := cutLeft [true] index3729

private def index3732 : Formula × Formula := cutRight [true] index3729

private theorem indexEq3731 : cutSame index3731 := by
  decide +kernel

private def index3733 : Formula × Formula := cutLeft [true] index3732

private def index3734 : Formula × Formula := cutRight [true] index3732

private theorem indexEq3733 : cutSame index3733 := by
  decide +kernel

private def index3735 : Formula × Formula := cutLeft [true] index3734

private def index3736 : Formula × Formula := cutRight [true] index3734

private theorem indexEq3735 : cutSame index3735 := by
  decide +kernel

private theorem indexEq3736 : cutSame index3736 := by
  decide +kernel

private theorem indexEq3734 : cutSame index3734 :=
  cutJoin [true] index3734 (by rfl) (by rfl) indexEq3735 indexEq3736

private theorem indexEq3732 : cutSame index3732 :=
  cutJoin [true] index3732 (by rfl) (by rfl) indexEq3733 indexEq3734

private theorem indexEq3729 : cutSame index3729 :=
  cutJoin [true] index3729 (by rfl) (by rfl) indexEq3731 indexEq3732

private theorem indexEq3730 : cutSame index3730 := by
  decide +kernel

private theorem indexEq3728 : cutSame index3728 :=
  cutJoin [false,false] index3728 (by rfl) (by rfl) indexEq3729 indexEq3730

private theorem indexEq3726 : cutSame index3726 :=
  cutJoin [false,false] index3726 (by rfl) (by rfl) indexEq3727 indexEq3728

private theorem indexEq3724 : cutSame index3724 :=
  cutJoin [false,false] index3724 (by rfl) (by rfl) indexEq3725 indexEq3726

private theorem indexEq3722 : cutSame index3722 :=
  cutJoin [false,false,true,false,false] index3722 (by rfl) (by rfl) indexEq3723 indexEq3724

private theorem indexEq3720 : cutSame index3720 :=
  cutJoin [false,false] index3720 (by rfl) (by rfl) indexEq3721 indexEq3722

private theorem indexEq3718 : cutSame index3718 :=
  cutJoin [false] index3718 (by rfl) (by rfl) indexEq3719 indexEq3720

private theorem indexEq3716 : cutSame index3716 :=
  cutJoin [true] index3716 (by rfl) (by rfl) indexEq3717 indexEq3718

private theorem indexEq3714 : cutSame index3714 :=
  cutJoin [true] index3714 (by rfl) (by rfl) indexEq3715 indexEq3716

private theorem indexEq3712 : cutSame index3712 :=
  cutJoin [true] index3712 (by rfl) (by rfl) indexEq3713 indexEq3714

private theorem indexEq3709 : cutSame index3709 :=
  cutJoin [true] index3709 (by rfl) (by rfl) indexEq3711 indexEq3712

private theorem indexEq3710 : cutSame index3710 := by
  decide +kernel

private theorem indexEq3708 : cutSame index3708 :=
  cutJoin [false,false] index3708 (by rfl) (by rfl) indexEq3709 indexEq3710

private theorem indexEq3706 : cutSame index3706 :=
  cutJoin [false,false] index3706 (by rfl) (by rfl) indexEq3707 indexEq3708

private theorem indexEq3704 : cutSame index3704 :=
  cutJoin [false,false] index3704 (by rfl) (by rfl) indexEq3705 indexEq3706

private theorem indexEq3702 : cutSame index3702 :=
  cutJoin [false,false,true,false,false] index3702 (by rfl) (by rfl) indexEq3703 indexEq3704

private theorem indexEq3700 : cutSame index3700 :=
  cutJoin [false,false] index3700 (by rfl) (by rfl) indexEq3701 indexEq3702

private theorem indexEq3698 : cutSame index3698 :=
  cutJoin [false,false] index3698 (by rfl) (by rfl) indexEq3699 indexEq3700

private theorem indexEq3696 : cutSame index3696 :=
  cutJoin [false,false] index3696 (by rfl) (by rfl) indexEq3697 indexEq3698

private theorem indexEq3693 : cutSame index3693 :=
  cutJoin [false,true,false,false,true,false,false] index3693 (by rfl) (by rfl) indexEq3695 indexEq3696

private theorem indexEq3694 : cutSame index3694 := by
  decide +kernel

private theorem indexEq3691 : cutSame index3691 :=
  cutJoin [false,true,false,false,true,false,false] index3691 (by rfl) (by rfl) indexEq3693 indexEq3694

private theorem indexEq3692 : cutSame index3692 := by
  decide +kernel

private theorem indexEq3690 : cutSame index3690 :=
  cutJoin [false,false] index3690 (by rfl) (by rfl) indexEq3691 indexEq3692

private theorem indexEq3687 : cutSame index3687 :=
  cutJoin [false,true,false,false,true,false,false] index3687 (by rfl) (by rfl) indexEq3689 indexEq3690

private def index3737 : Formula × Formula := cutLeft [false,false,true] index3688

private def index3738 : Formula × Formula := cutRight [false,false,true] index3688

private theorem indexEq3737 : cutSame index3737 := by
  decide +kernel

private def index3739 : Formula × Formula := cutLeft [false,false] index3738

private def index3740 : Formula × Formula := cutRight [false,false] index3738

private theorem indexEq3739 : cutSame index3739 := by
  decide +kernel

private def index3741 : Formula × Formula := cutLeft [false,false,true] index3740

private def index3742 : Formula × Formula := cutRight [false,false,true] index3740

private theorem indexEq3741 : cutSame index3741 := by
  decide +kernel

private def index3743 : Formula × Formula := cutLeft [false,false] index3742

private def index3744 : Formula × Formula := cutRight [false,false] index3742

private def index3745 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3743

private def index3746 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3743

private theorem indexEq3745 : cutSame index3745 := by
  decide +kernel

private def index3747 : Formula × Formula := cutLeft [false,false] index3746

private def index3748 : Formula × Formula := cutRight [false,false] index3746

private def index3749 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3747

private def index3750 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3747

private def index3751 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3749

private def index3752 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3749

private def index3753 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3751

private def index3754 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3751

private theorem indexEq3753 : cutSame index3753 := by
  decide +kernel

private def index3755 : Formula × Formula := cutLeft [false,false] index3754

private def index3756 : Formula × Formula := cutRight [false,false] index3754

private theorem indexEq3755 : cutSame index3755 := by
  decide +kernel

private def index3757 : Formula × Formula := cutLeft [false,false] index3756

private def index3758 : Formula × Formula := cutRight [false,false] index3756

private theorem indexEq3757 : cutSame index3757 := by
  decide +kernel

private def index3759 : Formula × Formula := cutLeft [false,false] index3758

private def index3760 : Formula × Formula := cutRight [false,false] index3758

private theorem indexEq3759 : cutSame index3759 := by
  decide +kernel

private def index3761 : Formula × Formula := cutLeft [false,false,true,false,false] index3760

private def index3762 : Formula × Formula := cutRight [false,false,true,false,false] index3760

private theorem indexEq3761 : cutSame index3761 := by
  decide +kernel

private def index3763 : Formula × Formula := cutLeft [false,false] index3762

private def index3764 : Formula × Formula := cutRight [false,false] index3762

private theorem indexEq3763 : cutSame index3763 := by
  decide +kernel

private def index3765 : Formula × Formula := cutLeft [false,false] index3764

private def index3766 : Formula × Formula := cutRight [false,false] index3764

private theorem indexEq3765 : cutSame index3765 := by
  decide +kernel

private def index3767 : Formula × Formula := cutLeft [false,false] index3766

private def index3768 : Formula × Formula := cutRight [false,false] index3766

private def index3769 : Formula × Formula := cutLeft [true] index3767

private def index3770 : Formula × Formula := cutRight [true] index3767

private theorem indexEq3769 : cutSame index3769 := by
  decide +kernel

private def index3771 : Formula × Formula := cutLeft [true] index3770

private def index3772 : Formula × Formula := cutRight [true] index3770

private theorem indexEq3771 : cutSame index3771 := by
  decide +kernel

private def index3773 : Formula × Formula := cutLeft [true] index3772

private def index3774 : Formula × Formula := cutRight [true] index3772

private theorem indexEq3773 : cutSame index3773 := by
  decide +kernel

private def index3775 : Formula × Formula := cutLeft [true] index3774

private def index3776 : Formula × Formula := cutRight [true] index3774

private theorem indexEq3775 : cutSame index3775 := by
  decide +kernel

private def index3777 : Formula × Formula := cutLeft [false] index3776

private def index3778 : Formula × Formula := cutRight [false] index3776

private theorem indexEq3777 : cutSame index3777 := by
  decide +kernel

private def index3779 : Formula × Formula := cutLeft [false,false] index3778

private def index3780 : Formula × Formula := cutRight [false,false] index3778

private theorem indexEq3779 : cutSame index3779 := by
  decide +kernel

private def index3781 : Formula × Formula := cutLeft [false,false,true,false,false] index3780

private def index3782 : Formula × Formula := cutRight [false,false,true,false,false] index3780

private theorem indexEq3781 : cutSame index3781 := by
  decide +kernel

private def index3783 : Formula × Formula := cutLeft [false,false] index3782

private def index3784 : Formula × Formula := cutRight [false,false] index3782

private theorem indexEq3783 : cutSame index3783 := by
  decide +kernel

private def index3785 : Formula × Formula := cutLeft [false,false] index3784

private def index3786 : Formula × Formula := cutRight [false,false] index3784

private theorem indexEq3785 : cutSame index3785 := by
  decide +kernel

private def index3787 : Formula × Formula := cutLeft [false,false] index3786

private def index3788 : Formula × Formula := cutRight [false,false] index3786

private def index3789 : Formula × Formula := cutLeft [true] index3787

private def index3790 : Formula × Formula := cutRight [true] index3787

private theorem indexEq3789 : cutSame index3789 := by
  decide +kernel

private def index3791 : Formula × Formula := cutLeft [true] index3790

private def index3792 : Formula × Formula := cutRight [true] index3790

private theorem indexEq3791 : cutSame index3791 := by
  decide +kernel

private def index3793 : Formula × Formula := cutLeft [true] index3792

private def index3794 : Formula × Formula := cutRight [true] index3792

private theorem indexEq3793 : cutSame index3793 := by
  decide +kernel

private theorem indexEq3794 : cutSame index3794 := by
  decide +kernel

private theorem indexEq3792 : cutSame index3792 :=
  cutJoin [true] index3792 (by rfl) (by rfl) indexEq3793 indexEq3794

private theorem indexEq3790 : cutSame index3790 :=
  cutJoin [true] index3790 (by rfl) (by rfl) indexEq3791 indexEq3792

private theorem indexEq3787 : cutSame index3787 :=
  cutJoin [true] index3787 (by rfl) (by rfl) indexEq3789 indexEq3790

private theorem indexEq3788 : cutSame index3788 := by
  decide +kernel

private theorem indexEq3786 : cutSame index3786 :=
  cutJoin [false,false] index3786 (by rfl) (by rfl) indexEq3787 indexEq3788

private theorem indexEq3784 : cutSame index3784 :=
  cutJoin [false,false] index3784 (by rfl) (by rfl) indexEq3785 indexEq3786

private theorem indexEq3782 : cutSame index3782 :=
  cutJoin [false,false] index3782 (by rfl) (by rfl) indexEq3783 indexEq3784

private theorem indexEq3780 : cutSame index3780 :=
  cutJoin [false,false,true,false,false] index3780 (by rfl) (by rfl) indexEq3781 indexEq3782

private theorem indexEq3778 : cutSame index3778 :=
  cutJoin [false,false] index3778 (by rfl) (by rfl) indexEq3779 indexEq3780

private theorem indexEq3776 : cutSame index3776 :=
  cutJoin [false] index3776 (by rfl) (by rfl) indexEq3777 indexEq3778

private theorem indexEq3774 : cutSame index3774 :=
  cutJoin [true] index3774 (by rfl) (by rfl) indexEq3775 indexEq3776

private theorem indexEq3772 : cutSame index3772 :=
  cutJoin [true] index3772 (by rfl) (by rfl) indexEq3773 indexEq3774

private theorem indexEq3770 : cutSame index3770 :=
  cutJoin [true] index3770 (by rfl) (by rfl) indexEq3771 indexEq3772

private theorem indexEq3767 : cutSame index3767 :=
  cutJoin [true] index3767 (by rfl) (by rfl) indexEq3769 indexEq3770

private theorem indexEq3768 : cutSame index3768 := by
  decide +kernel

private theorem indexEq3766 : cutSame index3766 :=
  cutJoin [false,false] index3766 (by rfl) (by rfl) indexEq3767 indexEq3768

private theorem indexEq3764 : cutSame index3764 :=
  cutJoin [false,false] index3764 (by rfl) (by rfl) indexEq3765 indexEq3766

private theorem indexEq3762 : cutSame index3762 :=
  cutJoin [false,false] index3762 (by rfl) (by rfl) indexEq3763 indexEq3764

private theorem indexEq3760 : cutSame index3760 :=
  cutJoin [false,false,true,false,false] index3760 (by rfl) (by rfl) indexEq3761 indexEq3762

private theorem indexEq3758 : cutSame index3758 :=
  cutJoin [false,false] index3758 (by rfl) (by rfl) indexEq3759 indexEq3760

private theorem indexEq3756 : cutSame index3756 :=
  cutJoin [false,false] index3756 (by rfl) (by rfl) indexEq3757 indexEq3758

private theorem indexEq3754 : cutSame index3754 :=
  cutJoin [false,false] index3754 (by rfl) (by rfl) indexEq3755 indexEq3756

private theorem indexEq3751 : cutSame index3751 :=
  cutJoin [false,true,false,false,true,false,false] index3751 (by rfl) (by rfl) indexEq3753 indexEq3754

private theorem indexEq3752 : cutSame index3752 := by
  decide +kernel

private theorem indexEq3749 : cutSame index3749 :=
  cutJoin [false,true,false,false,true,false,false] index3749 (by rfl) (by rfl) indexEq3751 indexEq3752

private def index3795 : Formula × Formula := cutLeft [false,false] index3750

private def index3796 : Formula × Formula := cutRight [false,false] index3750

private def index3797 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3795

private def index3798 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3795

private theorem indexEq3797 : cutSame index3797 := by
  decide +kernel

private def index3799 : Formula × Formula := cutLeft [false,false] index3798

private def index3800 : Formula × Formula := cutRight [false,false] index3798

private def index3801 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3799

private def index3802 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3799

private def index3803 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3801

private def index3804 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3801

private theorem indexEq3803 : cutSame index3803 := by
  decide +kernel

private def index3805 : Formula × Formula := cutLeft [false,false] index3804

private def index3806 : Formula × Formula := cutRight [false,false] index3804

private theorem indexEq3805 : cutSame index3805 := by
  decide +kernel

private def index3807 : Formula × Formula := cutLeft [false,false] index3806

private def index3808 : Formula × Formula := cutRight [false,false] index3806

private theorem indexEq3807 : cutSame index3807 := by
  decide +kernel

private def index3809 : Formula × Formula := cutLeft [false,false] index3808

private def index3810 : Formula × Formula := cutRight [false,false] index3808

private theorem indexEq3809 : cutSame index3809 := by
  decide +kernel

private def index3811 : Formula × Formula := cutLeft [false,false,true,false,false] index3810

private def index3812 : Formula × Formula := cutRight [false,false,true,false,false] index3810

private theorem indexEq3811 : cutSame index3811 := by
  decide +kernel

private def index3813 : Formula × Formula := cutLeft [false,false] index3812

private def index3814 : Formula × Formula := cutRight [false,false] index3812

private theorem indexEq3813 : cutSame index3813 := by
  decide +kernel

private def index3815 : Formula × Formula := cutLeft [false,false] index3814

private def index3816 : Formula × Formula := cutRight [false,false] index3814

private theorem indexEq3815 : cutSame index3815 := by
  decide +kernel

private def index3817 : Formula × Formula := cutLeft [false,false] index3816

private def index3818 : Formula × Formula := cutRight [false,false] index3816

private def index3819 : Formula × Formula := cutLeft [true] index3817

private def index3820 : Formula × Formula := cutRight [true] index3817

private theorem indexEq3819 : cutSame index3819 := by
  decide +kernel

private def index3821 : Formula × Formula := cutLeft [true] index3820

private def index3822 : Formula × Formula := cutRight [true] index3820

private theorem indexEq3821 : cutSame index3821 := by
  decide +kernel

private def index3823 : Formula × Formula := cutLeft [true] index3822

private def index3824 : Formula × Formula := cutRight [true] index3822

private theorem indexEq3823 : cutSame index3823 := by
  decide +kernel

private def index3825 : Formula × Formula := cutLeft [true] index3824

private def index3826 : Formula × Formula := cutRight [true] index3824

private theorem indexEq3825 : cutSame index3825 := by
  decide +kernel

private def index3827 : Formula × Formula := cutLeft [false] index3826

private def index3828 : Formula × Formula := cutRight [false] index3826

private theorem indexEq3827 : cutSame index3827 := by
  decide +kernel

private def index3829 : Formula × Formula := cutLeft [false,false] index3828

private def index3830 : Formula × Formula := cutRight [false,false] index3828

private theorem indexEq3829 : cutSame index3829 := by
  decide +kernel

private def index3831 : Formula × Formula := cutLeft [false,false,true,false,false] index3830

private def index3832 : Formula × Formula := cutRight [false,false,true,false,false] index3830

private theorem indexEq3831 : cutSame index3831 := by
  decide +kernel

private def index3833 : Formula × Formula := cutLeft [false,false] index3832

private def index3834 : Formula × Formula := cutRight [false,false] index3832

private theorem indexEq3833 : cutSame index3833 := by
  decide +kernel

private def index3835 : Formula × Formula := cutLeft [false,false] index3834

private def index3836 : Formula × Formula := cutRight [false,false] index3834

private theorem indexEq3835 : cutSame index3835 := by
  decide +kernel

private def index3837 : Formula × Formula := cutLeft [false,false] index3836

private def index3838 : Formula × Formula := cutRight [false,false] index3836

private def index3839 : Formula × Formula := cutLeft [true] index3837

private def index3840 : Formula × Formula := cutRight [true] index3837

private theorem indexEq3839 : cutSame index3839 := by
  decide +kernel

private def index3841 : Formula × Formula := cutLeft [true] index3840

private def index3842 : Formula × Formula := cutRight [true] index3840

private theorem indexEq3841 : cutSame index3841 := by
  decide +kernel

private def index3843 : Formula × Formula := cutLeft [true] index3842

private def index3844 : Formula × Formula := cutRight [true] index3842

private theorem indexEq3843 : cutSame index3843 := by
  decide +kernel

private theorem indexEq3844 : cutSame index3844 := by
  decide +kernel

private theorem indexEq3842 : cutSame index3842 :=
  cutJoin [true] index3842 (by rfl) (by rfl) indexEq3843 indexEq3844

private theorem indexEq3840 : cutSame index3840 :=
  cutJoin [true] index3840 (by rfl) (by rfl) indexEq3841 indexEq3842

private theorem indexEq3837 : cutSame index3837 :=
  cutJoin [true] index3837 (by rfl) (by rfl) indexEq3839 indexEq3840

private theorem indexEq3838 : cutSame index3838 := by
  decide +kernel

private theorem indexEq3836 : cutSame index3836 :=
  cutJoin [false,false] index3836 (by rfl) (by rfl) indexEq3837 indexEq3838

private theorem indexEq3834 : cutSame index3834 :=
  cutJoin [false,false] index3834 (by rfl) (by rfl) indexEq3835 indexEq3836

private theorem indexEq3832 : cutSame index3832 :=
  cutJoin [false,false] index3832 (by rfl) (by rfl) indexEq3833 indexEq3834

private theorem indexEq3830 : cutSame index3830 :=
  cutJoin [false,false,true,false,false] index3830 (by rfl) (by rfl) indexEq3831 indexEq3832

private theorem indexEq3828 : cutSame index3828 :=
  cutJoin [false,false] index3828 (by rfl) (by rfl) indexEq3829 indexEq3830

private theorem indexEq3826 : cutSame index3826 :=
  cutJoin [false] index3826 (by rfl) (by rfl) indexEq3827 indexEq3828

private theorem indexEq3824 : cutSame index3824 :=
  cutJoin [true] index3824 (by rfl) (by rfl) indexEq3825 indexEq3826

private theorem indexEq3822 : cutSame index3822 :=
  cutJoin [true] index3822 (by rfl) (by rfl) indexEq3823 indexEq3824

private theorem indexEq3820 : cutSame index3820 :=
  cutJoin [true] index3820 (by rfl) (by rfl) indexEq3821 indexEq3822

private theorem indexEq3817 : cutSame index3817 :=
  cutJoin [true] index3817 (by rfl) (by rfl) indexEq3819 indexEq3820

private theorem indexEq3818 : cutSame index3818 := by
  decide +kernel

private theorem indexEq3816 : cutSame index3816 :=
  cutJoin [false,false] index3816 (by rfl) (by rfl) indexEq3817 indexEq3818

private theorem indexEq3814 : cutSame index3814 :=
  cutJoin [false,false] index3814 (by rfl) (by rfl) indexEq3815 indexEq3816

private theorem indexEq3812 : cutSame index3812 :=
  cutJoin [false,false] index3812 (by rfl) (by rfl) indexEq3813 indexEq3814

private theorem indexEq3810 : cutSame index3810 :=
  cutJoin [false,false,true,false,false] index3810 (by rfl) (by rfl) indexEq3811 indexEq3812

private theorem indexEq3808 : cutSame index3808 :=
  cutJoin [false,false] index3808 (by rfl) (by rfl) indexEq3809 indexEq3810

private theorem indexEq3806 : cutSame index3806 :=
  cutJoin [false,false] index3806 (by rfl) (by rfl) indexEq3807 indexEq3808

private theorem indexEq3804 : cutSame index3804 :=
  cutJoin [false,false] index3804 (by rfl) (by rfl) indexEq3805 indexEq3806

private theorem indexEq3801 : cutSame index3801 :=
  cutJoin [false,true,false,false,true,false,false] index3801 (by rfl) (by rfl) indexEq3803 indexEq3804

private def index3845 : Formula × Formula := cutLeft [false,false] index3802

private def index3846 : Formula × Formula := cutRight [false,false] index3802

private theorem indexEq3845 : cutSame index3845 := by
  decide +kernel

private def index3847 : Formula × Formula := cutLeft [false,false] index3846

private def index3848 : Formula × Formula := cutRight [false,false] index3846

private theorem indexEq3847 : cutSame index3847 := by
  decide +kernel

private def index3849 : Formula × Formula := cutLeft [false,false] index3848

private def index3850 : Formula × Formula := cutRight [false,false] index3848

private theorem indexEq3849 : cutSame index3849 := by
  decide +kernel

private def index3851 : Formula × Formula := cutLeft [false,false,true,false,false] index3850

private def index3852 : Formula × Formula := cutRight [false,false,true,false,false] index3850

private theorem indexEq3851 : cutSame index3851 := by
  decide +kernel

private def index3853 : Formula × Formula := cutLeft [false,false] index3852

private def index3854 : Formula × Formula := cutRight [false,false] index3852

private theorem indexEq3853 : cutSame index3853 := by
  decide +kernel

private def index3855 : Formula × Formula := cutLeft [false,false] index3854

private def index3856 : Formula × Formula := cutRight [false,false] index3854

private theorem indexEq3855 : cutSame index3855 := by
  decide +kernel

private def index3857 : Formula × Formula := cutLeft [false,false] index3856

private def index3858 : Formula × Formula := cutRight [false,false] index3856

private def index3859 : Formula × Formula := cutLeft [true] index3857

private def index3860 : Formula × Formula := cutRight [true] index3857

private theorem indexEq3859 : cutSame index3859 := by
  decide +kernel

private def index3861 : Formula × Formula := cutLeft [true] index3860

private def index3862 : Formula × Formula := cutRight [true] index3860

private theorem indexEq3861 : cutSame index3861 := by
  decide +kernel

private def index3863 : Formula × Formula := cutLeft [true] index3862

private def index3864 : Formula × Formula := cutRight [true] index3862

private theorem indexEq3863 : cutSame index3863 := by
  decide +kernel

private theorem indexEq3864 : cutSame index3864 := by
  decide +kernel

private theorem indexEq3862 : cutSame index3862 :=
  cutJoin [true] index3862 (by rfl) (by rfl) indexEq3863 indexEq3864

private theorem indexEq3860 : cutSame index3860 :=
  cutJoin [true] index3860 (by rfl) (by rfl) indexEq3861 indexEq3862

private theorem indexEq3857 : cutSame index3857 :=
  cutJoin [true] index3857 (by rfl) (by rfl) indexEq3859 indexEq3860

private theorem indexEq3858 : cutSame index3858 := by
  decide +kernel

private theorem indexEq3856 : cutSame index3856 :=
  cutJoin [false,false] index3856 (by rfl) (by rfl) indexEq3857 indexEq3858

private theorem indexEq3854 : cutSame index3854 :=
  cutJoin [false,false] index3854 (by rfl) (by rfl) indexEq3855 indexEq3856

private theorem indexEq3852 : cutSame index3852 :=
  cutJoin [false,false] index3852 (by rfl) (by rfl) indexEq3853 indexEq3854

private theorem indexEq3850 : cutSame index3850 :=
  cutJoin [false,false,true,false,false] index3850 (by rfl) (by rfl) indexEq3851 indexEq3852

private theorem indexEq3848 : cutSame index3848 :=
  cutJoin [false,false] index3848 (by rfl) (by rfl) indexEq3849 indexEq3850

private theorem indexEq3846 : cutSame index3846 :=
  cutJoin [false,false] index3846 (by rfl) (by rfl) indexEq3847 indexEq3848

private theorem indexEq3802 : cutSame index3802 :=
  cutJoin [false,false] index3802 (by rfl) (by rfl) indexEq3845 indexEq3846

private theorem indexEq3799 : cutSame index3799 :=
  cutJoin [false,true,false,false,true,false,false] index3799 (by rfl) (by rfl) indexEq3801 indexEq3802

private theorem indexEq3800 : cutSame index3800 := by
  decide +kernel

private theorem indexEq3798 : cutSame index3798 :=
  cutJoin [false,false] index3798 (by rfl) (by rfl) indexEq3799 indexEq3800

private theorem indexEq3795 : cutSame index3795 :=
  cutJoin [false,true,false,false,true,false,false] index3795 (by rfl) (by rfl) indexEq3797 indexEq3798

private def index3865 : Formula × Formula := cutLeft [false,false] index3796

private def index3866 : Formula × Formula := cutRight [false,false] index3796

private theorem indexEq3865 : cutSame index3865 := by
  decide +kernel

private def index3867 : Formula × Formula := cutLeft [false,false] index3866

private def index3868 : Formula × Formula := cutRight [false,false] index3866

private theorem indexEq3867 : cutSame index3867 := by
  decide +kernel

private def index3869 : Formula × Formula := cutLeft [false,false,true,false,false] index3868

private def index3870 : Formula × Formula := cutRight [false,false,true,false,false] index3868

private theorem indexEq3869 : cutSame index3869 := by
  decide +kernel

private def index3871 : Formula × Formula := cutLeft [false,false] index3870

private def index3872 : Formula × Formula := cutRight [false,false] index3870

private theorem indexEq3871 : cutSame index3871 := by
  decide +kernel

private def index3873 : Formula × Formula := cutLeft [false,false] index3872

private def index3874 : Formula × Formula := cutRight [false,false] index3872

private theorem indexEq3873 : cutSame index3873 := by
  decide +kernel

private def index3875 : Formula × Formula := cutLeft [false,false] index3874

private def index3876 : Formula × Formula := cutRight [false,false] index3874

private def index3877 : Formula × Formula := cutLeft [true] index3875

private def index3878 : Formula × Formula := cutRight [true] index3875

private theorem indexEq3877 : cutSame index3877 := by
  decide +kernel

private def index3879 : Formula × Formula := cutLeft [true] index3878

private def index3880 : Formula × Formula := cutRight [true] index3878

private theorem indexEq3879 : cutSame index3879 := by
  decide +kernel

private def index3881 : Formula × Formula := cutLeft [true] index3880

private def index3882 : Formula × Formula := cutRight [true] index3880

private theorem indexEq3881 : cutSame index3881 := by
  decide +kernel

private def index3883 : Formula × Formula := cutLeft [true] index3882

private def index3884 : Formula × Formula := cutRight [true] index3882

private theorem indexEq3883 : cutSame index3883 := by
  decide +kernel

private def index3885 : Formula × Formula := cutLeft [false] index3884

private def index3886 : Formula × Formula := cutRight [false] index3884

private theorem indexEq3885 : cutSame index3885 := by
  decide +kernel

private def index3887 : Formula × Formula := cutLeft [false,false] index3886

private def index3888 : Formula × Formula := cutRight [false,false] index3886

private theorem indexEq3887 : cutSame index3887 := by
  decide +kernel

private def index3889 : Formula × Formula := cutLeft [false,false,true,false,false] index3888

private def index3890 : Formula × Formula := cutRight [false,false,true,false,false] index3888

private theorem indexEq3889 : cutSame index3889 := by
  decide +kernel

private def index3891 : Formula × Formula := cutLeft [false,false] index3890

private def index3892 : Formula × Formula := cutRight [false,false] index3890

private theorem indexEq3891 : cutSame index3891 := by
  decide +kernel

private def index3893 : Formula × Formula := cutLeft [false,false] index3892

private def index3894 : Formula × Formula := cutRight [false,false] index3892

private theorem indexEq3893 : cutSame index3893 := by
  decide +kernel

private def index3895 : Formula × Formula := cutLeft [false,false] index3894

private def index3896 : Formula × Formula := cutRight [false,false] index3894

private def index3897 : Formula × Formula := cutLeft [true] index3895

private def index3898 : Formula × Formula := cutRight [true] index3895

private theorem indexEq3897 : cutSame index3897 := by
  decide +kernel

private def index3899 : Formula × Formula := cutLeft [true] index3898

private def index3900 : Formula × Formula := cutRight [true] index3898

private theorem indexEq3899 : cutSame index3899 := by
  decide +kernel

private def index3901 : Formula × Formula := cutLeft [true] index3900

private def index3902 : Formula × Formula := cutRight [true] index3900

private theorem indexEq3901 : cutSame index3901 := by
  decide +kernel

private theorem indexEq3902 : cutSame index3902 := by
  decide +kernel

private theorem indexEq3900 : cutSame index3900 :=
  cutJoin [true] index3900 (by rfl) (by rfl) indexEq3901 indexEq3902

private theorem indexEq3898 : cutSame index3898 :=
  cutJoin [true] index3898 (by rfl) (by rfl) indexEq3899 indexEq3900

private theorem indexEq3895 : cutSame index3895 :=
  cutJoin [true] index3895 (by rfl) (by rfl) indexEq3897 indexEq3898

private theorem indexEq3896 : cutSame index3896 := by
  decide +kernel

private theorem indexEq3894 : cutSame index3894 :=
  cutJoin [false,false] index3894 (by rfl) (by rfl) indexEq3895 indexEq3896

private theorem indexEq3892 : cutSame index3892 :=
  cutJoin [false,false] index3892 (by rfl) (by rfl) indexEq3893 indexEq3894

private theorem indexEq3890 : cutSame index3890 :=
  cutJoin [false,false] index3890 (by rfl) (by rfl) indexEq3891 indexEq3892

private theorem indexEq3888 : cutSame index3888 :=
  cutJoin [false,false,true,false,false] index3888 (by rfl) (by rfl) indexEq3889 indexEq3890

private theorem indexEq3886 : cutSame index3886 :=
  cutJoin [false,false] index3886 (by rfl) (by rfl) indexEq3887 indexEq3888

private theorem indexEq3884 : cutSame index3884 :=
  cutJoin [false] index3884 (by rfl) (by rfl) indexEq3885 indexEq3886

private theorem indexEq3882 : cutSame index3882 :=
  cutJoin [true] index3882 (by rfl) (by rfl) indexEq3883 indexEq3884

private theorem indexEq3880 : cutSame index3880 :=
  cutJoin [true] index3880 (by rfl) (by rfl) indexEq3881 indexEq3882

private theorem indexEq3878 : cutSame index3878 :=
  cutJoin [true] index3878 (by rfl) (by rfl) indexEq3879 indexEq3880

private theorem indexEq3875 : cutSame index3875 :=
  cutJoin [true] index3875 (by rfl) (by rfl) indexEq3877 indexEq3878

private theorem indexEq3876 : cutSame index3876 := by
  decide +kernel

private theorem indexEq3874 : cutSame index3874 :=
  cutJoin [false,false] index3874 (by rfl) (by rfl) indexEq3875 indexEq3876

private theorem indexEq3872 : cutSame index3872 :=
  cutJoin [false,false] index3872 (by rfl) (by rfl) indexEq3873 indexEq3874

private theorem indexEq3870 : cutSame index3870 :=
  cutJoin [false,false] index3870 (by rfl) (by rfl) indexEq3871 indexEq3872

private theorem indexEq3868 : cutSame index3868 :=
  cutJoin [false,false,true,false,false] index3868 (by rfl) (by rfl) indexEq3869 indexEq3870

private theorem indexEq3866 : cutSame index3866 :=
  cutJoin [false,false] index3866 (by rfl) (by rfl) indexEq3867 indexEq3868

private theorem indexEq3796 : cutSame index3796 :=
  cutJoin [false,false] index3796 (by rfl) (by rfl) indexEq3865 indexEq3866

private theorem indexEq3750 : cutSame index3750 :=
  cutJoin [false,false] index3750 (by rfl) (by rfl) indexEq3795 indexEq3796

private theorem indexEq3747 : cutSame index3747 :=
  cutJoin [false,true,false,false,true,false,false] index3747 (by rfl) (by rfl) indexEq3749 indexEq3750

private theorem indexEq3748 : cutSame index3748 := by
  decide +kernel

private theorem indexEq3746 : cutSame index3746 :=
  cutJoin [false,false] index3746 (by rfl) (by rfl) indexEq3747 indexEq3748

private theorem indexEq3743 : cutSame index3743 :=
  cutJoin [false,true,false,false,true,false,false] index3743 (by rfl) (by rfl) indexEq3745 indexEq3746

private def index3903 : Formula × Formula := cutLeft [false,false,true,false,false,true,false,false] index3744

private def index3904 : Formula × Formula := cutRight [false,false,true,false,false,true,false,false] index3744

private theorem indexEq3903 : cutSame index3903 := by
  decide +kernel

private def index3905 : Formula × Formula := cutLeft [false,false] index3904

private def index3906 : Formula × Formula := cutRight [false,false] index3904

private def index3907 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3905

private def index3908 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3905

private theorem indexEq3907 : cutSame index3907 := by
  decide +kernel

private def index3909 : Formula × Formula := cutLeft [false,false] index3908

private def index3910 : Formula × Formula := cutRight [false,false] index3908

private def index3911 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3909

private def index3912 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3909

private def index3913 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3911

private def index3914 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3911

private def index3915 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3913

private def index3916 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3913

private def index3917 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3915

private def index3918 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3915

private theorem indexEq3917 : cutSame index3917 := by
  decide +kernel

private def index3919 : Formula × Formula := cutLeft [false,false] index3918

private def index3920 : Formula × Formula := cutRight [false,false] index3918

private theorem indexEq3919 : cutSame index3919 := by
  decide +kernel

private def index3921 : Formula × Formula := cutLeft [false,false] index3920

private def index3922 : Formula × Formula := cutRight [false,false] index3920

private theorem indexEq3921 : cutSame index3921 := by
  decide +kernel

private def index3923 : Formula × Formula := cutLeft [false,false] index3922

private def index3924 : Formula × Formula := cutRight [false,false] index3922

private theorem indexEq3923 : cutSame index3923 := by
  decide +kernel

private def index3925 : Formula × Formula := cutLeft [false,false,true,false,false] index3924

private def index3926 : Formula × Formula := cutRight [false,false,true,false,false] index3924

private theorem indexEq3925 : cutSame index3925 := by
  decide +kernel

private def index3927 : Formula × Formula := cutLeft [false,false] index3926

private def index3928 : Formula × Formula := cutRight [false,false] index3926

private theorem indexEq3927 : cutSame index3927 := by
  decide +kernel

private def index3929 : Formula × Formula := cutLeft [false,false] index3928

private def index3930 : Formula × Formula := cutRight [false,false] index3928

private theorem indexEq3929 : cutSame index3929 := by
  decide +kernel

private def index3931 : Formula × Formula := cutLeft [false,false] index3930

private def index3932 : Formula × Formula := cutRight [false,false] index3930

private def index3933 : Formula × Formula := cutLeft [true] index3931

private def index3934 : Formula × Formula := cutRight [true] index3931

private theorem indexEq3933 : cutSame index3933 := by
  decide +kernel

private def index3935 : Formula × Formula := cutLeft [true] index3934

private def index3936 : Formula × Formula := cutRight [true] index3934

private theorem indexEq3935 : cutSame index3935 := by
  decide +kernel

private def index3937 : Formula × Formula := cutLeft [true] index3936

private def index3938 : Formula × Formula := cutRight [true] index3936

private theorem indexEq3937 : cutSame index3937 := by
  decide +kernel

private def index3939 : Formula × Formula := cutLeft [true] index3938

private def index3940 : Formula × Formula := cutRight [true] index3938

private theorem indexEq3939 : cutSame index3939 := by
  decide +kernel

private def index3941 : Formula × Formula := cutLeft [false] index3940

private def index3942 : Formula × Formula := cutRight [false] index3940

private theorem indexEq3941 : cutSame index3941 := by
  decide +kernel

private def index3943 : Formula × Formula := cutLeft [false,false] index3942

private def index3944 : Formula × Formula := cutRight [false,false] index3942

private theorem indexEq3943 : cutSame index3943 := by
  decide +kernel

private def index3945 : Formula × Formula := cutLeft [false,false,true,false,false] index3944

private def index3946 : Formula × Formula := cutRight [false,false,true,false,false] index3944

private theorem indexEq3945 : cutSame index3945 := by
  decide +kernel

private def index3947 : Formula × Formula := cutLeft [false,false] index3946

private def index3948 : Formula × Formula := cutRight [false,false] index3946

private theorem indexEq3947 : cutSame index3947 := by
  decide +kernel

private def index3949 : Formula × Formula := cutLeft [false,false] index3948

private def index3950 : Formula × Formula := cutRight [false,false] index3948

private theorem indexEq3949 : cutSame index3949 := by
  decide +kernel

private def index3951 : Formula × Formula := cutLeft [false,false] index3950

private def index3952 : Formula × Formula := cutRight [false,false] index3950

private def index3953 : Formula × Formula := cutLeft [true] index3951

private def index3954 : Formula × Formula := cutRight [true] index3951

private theorem indexEq3953 : cutSame index3953 := by
  decide +kernel

private def index3955 : Formula × Formula := cutLeft [true] index3954

private def index3956 : Formula × Formula := cutRight [true] index3954

private theorem indexEq3955 : cutSame index3955 := by
  decide +kernel

private def index3957 : Formula × Formula := cutLeft [true] index3956

private def index3958 : Formula × Formula := cutRight [true] index3956

private theorem indexEq3957 : cutSame index3957 := by
  decide +kernel

private theorem indexEq3958 : cutSame index3958 := by
  decide +kernel

private theorem indexEq3956 : cutSame index3956 :=
  cutJoin [true] index3956 (by rfl) (by rfl) indexEq3957 indexEq3958

private theorem indexEq3954 : cutSame index3954 :=
  cutJoin [true] index3954 (by rfl) (by rfl) indexEq3955 indexEq3956

private theorem indexEq3951 : cutSame index3951 :=
  cutJoin [true] index3951 (by rfl) (by rfl) indexEq3953 indexEq3954

private theorem indexEq3952 : cutSame index3952 := by
  decide +kernel

private theorem indexEq3950 : cutSame index3950 :=
  cutJoin [false,false] index3950 (by rfl) (by rfl) indexEq3951 indexEq3952

private theorem indexEq3948 : cutSame index3948 :=
  cutJoin [false,false] index3948 (by rfl) (by rfl) indexEq3949 indexEq3950

private theorem indexEq3946 : cutSame index3946 :=
  cutJoin [false,false] index3946 (by rfl) (by rfl) indexEq3947 indexEq3948

private theorem indexEq3944 : cutSame index3944 :=
  cutJoin [false,false,true,false,false] index3944 (by rfl) (by rfl) indexEq3945 indexEq3946

private theorem indexEq3942 : cutSame index3942 :=
  cutJoin [false,false] index3942 (by rfl) (by rfl) indexEq3943 indexEq3944

private theorem indexEq3940 : cutSame index3940 :=
  cutJoin [false] index3940 (by rfl) (by rfl) indexEq3941 indexEq3942

private theorem indexEq3938 : cutSame index3938 :=
  cutJoin [true] index3938 (by rfl) (by rfl) indexEq3939 indexEq3940

private theorem indexEq3936 : cutSame index3936 :=
  cutJoin [true] index3936 (by rfl) (by rfl) indexEq3937 indexEq3938

private theorem indexEq3934 : cutSame index3934 :=
  cutJoin [true] index3934 (by rfl) (by rfl) indexEq3935 indexEq3936

private theorem indexEq3931 : cutSame index3931 :=
  cutJoin [true] index3931 (by rfl) (by rfl) indexEq3933 indexEq3934

private theorem indexEq3932 : cutSame index3932 := by
  decide +kernel

private theorem indexEq3930 : cutSame index3930 :=
  cutJoin [false,false] index3930 (by rfl) (by rfl) indexEq3931 indexEq3932

private theorem indexEq3928 : cutSame index3928 :=
  cutJoin [false,false] index3928 (by rfl) (by rfl) indexEq3929 indexEq3930

private theorem indexEq3926 : cutSame index3926 :=
  cutJoin [false,false] index3926 (by rfl) (by rfl) indexEq3927 indexEq3928

private theorem indexEq3924 : cutSame index3924 :=
  cutJoin [false,false,true,false,false] index3924 (by rfl) (by rfl) indexEq3925 indexEq3926

private theorem indexEq3922 : cutSame index3922 :=
  cutJoin [false,false] index3922 (by rfl) (by rfl) indexEq3923 indexEq3924

private theorem indexEq3920 : cutSame index3920 :=
  cutJoin [false,false] index3920 (by rfl) (by rfl) indexEq3921 indexEq3922

private theorem indexEq3918 : cutSame index3918 :=
  cutJoin [false,false] index3918 (by rfl) (by rfl) indexEq3919 indexEq3920

private theorem indexEq3915 : cutSame index3915 :=
  cutJoin [false,true,false,false,true,false,false] index3915 (by rfl) (by rfl) indexEq3917 indexEq3918

private theorem indexEq3916 : cutSame index3916 := by
  decide +kernel

private theorem indexEq3913 : cutSame index3913 :=
  cutJoin [false,true,false,false,true,false,false] index3913 (by rfl) (by rfl) indexEq3915 indexEq3916

private def index3959 : Formula × Formula := cutLeft [false,false] index3914

private def index3960 : Formula × Formula := cutRight [false,false] index3914

private def index3961 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3959

private def index3962 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3959

private theorem indexEq3961 : cutSame index3961 := by
  decide +kernel

private def index3963 : Formula × Formula := cutLeft [false,false] index3962

private def index3964 : Formula × Formula := cutRight [false,false] index3962

private def index3965 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3963

private def index3966 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3963

private def index3967 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index3965

private def index3968 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index3965

private theorem indexEq3967 : cutSame index3967 := by
  decide +kernel

private def index3969 : Formula × Formula := cutLeft [false,false] index3968

private def index3970 : Formula × Formula := cutRight [false,false] index3968

private theorem indexEq3969 : cutSame index3969 := by
  decide +kernel

private def index3971 : Formula × Formula := cutLeft [false,false] index3970

private def index3972 : Formula × Formula := cutRight [false,false] index3970

private theorem indexEq3971 : cutSame index3971 := by
  decide +kernel

private def index3973 : Formula × Formula := cutLeft [false,false] index3972

private def index3974 : Formula × Formula := cutRight [false,false] index3972

private theorem indexEq3973 : cutSame index3973 := by
  decide +kernel

private def index3975 : Formula × Formula := cutLeft [false,false,true,false,false] index3974

private def index3976 : Formula × Formula := cutRight [false,false,true,false,false] index3974

private theorem indexEq3975 : cutSame index3975 := by
  decide +kernel

private def index3977 : Formula × Formula := cutLeft [false,false] index3976

private def index3978 : Formula × Formula := cutRight [false,false] index3976

private theorem indexEq3977 : cutSame index3977 := by
  decide +kernel

private def index3979 : Formula × Formula := cutLeft [false,false] index3978

private def index3980 : Formula × Formula := cutRight [false,false] index3978

private theorem indexEq3979 : cutSame index3979 := by
  decide +kernel

private def index3981 : Formula × Formula := cutLeft [false,false] index3980

private def index3982 : Formula × Formula := cutRight [false,false] index3980

private def index3983 : Formula × Formula := cutLeft [true] index3981

private def index3984 : Formula × Formula := cutRight [true] index3981

private theorem indexEq3983 : cutSame index3983 := by
  decide +kernel

private def index3985 : Formula × Formula := cutLeft [true] index3984

private def index3986 : Formula × Formula := cutRight [true] index3984

private theorem indexEq3985 : cutSame index3985 := by
  decide +kernel

private def index3987 : Formula × Formula := cutLeft [true] index3986

private def index3988 : Formula × Formula := cutRight [true] index3986

private theorem indexEq3987 : cutSame index3987 := by
  decide +kernel

private def index3989 : Formula × Formula := cutLeft [true] index3988

private def index3990 : Formula × Formula := cutRight [true] index3988

private theorem indexEq3989 : cutSame index3989 := by
  decide +kernel

private def index3991 : Formula × Formula := cutLeft [false] index3990

private def index3992 : Formula × Formula := cutRight [false] index3990

private theorem indexEq3991 : cutSame index3991 := by
  decide +kernel

private def index3993 : Formula × Formula := cutLeft [false,false] index3992

private def index3994 : Formula × Formula := cutRight [false,false] index3992

private theorem indexEq3993 : cutSame index3993 := by
  decide +kernel

private def index3995 : Formula × Formula := cutLeft [false,false,true,false,false] index3994

private def index3996 : Formula × Formula := cutRight [false,false,true,false,false] index3994

private theorem indexEq3995 : cutSame index3995 := by
  decide +kernel

private def index3997 : Formula × Formula := cutLeft [false,false] index3996

private def index3998 : Formula × Formula := cutRight [false,false] index3996

private theorem indexEq3997 : cutSame index3997 := by
  decide +kernel

private def index3999 : Formula × Formula := cutLeft [false,false] index3998

private def index4000 : Formula × Formula := cutRight [false,false] index3998

private theorem indexEq3999 : cutSame index3999 := by
  decide +kernel

private def index4001 : Formula × Formula := cutLeft [false,false] index4000

private def index4002 : Formula × Formula := cutRight [false,false] index4000

private def index4003 : Formula × Formula := cutLeft [true] index4001

private def index4004 : Formula × Formula := cutRight [true] index4001

private theorem indexEq4003 : cutSame index4003 := by
  decide +kernel

private def index4005 : Formula × Formula := cutLeft [true] index4004

private def index4006 : Formula × Formula := cutRight [true] index4004

private theorem indexEq4005 : cutSame index4005 := by
  decide +kernel

private def index4007 : Formula × Formula := cutLeft [true] index4006

private def index4008 : Formula × Formula := cutRight [true] index4006

private theorem indexEq4007 : cutSame index4007 := by
  decide +kernel

private theorem indexEq4008 : cutSame index4008 := by
  decide +kernel

private theorem indexEq4006 : cutSame index4006 :=
  cutJoin [true] index4006 (by rfl) (by rfl) indexEq4007 indexEq4008

private theorem indexEq4004 : cutSame index4004 :=
  cutJoin [true] index4004 (by rfl) (by rfl) indexEq4005 indexEq4006

private theorem indexEq4001 : cutSame index4001 :=
  cutJoin [true] index4001 (by rfl) (by rfl) indexEq4003 indexEq4004

private theorem indexEq4002 : cutSame index4002 := by
  decide +kernel

private theorem indexEq4000 : cutSame index4000 :=
  cutJoin [false,false] index4000 (by rfl) (by rfl) indexEq4001 indexEq4002

private theorem indexEq3998 : cutSame index3998 :=
  cutJoin [false,false] index3998 (by rfl) (by rfl) indexEq3999 indexEq4000

private theorem indexEq3996 : cutSame index3996 :=
  cutJoin [false,false] index3996 (by rfl) (by rfl) indexEq3997 indexEq3998

private theorem indexEq3994 : cutSame index3994 :=
  cutJoin [false,false,true,false,false] index3994 (by rfl) (by rfl) indexEq3995 indexEq3996

private theorem indexEq3992 : cutSame index3992 :=
  cutJoin [false,false] index3992 (by rfl) (by rfl) indexEq3993 indexEq3994

private theorem indexEq3990 : cutSame index3990 :=
  cutJoin [false] index3990 (by rfl) (by rfl) indexEq3991 indexEq3992

private theorem indexEq3988 : cutSame index3988 :=
  cutJoin [true] index3988 (by rfl) (by rfl) indexEq3989 indexEq3990

private theorem indexEq3986 : cutSame index3986 :=
  cutJoin [true] index3986 (by rfl) (by rfl) indexEq3987 indexEq3988

private theorem indexEq3984 : cutSame index3984 :=
  cutJoin [true] index3984 (by rfl) (by rfl) indexEq3985 indexEq3986

private theorem indexEq3981 : cutSame index3981 :=
  cutJoin [true] index3981 (by rfl) (by rfl) indexEq3983 indexEq3984

private theorem indexEq3982 : cutSame index3982 := by
  decide +kernel

private theorem indexEq3980 : cutSame index3980 :=
  cutJoin [false,false] index3980 (by rfl) (by rfl) indexEq3981 indexEq3982

private theorem indexEq3978 : cutSame index3978 :=
  cutJoin [false,false] index3978 (by rfl) (by rfl) indexEq3979 indexEq3980

private theorem indexEq3976 : cutSame index3976 :=
  cutJoin [false,false] index3976 (by rfl) (by rfl) indexEq3977 indexEq3978

private theorem indexEq3974 : cutSame index3974 :=
  cutJoin [false,false,true,false,false] index3974 (by rfl) (by rfl) indexEq3975 indexEq3976

private theorem indexEq3972 : cutSame index3972 :=
  cutJoin [false,false] index3972 (by rfl) (by rfl) indexEq3973 indexEq3974

private theorem indexEq3970 : cutSame index3970 :=
  cutJoin [false,false] index3970 (by rfl) (by rfl) indexEq3971 indexEq3972

private theorem indexEq3968 : cutSame index3968 :=
  cutJoin [false,false] index3968 (by rfl) (by rfl) indexEq3969 indexEq3970

private theorem indexEq3965 : cutSame index3965 :=
  cutJoin [false,true,false,false,true,false,false] index3965 (by rfl) (by rfl) indexEq3967 indexEq3968

private def index4009 : Formula × Formula := cutLeft [false,false] index3966

private def index4010 : Formula × Formula := cutRight [false,false] index3966

private theorem indexEq4009 : cutSame index4009 := by
  decide +kernel

private def index4011 : Formula × Formula := cutLeft [false,false] index4010

private def index4012 : Formula × Formula := cutRight [false,false] index4010

private theorem indexEq4011 : cutSame index4011 := by
  decide +kernel

private def index4013 : Formula × Formula := cutLeft [false,false] index4012

private def index4014 : Formula × Formula := cutRight [false,false] index4012

private theorem indexEq4013 : cutSame index4013 := by
  decide +kernel

private def index4015 : Formula × Formula := cutLeft [false,false,true,false,false] index4014

private def index4016 : Formula × Formula := cutRight [false,false,true,false,false] index4014

private theorem indexEq4015 : cutSame index4015 := by
  decide +kernel

private def index4017 : Formula × Formula := cutLeft [false,false] index4016

private def index4018 : Formula × Formula := cutRight [false,false] index4016

private theorem indexEq4017 : cutSame index4017 := by
  decide +kernel

private def index4019 : Formula × Formula := cutLeft [false,false] index4018

private def index4020 : Formula × Formula := cutRight [false,false] index4018

private theorem indexEq4019 : cutSame index4019 := by
  decide +kernel

private def index4021 : Formula × Formula := cutLeft [false,false] index4020

private def index4022 : Formula × Formula := cutRight [false,false] index4020

private def index4023 : Formula × Formula := cutLeft [true] index4021

private def index4024 : Formula × Formula := cutRight [true] index4021

private theorem indexEq4023 : cutSame index4023 := by
  decide +kernel

private def index4025 : Formula × Formula := cutLeft [true] index4024

private def index4026 : Formula × Formula := cutRight [true] index4024

private theorem indexEq4025 : cutSame index4025 := by
  decide +kernel

private def index4027 : Formula × Formula := cutLeft [true] index4026

private def index4028 : Formula × Formula := cutRight [true] index4026

private theorem indexEq4027 : cutSame index4027 := by
  decide +kernel

private theorem indexEq4028 : cutSame index4028 := by
  decide +kernel

private theorem indexEq4026 : cutSame index4026 :=
  cutJoin [true] index4026 (by rfl) (by rfl) indexEq4027 indexEq4028

private theorem indexEq4024 : cutSame index4024 :=
  cutJoin [true] index4024 (by rfl) (by rfl) indexEq4025 indexEq4026

private theorem indexEq4021 : cutSame index4021 :=
  cutJoin [true] index4021 (by rfl) (by rfl) indexEq4023 indexEq4024

private theorem indexEq4022 : cutSame index4022 := by
  decide +kernel

private theorem indexEq4020 : cutSame index4020 :=
  cutJoin [false,false] index4020 (by rfl) (by rfl) indexEq4021 indexEq4022

private theorem indexEq4018 : cutSame index4018 :=
  cutJoin [false,false] index4018 (by rfl) (by rfl) indexEq4019 indexEq4020

private theorem indexEq4016 : cutSame index4016 :=
  cutJoin [false,false] index4016 (by rfl) (by rfl) indexEq4017 indexEq4018

private theorem indexEq4014 : cutSame index4014 :=
  cutJoin [false,false,true,false,false] index4014 (by rfl) (by rfl) indexEq4015 indexEq4016

private theorem indexEq4012 : cutSame index4012 :=
  cutJoin [false,false] index4012 (by rfl) (by rfl) indexEq4013 indexEq4014

private theorem indexEq4010 : cutSame index4010 :=
  cutJoin [false,false] index4010 (by rfl) (by rfl) indexEq4011 indexEq4012

private theorem indexEq3966 : cutSame index3966 :=
  cutJoin [false,false] index3966 (by rfl) (by rfl) indexEq4009 indexEq4010

private theorem indexEq3963 : cutSame index3963 :=
  cutJoin [false,true,false,false,true,false,false] index3963 (by rfl) (by rfl) indexEq3965 indexEq3966

private theorem indexEq3964 : cutSame index3964 := by
  decide +kernel

private theorem indexEq3962 : cutSame index3962 :=
  cutJoin [false,false] index3962 (by rfl) (by rfl) indexEq3963 indexEq3964

private theorem indexEq3959 : cutSame index3959 :=
  cutJoin [false,true,false,false,true,false,false] index3959 (by rfl) (by rfl) indexEq3961 indexEq3962

private def index4029 : Formula × Formula := cutLeft [false,false] index3960

private def index4030 : Formula × Formula := cutRight [false,false] index3960

private theorem indexEq4029 : cutSame index4029 := by
  decide +kernel

private def index4031 : Formula × Formula := cutLeft [false,false] index4030

private def index4032 : Formula × Formula := cutRight [false,false] index4030

private theorem indexEq4031 : cutSame index4031 := by
  decide +kernel

private def index4033 : Formula × Formula := cutLeft [false,false,true,false,false] index4032

private def index4034 : Formula × Formula := cutRight [false,false,true,false,false] index4032

private theorem indexEq4033 : cutSame index4033 := by
  decide +kernel

private def index4035 : Formula × Formula := cutLeft [false,false] index4034

private def index4036 : Formula × Formula := cutRight [false,false] index4034

private theorem indexEq4035 : cutSame index4035 := by
  decide +kernel

private def index4037 : Formula × Formula := cutLeft [false,false] index4036

private def index4038 : Formula × Formula := cutRight [false,false] index4036

private theorem indexEq4037 : cutSame index4037 := by
  decide +kernel

private def index4039 : Formula × Formula := cutLeft [false,false] index4038

private def index4040 : Formula × Formula := cutRight [false,false] index4038

private def index4041 : Formula × Formula := cutLeft [true] index4039

private def index4042 : Formula × Formula := cutRight [true] index4039

private theorem indexEq4041 : cutSame index4041 := by
  decide +kernel

private def index4043 : Formula × Formula := cutLeft [true] index4042

private def index4044 : Formula × Formula := cutRight [true] index4042

private theorem indexEq4043 : cutSame index4043 := by
  decide +kernel

private def index4045 : Formula × Formula := cutLeft [true] index4044

private def index4046 : Formula × Formula := cutRight [true] index4044

private theorem indexEq4045 : cutSame index4045 := by
  decide +kernel

private def index4047 : Formula × Formula := cutLeft [true] index4046

private def index4048 : Formula × Formula := cutRight [true] index4046

private theorem indexEq4047 : cutSame index4047 := by
  decide +kernel

private def index4049 : Formula × Formula := cutLeft [false] index4048

private def index4050 : Formula × Formula := cutRight [false] index4048

private theorem indexEq4049 : cutSame index4049 := by
  decide +kernel

private def index4051 : Formula × Formula := cutLeft [false,false] index4050

private def index4052 : Formula × Formula := cutRight [false,false] index4050

private theorem indexEq4051 : cutSame index4051 := by
  decide +kernel

private def index4053 : Formula × Formula := cutLeft [false,false,true,false,false] index4052

private def index4054 : Formula × Formula := cutRight [false,false,true,false,false] index4052

private theorem indexEq4053 : cutSame index4053 := by
  decide +kernel

private def index4055 : Formula × Formula := cutLeft [false,false] index4054

private def index4056 : Formula × Formula := cutRight [false,false] index4054

private theorem indexEq4055 : cutSame index4055 := by
  decide +kernel

private def index4057 : Formula × Formula := cutLeft [false,false] index4056

private def index4058 : Formula × Formula := cutRight [false,false] index4056

private theorem indexEq4057 : cutSame index4057 := by
  decide +kernel

private def index4059 : Formula × Formula := cutLeft [false,false] index4058

private def index4060 : Formula × Formula := cutRight [false,false] index4058

private def index4061 : Formula × Formula := cutLeft [true] index4059

private def index4062 : Formula × Formula := cutRight [true] index4059

private theorem indexEq4061 : cutSame index4061 := by
  decide +kernel

private def index4063 : Formula × Formula := cutLeft [true] index4062

private def index4064 : Formula × Formula := cutRight [true] index4062

private theorem indexEq4063 : cutSame index4063 := by
  decide +kernel

private def index4065 : Formula × Formula := cutLeft [true] index4064

private def index4066 : Formula × Formula := cutRight [true] index4064

private theorem indexEq4065 : cutSame index4065 := by
  decide +kernel

private theorem indexEq4066 : cutSame index4066 := by
  decide +kernel

private theorem indexEq4064 : cutSame index4064 :=
  cutJoin [true] index4064 (by rfl) (by rfl) indexEq4065 indexEq4066

private theorem indexEq4062 : cutSame index4062 :=
  cutJoin [true] index4062 (by rfl) (by rfl) indexEq4063 indexEq4064

private theorem indexEq4059 : cutSame index4059 :=
  cutJoin [true] index4059 (by rfl) (by rfl) indexEq4061 indexEq4062

private theorem indexEq4060 : cutSame index4060 := by
  decide +kernel

private theorem indexEq4058 : cutSame index4058 :=
  cutJoin [false,false] index4058 (by rfl) (by rfl) indexEq4059 indexEq4060

private theorem indexEq4056 : cutSame index4056 :=
  cutJoin [false,false] index4056 (by rfl) (by rfl) indexEq4057 indexEq4058

private theorem indexEq4054 : cutSame index4054 :=
  cutJoin [false,false] index4054 (by rfl) (by rfl) indexEq4055 indexEq4056

private theorem indexEq4052 : cutSame index4052 :=
  cutJoin [false,false,true,false,false] index4052 (by rfl) (by rfl) indexEq4053 indexEq4054

private theorem indexEq4050 : cutSame index4050 :=
  cutJoin [false,false] index4050 (by rfl) (by rfl) indexEq4051 indexEq4052

private theorem indexEq4048 : cutSame index4048 :=
  cutJoin [false] index4048 (by rfl) (by rfl) indexEq4049 indexEq4050

private theorem indexEq4046 : cutSame index4046 :=
  cutJoin [true] index4046 (by rfl) (by rfl) indexEq4047 indexEq4048

private theorem indexEq4044 : cutSame index4044 :=
  cutJoin [true] index4044 (by rfl) (by rfl) indexEq4045 indexEq4046

private theorem indexEq4042 : cutSame index4042 :=
  cutJoin [true] index4042 (by rfl) (by rfl) indexEq4043 indexEq4044

private theorem indexEq4039 : cutSame index4039 :=
  cutJoin [true] index4039 (by rfl) (by rfl) indexEq4041 indexEq4042

private theorem indexEq4040 : cutSame index4040 := by
  decide +kernel

private theorem indexEq4038 : cutSame index4038 :=
  cutJoin [false,false] index4038 (by rfl) (by rfl) indexEq4039 indexEq4040

private theorem indexEq4036 : cutSame index4036 :=
  cutJoin [false,false] index4036 (by rfl) (by rfl) indexEq4037 indexEq4038

private theorem indexEq4034 : cutSame index4034 :=
  cutJoin [false,false] index4034 (by rfl) (by rfl) indexEq4035 indexEq4036

private theorem indexEq4032 : cutSame index4032 :=
  cutJoin [false,false,true,false,false] index4032 (by rfl) (by rfl) indexEq4033 indexEq4034

private theorem indexEq4030 : cutSame index4030 :=
  cutJoin [false,false] index4030 (by rfl) (by rfl) indexEq4031 indexEq4032

private theorem indexEq3960 : cutSame index3960 :=
  cutJoin [false,false] index3960 (by rfl) (by rfl) indexEq4029 indexEq4030

private theorem indexEq3914 : cutSame index3914 :=
  cutJoin [false,false] index3914 (by rfl) (by rfl) indexEq3959 indexEq3960

private theorem indexEq3911 : cutSame index3911 :=
  cutJoin [false,true,false,false,true,false,false] index3911 (by rfl) (by rfl) indexEq3913 indexEq3914

private def index4067 : Formula × Formula := cutLeft [false,false] index3912

private def index4068 : Formula × Formula := cutRight [false,false] index3912

private def index4069 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4067

private def index4070 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4067

private theorem indexEq4069 : cutSame index4069 := by
  decide +kernel

private def index4071 : Formula × Formula := cutLeft [false,false] index4070

private def index4072 : Formula × Formula := cutRight [false,false] index4070

private def index4073 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4071

private def index4074 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4071

private def index4075 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4073

private def index4076 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4073

private def index4077 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4075

private def index4078 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4075

private theorem indexEq4077 : cutSame index4077 := by
  decide +kernel

private def index4079 : Formula × Formula := cutLeft [false,false] index4078

private def index4080 : Formula × Formula := cutRight [false,false] index4078

private theorem indexEq4079 : cutSame index4079 := by
  decide +kernel

private def index4081 : Formula × Formula := cutLeft [false,false] index4080

private def index4082 : Formula × Formula := cutRight [false,false] index4080

private theorem indexEq4081 : cutSame index4081 := by
  decide +kernel

private def index4083 : Formula × Formula := cutLeft [false,false] index4082

private def index4084 : Formula × Formula := cutRight [false,false] index4082

private theorem indexEq4083 : cutSame index4083 := by
  decide +kernel

private def index4085 : Formula × Formula := cutLeft [false,false,true,false,false] index4084

private def index4086 : Formula × Formula := cutRight [false,false,true,false,false] index4084

private theorem indexEq4085 : cutSame index4085 := by
  decide +kernel

private def index4087 : Formula × Formula := cutLeft [false,false] index4086

private def index4088 : Formula × Formula := cutRight [false,false] index4086

private theorem indexEq4087 : cutSame index4087 := by
  decide +kernel

private def index4089 : Formula × Formula := cutLeft [false,false] index4088

private def index4090 : Formula × Formula := cutRight [false,false] index4088

private theorem indexEq4089 : cutSame index4089 := by
  decide +kernel

private def index4091 : Formula × Formula := cutLeft [false,false] index4090

private def index4092 : Formula × Formula := cutRight [false,false] index4090

private def index4093 : Formula × Formula := cutLeft [true] index4091

private def index4094 : Formula × Formula := cutRight [true] index4091

private theorem indexEq4093 : cutSame index4093 := by
  decide +kernel

private def index4095 : Formula × Formula := cutLeft [true] index4094

private def index4096 : Formula × Formula := cutRight [true] index4094

private theorem indexEq4095 : cutSame index4095 := by
  decide +kernel

private def index4097 : Formula × Formula := cutLeft [true] index4096

private def index4098 : Formula × Formula := cutRight [true] index4096

private theorem indexEq4097 : cutSame index4097 := by
  decide +kernel

private def index4099 : Formula × Formula := cutLeft [true] index4098

private def index4100 : Formula × Formula := cutRight [true] index4098

private theorem indexEq4099 : cutSame index4099 := by
  decide +kernel

private def index4101 : Formula × Formula := cutLeft [false] index4100

private def index4102 : Formula × Formula := cutRight [false] index4100

private theorem indexEq4101 : cutSame index4101 := by
  decide +kernel

private def index4103 : Formula × Formula := cutLeft [false,false] index4102

private def index4104 : Formula × Formula := cutRight [false,false] index4102

private theorem indexEq4103 : cutSame index4103 := by
  decide +kernel

private def index4105 : Formula × Formula := cutLeft [false,false,true,false,false] index4104

private def index4106 : Formula × Formula := cutRight [false,false,true,false,false] index4104

private theorem indexEq4105 : cutSame index4105 := by
  decide +kernel

private def index4107 : Formula × Formula := cutLeft [false,false] index4106

private def index4108 : Formula × Formula := cutRight [false,false] index4106

private theorem indexEq4107 : cutSame index4107 := by
  decide +kernel

private def index4109 : Formula × Formula := cutLeft [false,false] index4108

private def index4110 : Formula × Formula := cutRight [false,false] index4108

private theorem indexEq4109 : cutSame index4109 := by
  decide +kernel

private def index4111 : Formula × Formula := cutLeft [false,false] index4110

private def index4112 : Formula × Formula := cutRight [false,false] index4110

private def index4113 : Formula × Formula := cutLeft [true] index4111

private def index4114 : Formula × Formula := cutRight [true] index4111

private theorem indexEq4113 : cutSame index4113 := by
  decide +kernel

private def index4115 : Formula × Formula := cutLeft [true] index4114

private def index4116 : Formula × Formula := cutRight [true] index4114

private theorem indexEq4115 : cutSame index4115 := by
  decide +kernel

private def index4117 : Formula × Formula := cutLeft [true] index4116

private def index4118 : Formula × Formula := cutRight [true] index4116

private theorem indexEq4117 : cutSame index4117 := by
  decide +kernel

private theorem indexEq4118 : cutSame index4118 := by
  decide +kernel

private theorem indexEq4116 : cutSame index4116 :=
  cutJoin [true] index4116 (by rfl) (by rfl) indexEq4117 indexEq4118

private theorem indexEq4114 : cutSame index4114 :=
  cutJoin [true] index4114 (by rfl) (by rfl) indexEq4115 indexEq4116

private theorem indexEq4111 : cutSame index4111 :=
  cutJoin [true] index4111 (by rfl) (by rfl) indexEq4113 indexEq4114

private theorem indexEq4112 : cutSame index4112 := by
  decide +kernel

private theorem indexEq4110 : cutSame index4110 :=
  cutJoin [false,false] index4110 (by rfl) (by rfl) indexEq4111 indexEq4112

private theorem indexEq4108 : cutSame index4108 :=
  cutJoin [false,false] index4108 (by rfl) (by rfl) indexEq4109 indexEq4110

private theorem indexEq4106 : cutSame index4106 :=
  cutJoin [false,false] index4106 (by rfl) (by rfl) indexEq4107 indexEq4108

private theorem indexEq4104 : cutSame index4104 :=
  cutJoin [false,false,true,false,false] index4104 (by rfl) (by rfl) indexEq4105 indexEq4106

private theorem indexEq4102 : cutSame index4102 :=
  cutJoin [false,false] index4102 (by rfl) (by rfl) indexEq4103 indexEq4104

private theorem indexEq4100 : cutSame index4100 :=
  cutJoin [false] index4100 (by rfl) (by rfl) indexEq4101 indexEq4102

private theorem indexEq4098 : cutSame index4098 :=
  cutJoin [true] index4098 (by rfl) (by rfl) indexEq4099 indexEq4100

private theorem indexEq4096 : cutSame index4096 :=
  cutJoin [true] index4096 (by rfl) (by rfl) indexEq4097 indexEq4098

private theorem indexEq4094 : cutSame index4094 :=
  cutJoin [true] index4094 (by rfl) (by rfl) indexEq4095 indexEq4096

private theorem indexEq4091 : cutSame index4091 :=
  cutJoin [true] index4091 (by rfl) (by rfl) indexEq4093 indexEq4094

private theorem indexEq4092 : cutSame index4092 := by
  decide +kernel

private theorem indexEq4090 : cutSame index4090 :=
  cutJoin [false,false] index4090 (by rfl) (by rfl) indexEq4091 indexEq4092

private theorem indexEq4088 : cutSame index4088 :=
  cutJoin [false,false] index4088 (by rfl) (by rfl) indexEq4089 indexEq4090

private theorem indexEq4086 : cutSame index4086 :=
  cutJoin [false,false] index4086 (by rfl) (by rfl) indexEq4087 indexEq4088

private theorem indexEq4084 : cutSame index4084 :=
  cutJoin [false,false,true,false,false] index4084 (by rfl) (by rfl) indexEq4085 indexEq4086

private theorem indexEq4082 : cutSame index4082 :=
  cutJoin [false,false] index4082 (by rfl) (by rfl) indexEq4083 indexEq4084

private theorem indexEq4080 : cutSame index4080 :=
  cutJoin [false,false] index4080 (by rfl) (by rfl) indexEq4081 indexEq4082

private theorem indexEq4078 : cutSame index4078 :=
  cutJoin [false,false] index4078 (by rfl) (by rfl) indexEq4079 indexEq4080

private theorem indexEq4075 : cutSame index4075 :=
  cutJoin [false,true,false,false,true,false,false] index4075 (by rfl) (by rfl) indexEq4077 indexEq4078

private theorem indexEq4076 : cutSame index4076 := by
  decide +kernel

private theorem indexEq4073 : cutSame index4073 :=
  cutJoin [false,true,false,false,true,false,false] index4073 (by rfl) (by rfl) indexEq4075 indexEq4076

private def index4119 : Formula × Formula := cutLeft [false,false] index4074

private def index4120 : Formula × Formula := cutRight [false,false] index4074

private theorem indexEq4119 : cutSame index4119 := by
  decide +kernel

private def index4121 : Formula × Formula := cutLeft [false,false] index4120

private def index4122 : Formula × Formula := cutRight [false,false] index4120

private theorem indexEq4121 : cutSame index4121 := by
  decide +kernel

private def index4123 : Formula × Formula := cutLeft [false,false] index4122

private def index4124 : Formula × Formula := cutRight [false,false] index4122

private theorem indexEq4123 : cutSame index4123 := by
  decide +kernel

private def index4125 : Formula × Formula := cutLeft [false,false,true,false,false] index4124

private def index4126 : Formula × Formula := cutRight [false,false,true,false,false] index4124

private theorem indexEq4125 : cutSame index4125 := by
  decide +kernel

private def index4127 : Formula × Formula := cutLeft [false,false] index4126

private def index4128 : Formula × Formula := cutRight [false,false] index4126

private theorem indexEq4127 : cutSame index4127 := by
  decide +kernel

private def index4129 : Formula × Formula := cutLeft [false,false] index4128

private def index4130 : Formula × Formula := cutRight [false,false] index4128

private theorem indexEq4129 : cutSame index4129 := by
  decide +kernel

private def index4131 : Formula × Formula := cutLeft [false,false] index4130

private def index4132 : Formula × Formula := cutRight [false,false] index4130

private def index4133 : Formula × Formula := cutLeft [true] index4131

private def index4134 : Formula × Formula := cutRight [true] index4131

private theorem indexEq4133 : cutSame index4133 := by
  decide +kernel

private def index4135 : Formula × Formula := cutLeft [true] index4134

private def index4136 : Formula × Formula := cutRight [true] index4134

private theorem indexEq4135 : cutSame index4135 := by
  decide +kernel

private def index4137 : Formula × Formula := cutLeft [true] index4136

private def index4138 : Formula × Formula := cutRight [true] index4136

private theorem indexEq4137 : cutSame index4137 := by
  decide +kernel

private theorem indexEq4138 : cutSame index4138 := by
  decide +kernel

private theorem indexEq4136 : cutSame index4136 :=
  cutJoin [true] index4136 (by rfl) (by rfl) indexEq4137 indexEq4138

private theorem indexEq4134 : cutSame index4134 :=
  cutJoin [true] index4134 (by rfl) (by rfl) indexEq4135 indexEq4136

private theorem indexEq4131 : cutSame index4131 :=
  cutJoin [true] index4131 (by rfl) (by rfl) indexEq4133 indexEq4134

private theorem indexEq4132 : cutSame index4132 := by
  decide +kernel

private theorem indexEq4130 : cutSame index4130 :=
  cutJoin [false,false] index4130 (by rfl) (by rfl) indexEq4131 indexEq4132

private theorem indexEq4128 : cutSame index4128 :=
  cutJoin [false,false] index4128 (by rfl) (by rfl) indexEq4129 indexEq4130

private theorem indexEq4126 : cutSame index4126 :=
  cutJoin [false,false] index4126 (by rfl) (by rfl) indexEq4127 indexEq4128

private theorem indexEq4124 : cutSame index4124 :=
  cutJoin [false,false,true,false,false] index4124 (by rfl) (by rfl) indexEq4125 indexEq4126

private theorem indexEq4122 : cutSame index4122 :=
  cutJoin [false,false] index4122 (by rfl) (by rfl) indexEq4123 indexEq4124

private theorem indexEq4120 : cutSame index4120 :=
  cutJoin [false,false] index4120 (by rfl) (by rfl) indexEq4121 indexEq4122

private theorem indexEq4074 : cutSame index4074 :=
  cutJoin [false,false] index4074 (by rfl) (by rfl) indexEq4119 indexEq4120

private theorem indexEq4071 : cutSame index4071 :=
  cutJoin [false,true,false,false,true,false,false] index4071 (by rfl) (by rfl) indexEq4073 indexEq4074

private theorem indexEq4072 : cutSame index4072 := by
  decide +kernel

private theorem indexEq4070 : cutSame index4070 :=
  cutJoin [false,false] index4070 (by rfl) (by rfl) indexEq4071 indexEq4072

private theorem indexEq4067 : cutSame index4067 :=
  cutJoin [false,true,false,false,true,false,false] index4067 (by rfl) (by rfl) indexEq4069 indexEq4070

private def index4139 : Formula × Formula := cutLeft [false,false] index4068

private def index4140 : Formula × Formula := cutRight [false,false] index4068

private theorem indexEq4139 : cutSame index4139 := by
  decide +kernel

private def index4141 : Formula × Formula := cutLeft [false,false] index4140

private def index4142 : Formula × Formula := cutRight [false,false] index4140

private theorem indexEq4141 : cutSame index4141 := by
  decide +kernel

private def index4143 : Formula × Formula := cutLeft [false,false,true,false,false] index4142

private def index4144 : Formula × Formula := cutRight [false,false,true,false,false] index4142

private theorem indexEq4143 : cutSame index4143 := by
  decide +kernel

private def index4145 : Formula × Formula := cutLeft [false,false] index4144

private def index4146 : Formula × Formula := cutRight [false,false] index4144

private theorem indexEq4145 : cutSame index4145 := by
  decide +kernel

private def index4147 : Formula × Formula := cutLeft [false,false] index4146

private def index4148 : Formula × Formula := cutRight [false,false] index4146

private theorem indexEq4147 : cutSame index4147 := by
  decide +kernel

private def index4149 : Formula × Formula := cutLeft [false,false] index4148

private def index4150 : Formula × Formula := cutRight [false,false] index4148

private def index4151 : Formula × Formula := cutLeft [true] index4149

private def index4152 : Formula × Formula := cutRight [true] index4149

private theorem indexEq4151 : cutSame index4151 := by
  decide +kernel

private def index4153 : Formula × Formula := cutLeft [true] index4152

private def index4154 : Formula × Formula := cutRight [true] index4152

private theorem indexEq4153 : cutSame index4153 := by
  decide +kernel

private def index4155 : Formula × Formula := cutLeft [true] index4154

private def index4156 : Formula × Formula := cutRight [true] index4154

private theorem indexEq4155 : cutSame index4155 := by
  decide +kernel

private theorem indexEq4156 : cutSame index4156 := by
  decide +kernel

private theorem indexEq4154 : cutSame index4154 :=
  cutJoin [true] index4154 (by rfl) (by rfl) indexEq4155 indexEq4156

private theorem indexEq4152 : cutSame index4152 :=
  cutJoin [true] index4152 (by rfl) (by rfl) indexEq4153 indexEq4154

private theorem indexEq4149 : cutSame index4149 :=
  cutJoin [true] index4149 (by rfl) (by rfl) indexEq4151 indexEq4152

private theorem indexEq4150 : cutSame index4150 := by
  decide +kernel

private theorem indexEq4148 : cutSame index4148 :=
  cutJoin [false,false] index4148 (by rfl) (by rfl) indexEq4149 indexEq4150

private theorem indexEq4146 : cutSame index4146 :=
  cutJoin [false,false] index4146 (by rfl) (by rfl) indexEq4147 indexEq4148

private theorem indexEq4144 : cutSame index4144 :=
  cutJoin [false,false] index4144 (by rfl) (by rfl) indexEq4145 indexEq4146

private theorem indexEq4142 : cutSame index4142 :=
  cutJoin [false,false,true,false,false] index4142 (by rfl) (by rfl) indexEq4143 indexEq4144

private theorem indexEq4140 : cutSame index4140 :=
  cutJoin [false,false] index4140 (by rfl) (by rfl) indexEq4141 indexEq4142

private theorem indexEq4068 : cutSame index4068 :=
  cutJoin [false,false] index4068 (by rfl) (by rfl) indexEq4139 indexEq4140

private theorem indexEq3912 : cutSame index3912 :=
  cutJoin [false,false] index3912 (by rfl) (by rfl) indexEq4067 indexEq4068

private theorem indexEq3909 : cutSame index3909 :=
  cutJoin [false,true,false,false,true,false,false] index3909 (by rfl) (by rfl) indexEq3911 indexEq3912

private theorem indexEq3910 : cutSame index3910 := by
  decide +kernel

private theorem indexEq3908 : cutSame index3908 :=
  cutJoin [false,false] index3908 (by rfl) (by rfl) indexEq3909 indexEq3910

private theorem indexEq3905 : cutSame index3905 :=
  cutJoin [false,true,false,false,true,false,false] index3905 (by rfl) (by rfl) indexEq3907 indexEq3908

private theorem indexEq3906 : cutSame index3906 := by
  decide +kernel

private theorem indexEq3904 : cutSame index3904 :=
  cutJoin [false,false] index3904 (by rfl) (by rfl) indexEq3905 indexEq3906

private theorem indexEq3744 : cutSame index3744 :=
  cutJoin [false,false,true,false,false,true,false,false] index3744 (by rfl) (by rfl) indexEq3903 indexEq3904

private theorem indexEq3742 : cutSame index3742 :=
  cutJoin [false,false] index3742 (by rfl) (by rfl) indexEq3743 indexEq3744

private theorem indexEq3740 : cutSame index3740 :=
  cutJoin [false,false,true] index3740 (by rfl) (by rfl) indexEq3741 indexEq3742

private theorem indexEq3738 : cutSame index3738 :=
  cutJoin [false,false] index3738 (by rfl) (by rfl) indexEq3739 indexEq3740

private theorem indexEq3688 : cutSame index3688 :=
  cutJoin [false,false,true] index3688 (by rfl) (by rfl) indexEq3737 indexEq3738

private theorem indexEq3685 : cutSame index3685 :=
  cutJoin [false] index3685 (by rfl) (by rfl) indexEq3687 indexEq3688

private def index4157 : Formula × Formula := cutLeft [false,false] index3686

private def index4158 : Formula × Formula := cutRight [false,false] index3686

private def index4159 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4157

private def index4160 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4157

private theorem indexEq4159 : cutSame index4159 := by
  decide +kernel

private def index4161 : Formula × Formula := cutLeft [false,false] index4160

private def index4162 : Formula × Formula := cutRight [false,false] index4160

private def index4163 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4161

private def index4164 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4161

private def index4165 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4163

private def index4166 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4163

private theorem indexEq4165 : cutSame index4165 := by
  decide +kernel

private def index4167 : Formula × Formula := cutLeft [false,false] index4166

private def index4168 : Formula × Formula := cutRight [false,false] index4166

private theorem indexEq4167 : cutSame index4167 := by
  decide +kernel

private def index4169 : Formula × Formula := cutLeft [false,false] index4168

private def index4170 : Formula × Formula := cutRight [false,false] index4168

private theorem indexEq4169 : cutSame index4169 := by
  decide +kernel

private def index4171 : Formula × Formula := cutLeft [false,false] index4170

private def index4172 : Formula × Formula := cutRight [false,false] index4170

private theorem indexEq4171 : cutSame index4171 := by
  decide +kernel

private def index4173 : Formula × Formula := cutLeft [false,false,true,false,false] index4172

private def index4174 : Formula × Formula := cutRight [false,false,true,false,false] index4172

private theorem indexEq4173 : cutSame index4173 := by
  decide +kernel

private def index4175 : Formula × Formula := cutLeft [false,false] index4174

private def index4176 : Formula × Formula := cutRight [false,false] index4174

private theorem indexEq4175 : cutSame index4175 := by
  decide +kernel

private def index4177 : Formula × Formula := cutLeft [false,false] index4176

private def index4178 : Formula × Formula := cutRight [false,false] index4176

private theorem indexEq4177 : cutSame index4177 := by
  decide +kernel

private def index4179 : Formula × Formula := cutLeft [false,false] index4178

private def index4180 : Formula × Formula := cutRight [false,false] index4178

private def index4181 : Formula × Formula := cutLeft [true] index4179

private def index4182 : Formula × Formula := cutRight [true] index4179

private theorem indexEq4181 : cutSame index4181 := by
  decide +kernel

private def index4183 : Formula × Formula := cutLeft [true] index4182

private def index4184 : Formula × Formula := cutRight [true] index4182

private theorem indexEq4183 : cutSame index4183 := by
  decide +kernel

private def index4185 : Formula × Formula := cutLeft [true] index4184

private def index4186 : Formula × Formula := cutRight [true] index4184

private theorem indexEq4185 : cutSame index4185 := by
  decide +kernel

private def index4187 : Formula × Formula := cutLeft [true] index4186

private def index4188 : Formula × Formula := cutRight [true] index4186

private theorem indexEq4187 : cutSame index4187 := by
  decide +kernel

private def index4189 : Formula × Formula := cutLeft [false] index4188

private def index4190 : Formula × Formula := cutRight [false] index4188

private theorem indexEq4189 : cutSame index4189 := by
  decide +kernel

private def index4191 : Formula × Formula := cutLeft [false,false] index4190

private def index4192 : Formula × Formula := cutRight [false,false] index4190

private theorem indexEq4191 : cutSame index4191 := by
  decide +kernel

private def index4193 : Formula × Formula := cutLeft [false,false,true,false,false] index4192

private def index4194 : Formula × Formula := cutRight [false,false,true,false,false] index4192

private theorem indexEq4193 : cutSame index4193 := by
  decide +kernel

private def index4195 : Formula × Formula := cutLeft [false,false] index4194

private def index4196 : Formula × Formula := cutRight [false,false] index4194

private theorem indexEq4195 : cutSame index4195 := by
  decide +kernel

private def index4197 : Formula × Formula := cutLeft [false,false] index4196

private def index4198 : Formula × Formula := cutRight [false,false] index4196

private theorem indexEq4197 : cutSame index4197 := by
  decide +kernel

private def index4199 : Formula × Formula := cutLeft [false,false] index4198

private def index4200 : Formula × Formula := cutRight [false,false] index4198

private def index4201 : Formula × Formula := cutLeft [true] index4199

private def index4202 : Formula × Formula := cutRight [true] index4199

private theorem indexEq4201 : cutSame index4201 := by
  decide +kernel

private def index4203 : Formula × Formula := cutLeft [true] index4202

private def index4204 : Formula × Formula := cutRight [true] index4202

private theorem indexEq4203 : cutSame index4203 := by
  decide +kernel

private def index4205 : Formula × Formula := cutLeft [true] index4204

private def index4206 : Formula × Formula := cutRight [true] index4204

private theorem indexEq4205 : cutSame index4205 := by
  decide +kernel

private theorem indexEq4206 : cutSame index4206 := by
  decide +kernel

private theorem indexEq4204 : cutSame index4204 :=
  cutJoin [true] index4204 (by rfl) (by rfl) indexEq4205 indexEq4206

private theorem indexEq4202 : cutSame index4202 :=
  cutJoin [true] index4202 (by rfl) (by rfl) indexEq4203 indexEq4204

private theorem indexEq4199 : cutSame index4199 :=
  cutJoin [true] index4199 (by rfl) (by rfl) indexEq4201 indexEq4202

private theorem indexEq4200 : cutSame index4200 := by
  decide +kernel

private theorem indexEq4198 : cutSame index4198 :=
  cutJoin [false,false] index4198 (by rfl) (by rfl) indexEq4199 indexEq4200

private theorem indexEq4196 : cutSame index4196 :=
  cutJoin [false,false] index4196 (by rfl) (by rfl) indexEq4197 indexEq4198

private theorem indexEq4194 : cutSame index4194 :=
  cutJoin [false,false] index4194 (by rfl) (by rfl) indexEq4195 indexEq4196

private theorem indexEq4192 : cutSame index4192 :=
  cutJoin [false,false,true,false,false] index4192 (by rfl) (by rfl) indexEq4193 indexEq4194

private theorem indexEq4190 : cutSame index4190 :=
  cutJoin [false,false] index4190 (by rfl) (by rfl) indexEq4191 indexEq4192

private theorem indexEq4188 : cutSame index4188 :=
  cutJoin [false] index4188 (by rfl) (by rfl) indexEq4189 indexEq4190

private theorem indexEq4186 : cutSame index4186 :=
  cutJoin [true] index4186 (by rfl) (by rfl) indexEq4187 indexEq4188

private theorem indexEq4184 : cutSame index4184 :=
  cutJoin [true] index4184 (by rfl) (by rfl) indexEq4185 indexEq4186

private theorem indexEq4182 : cutSame index4182 :=
  cutJoin [true] index4182 (by rfl) (by rfl) indexEq4183 indexEq4184

private theorem indexEq4179 : cutSame index4179 :=
  cutJoin [true] index4179 (by rfl) (by rfl) indexEq4181 indexEq4182

private theorem indexEq4180 : cutSame index4180 := by
  decide +kernel

private theorem indexEq4178 : cutSame index4178 :=
  cutJoin [false,false] index4178 (by rfl) (by rfl) indexEq4179 indexEq4180

private theorem indexEq4176 : cutSame index4176 :=
  cutJoin [false,false] index4176 (by rfl) (by rfl) indexEq4177 indexEq4178

private theorem indexEq4174 : cutSame index4174 :=
  cutJoin [false,false] index4174 (by rfl) (by rfl) indexEq4175 indexEq4176

private theorem indexEq4172 : cutSame index4172 :=
  cutJoin [false,false,true,false,false] index4172 (by rfl) (by rfl) indexEq4173 indexEq4174

private theorem indexEq4170 : cutSame index4170 :=
  cutJoin [false,false] index4170 (by rfl) (by rfl) indexEq4171 indexEq4172

private theorem indexEq4168 : cutSame index4168 :=
  cutJoin [false,false] index4168 (by rfl) (by rfl) indexEq4169 indexEq4170

private theorem indexEq4166 : cutSame index4166 :=
  cutJoin [false,false] index4166 (by rfl) (by rfl) indexEq4167 indexEq4168

private theorem indexEq4163 : cutSame index4163 :=
  cutJoin [false,true,false,false,true,false,false] index4163 (by rfl) (by rfl) indexEq4165 indexEq4166

private theorem indexEq4164 : cutSame index4164 := by
  decide +kernel

private theorem indexEq4161 : cutSame index4161 :=
  cutJoin [false,true,false,false,true,false,false] index4161 (by rfl) (by rfl) indexEq4163 indexEq4164

private theorem indexEq4162 : cutSame index4162 := by
  decide +kernel

private theorem indexEq4160 : cutSame index4160 :=
  cutJoin [false,false] index4160 (by rfl) (by rfl) indexEq4161 indexEq4162

private theorem indexEq4157 : cutSame index4157 :=
  cutJoin [false,true,false,false,true,false,false] index4157 (by rfl) (by rfl) indexEq4159 indexEq4160

private def index4207 : Formula × Formula := cutLeft [false,false,true] index4158

private def index4208 : Formula × Formula := cutRight [false,false,true] index4158

private theorem indexEq4207 : cutSame index4207 := by
  decide +kernel

private def index4209 : Formula × Formula := cutLeft [false,false] index4208

private def index4210 : Formula × Formula := cutRight [false,false] index4208

private theorem indexEq4209 : cutSame index4209 := by
  decide +kernel

private def index4211 : Formula × Formula := cutLeft [false,false,true] index4210

private def index4212 : Formula × Formula := cutRight [false,false,true] index4210

private theorem indexEq4211 : cutSame index4211 := by
  decide +kernel

private def index4213 : Formula × Formula := cutLeft [false,false] index4212

private def index4214 : Formula × Formula := cutRight [false,false] index4212

private def index4215 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4213

private def index4216 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4213

private theorem indexEq4215 : cutSame index4215 := by
  decide +kernel

private def index4217 : Formula × Formula := cutLeft [false,false] index4216

private def index4218 : Formula × Formula := cutRight [false,false] index4216

private def index4219 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4217

private def index4220 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4217

private def index4221 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4219

private def index4222 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4219

private def index4223 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4221

private def index4224 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4221

private theorem indexEq4223 : cutSame index4223 := by
  decide +kernel

private def index4225 : Formula × Formula := cutLeft [false,false] index4224

private def index4226 : Formula × Formula := cutRight [false,false] index4224

private theorem indexEq4225 : cutSame index4225 := by
  decide +kernel

private def index4227 : Formula × Formula := cutLeft [false,false] index4226

private def index4228 : Formula × Formula := cutRight [false,false] index4226

private theorem indexEq4227 : cutSame index4227 := by
  decide +kernel

private def index4229 : Formula × Formula := cutLeft [false,false] index4228

private def index4230 : Formula × Formula := cutRight [false,false] index4228

private theorem indexEq4229 : cutSame index4229 := by
  decide +kernel

private def index4231 : Formula × Formula := cutLeft [false,false,true,false,false] index4230

private def index4232 : Formula × Formula := cutRight [false,false,true,false,false] index4230

private theorem indexEq4231 : cutSame index4231 := by
  decide +kernel

private def index4233 : Formula × Formula := cutLeft [false,false] index4232

private def index4234 : Formula × Formula := cutRight [false,false] index4232

private theorem indexEq4233 : cutSame index4233 := by
  decide +kernel

private def index4235 : Formula × Formula := cutLeft [false,false] index4234

private def index4236 : Formula × Formula := cutRight [false,false] index4234

private theorem indexEq4235 : cutSame index4235 := by
  decide +kernel

private def index4237 : Formula × Formula := cutLeft [false,false] index4236

private def index4238 : Formula × Formula := cutRight [false,false] index4236

private def index4239 : Formula × Formula := cutLeft [true] index4237

private def index4240 : Formula × Formula := cutRight [true] index4237

private theorem indexEq4239 : cutSame index4239 := by
  decide +kernel

private def index4241 : Formula × Formula := cutLeft [true] index4240

private def index4242 : Formula × Formula := cutRight [true] index4240

private theorem indexEq4241 : cutSame index4241 := by
  decide +kernel

private def index4243 : Formula × Formula := cutLeft [true] index4242

private def index4244 : Formula × Formula := cutRight [true] index4242

private theorem indexEq4243 : cutSame index4243 := by
  decide +kernel

private def index4245 : Formula × Formula := cutLeft [true] index4244

private def index4246 : Formula × Formula := cutRight [true] index4244

private theorem indexEq4245 : cutSame index4245 := by
  decide +kernel

private def index4247 : Formula × Formula := cutLeft [false] index4246

private def index4248 : Formula × Formula := cutRight [false] index4246

private theorem indexEq4247 : cutSame index4247 := by
  decide +kernel

private def index4249 : Formula × Formula := cutLeft [false,false] index4248

private def index4250 : Formula × Formula := cutRight [false,false] index4248

private theorem indexEq4249 : cutSame index4249 := by
  decide +kernel

private def index4251 : Formula × Formula := cutLeft [false,false,true,false,false] index4250

private def index4252 : Formula × Formula := cutRight [false,false,true,false,false] index4250

private theorem indexEq4251 : cutSame index4251 := by
  decide +kernel

private def index4253 : Formula × Formula := cutLeft [false,false] index4252

private def index4254 : Formula × Formula := cutRight [false,false] index4252

private theorem indexEq4253 : cutSame index4253 := by
  decide +kernel

private def index4255 : Formula × Formula := cutLeft [false,false] index4254

private def index4256 : Formula × Formula := cutRight [false,false] index4254

private theorem indexEq4255 : cutSame index4255 := by
  decide +kernel

private def index4257 : Formula × Formula := cutLeft [false,false] index4256

private def index4258 : Formula × Formula := cutRight [false,false] index4256

private def index4259 : Formula × Formula := cutLeft [true] index4257

private def index4260 : Formula × Formula := cutRight [true] index4257

private theorem indexEq4259 : cutSame index4259 := by
  decide +kernel

private def index4261 : Formula × Formula := cutLeft [true] index4260

private def index4262 : Formula × Formula := cutRight [true] index4260

private theorem indexEq4261 : cutSame index4261 := by
  decide +kernel

private def index4263 : Formula × Formula := cutLeft [true] index4262

private def index4264 : Formula × Formula := cutRight [true] index4262

private theorem indexEq4263 : cutSame index4263 := by
  decide +kernel

private theorem indexEq4264 : cutSame index4264 := by
  decide +kernel

private theorem indexEq4262 : cutSame index4262 :=
  cutJoin [true] index4262 (by rfl) (by rfl) indexEq4263 indexEq4264

private theorem indexEq4260 : cutSame index4260 :=
  cutJoin [true] index4260 (by rfl) (by rfl) indexEq4261 indexEq4262

private theorem indexEq4257 : cutSame index4257 :=
  cutJoin [true] index4257 (by rfl) (by rfl) indexEq4259 indexEq4260

private theorem indexEq4258 : cutSame index4258 := by
  decide +kernel

private theorem indexEq4256 : cutSame index4256 :=
  cutJoin [false,false] index4256 (by rfl) (by rfl) indexEq4257 indexEq4258

private theorem indexEq4254 : cutSame index4254 :=
  cutJoin [false,false] index4254 (by rfl) (by rfl) indexEq4255 indexEq4256

private theorem indexEq4252 : cutSame index4252 :=
  cutJoin [false,false] index4252 (by rfl) (by rfl) indexEq4253 indexEq4254

private theorem indexEq4250 : cutSame index4250 :=
  cutJoin [false,false,true,false,false] index4250 (by rfl) (by rfl) indexEq4251 indexEq4252

private theorem indexEq4248 : cutSame index4248 :=
  cutJoin [false,false] index4248 (by rfl) (by rfl) indexEq4249 indexEq4250

private theorem indexEq4246 : cutSame index4246 :=
  cutJoin [false] index4246 (by rfl) (by rfl) indexEq4247 indexEq4248

private theorem indexEq4244 : cutSame index4244 :=
  cutJoin [true] index4244 (by rfl) (by rfl) indexEq4245 indexEq4246

private theorem indexEq4242 : cutSame index4242 :=
  cutJoin [true] index4242 (by rfl) (by rfl) indexEq4243 indexEq4244

private theorem indexEq4240 : cutSame index4240 :=
  cutJoin [true] index4240 (by rfl) (by rfl) indexEq4241 indexEq4242

private theorem indexEq4237 : cutSame index4237 :=
  cutJoin [true] index4237 (by rfl) (by rfl) indexEq4239 indexEq4240

private theorem indexEq4238 : cutSame index4238 := by
  decide +kernel

private theorem indexEq4236 : cutSame index4236 :=
  cutJoin [false,false] index4236 (by rfl) (by rfl) indexEq4237 indexEq4238

private theorem indexEq4234 : cutSame index4234 :=
  cutJoin [false,false] index4234 (by rfl) (by rfl) indexEq4235 indexEq4236

private theorem indexEq4232 : cutSame index4232 :=
  cutJoin [false,false] index4232 (by rfl) (by rfl) indexEq4233 indexEq4234

private theorem indexEq4230 : cutSame index4230 :=
  cutJoin [false,false,true,false,false] index4230 (by rfl) (by rfl) indexEq4231 indexEq4232

private theorem indexEq4228 : cutSame index4228 :=
  cutJoin [false,false] index4228 (by rfl) (by rfl) indexEq4229 indexEq4230

private theorem indexEq4226 : cutSame index4226 :=
  cutJoin [false,false] index4226 (by rfl) (by rfl) indexEq4227 indexEq4228

private theorem indexEq4224 : cutSame index4224 :=
  cutJoin [false,false] index4224 (by rfl) (by rfl) indexEq4225 indexEq4226

private theorem indexEq4221 : cutSame index4221 :=
  cutJoin [false,true,false,false,true,false,false] index4221 (by rfl) (by rfl) indexEq4223 indexEq4224

private theorem indexEq4222 : cutSame index4222 := by
  decide +kernel

private theorem indexEq4219 : cutSame index4219 :=
  cutJoin [false,true,false,false,true,false,false] index4219 (by rfl) (by rfl) indexEq4221 indexEq4222

private def index4265 : Formula × Formula := cutLeft [false,false] index4220

private def index4266 : Formula × Formula := cutRight [false,false] index4220

private def index4267 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4265

private def index4268 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4265

private theorem indexEq4267 : cutSame index4267 := by
  decide +kernel

private def index4269 : Formula × Formula := cutLeft [false,false] index4268

private def index4270 : Formula × Formula := cutRight [false,false] index4268

private def index4271 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4269

private def index4272 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4269

private def index4273 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4271

private def index4274 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4271

private theorem indexEq4273 : cutSame index4273 := by
  decide +kernel

private def index4275 : Formula × Formula := cutLeft [false,false] index4274

private def index4276 : Formula × Formula := cutRight [false,false] index4274

private theorem indexEq4275 : cutSame index4275 := by
  decide +kernel

private def index4277 : Formula × Formula := cutLeft [false,false] index4276

private def index4278 : Formula × Formula := cutRight [false,false] index4276

private theorem indexEq4277 : cutSame index4277 := by
  decide +kernel

private def index4279 : Formula × Formula := cutLeft [false,false] index4278

private def index4280 : Formula × Formula := cutRight [false,false] index4278

private theorem indexEq4279 : cutSame index4279 := by
  decide +kernel

private def index4281 : Formula × Formula := cutLeft [false,false,true,false,false] index4280

private def index4282 : Formula × Formula := cutRight [false,false,true,false,false] index4280

private theorem indexEq4281 : cutSame index4281 := by
  decide +kernel

private def index4283 : Formula × Formula := cutLeft [false,false] index4282

private def index4284 : Formula × Formula := cutRight [false,false] index4282

private theorem indexEq4283 : cutSame index4283 := by
  decide +kernel

private def index4285 : Formula × Formula := cutLeft [false,false] index4284

private def index4286 : Formula × Formula := cutRight [false,false] index4284

private theorem indexEq4285 : cutSame index4285 := by
  decide +kernel

private def index4287 : Formula × Formula := cutLeft [false,false] index4286

private def index4288 : Formula × Formula := cutRight [false,false] index4286

private def index4289 : Formula × Formula := cutLeft [true] index4287

private def index4290 : Formula × Formula := cutRight [true] index4287

private theorem indexEq4289 : cutSame index4289 := by
  decide +kernel

private def index4291 : Formula × Formula := cutLeft [true] index4290

private def index4292 : Formula × Formula := cutRight [true] index4290

private theorem indexEq4291 : cutSame index4291 := by
  decide +kernel

private def index4293 : Formula × Formula := cutLeft [true] index4292

private def index4294 : Formula × Formula := cutRight [true] index4292

private theorem indexEq4293 : cutSame index4293 := by
  decide +kernel

private def index4295 : Formula × Formula := cutLeft [true] index4294

private def index4296 : Formula × Formula := cutRight [true] index4294

private theorem indexEq4295 : cutSame index4295 := by
  decide +kernel

private def index4297 : Formula × Formula := cutLeft [false] index4296

private def index4298 : Formula × Formula := cutRight [false] index4296

private theorem indexEq4297 : cutSame index4297 := by
  decide +kernel

private def index4299 : Formula × Formula := cutLeft [false,false] index4298

private def index4300 : Formula × Formula := cutRight [false,false] index4298

private theorem indexEq4299 : cutSame index4299 := by
  decide +kernel

private def index4301 : Formula × Formula := cutLeft [false,false,true,false,false] index4300

private def index4302 : Formula × Formula := cutRight [false,false,true,false,false] index4300

private theorem indexEq4301 : cutSame index4301 := by
  decide +kernel

private def index4303 : Formula × Formula := cutLeft [false,false] index4302

private def index4304 : Formula × Formula := cutRight [false,false] index4302

private theorem indexEq4303 : cutSame index4303 := by
  decide +kernel

private def index4305 : Formula × Formula := cutLeft [false,false] index4304

private def index4306 : Formula × Formula := cutRight [false,false] index4304

private theorem indexEq4305 : cutSame index4305 := by
  decide +kernel

private def index4307 : Formula × Formula := cutLeft [false,false] index4306

private def index4308 : Formula × Formula := cutRight [false,false] index4306

private def index4309 : Formula × Formula := cutLeft [true] index4307

private def index4310 : Formula × Formula := cutRight [true] index4307

private theorem indexEq4309 : cutSame index4309 := by
  decide +kernel

private def index4311 : Formula × Formula := cutLeft [true] index4310

private def index4312 : Formula × Formula := cutRight [true] index4310

private theorem indexEq4311 : cutSame index4311 := by
  decide +kernel

private def index4313 : Formula × Formula := cutLeft [true] index4312

private def index4314 : Formula × Formula := cutRight [true] index4312

private theorem indexEq4313 : cutSame index4313 := by
  decide +kernel

private theorem indexEq4314 : cutSame index4314 := by
  decide +kernel

private theorem indexEq4312 : cutSame index4312 :=
  cutJoin [true] index4312 (by rfl) (by rfl) indexEq4313 indexEq4314

private theorem indexEq4310 : cutSame index4310 :=
  cutJoin [true] index4310 (by rfl) (by rfl) indexEq4311 indexEq4312

private theorem indexEq4307 : cutSame index4307 :=
  cutJoin [true] index4307 (by rfl) (by rfl) indexEq4309 indexEq4310

private theorem indexEq4308 : cutSame index4308 := by
  decide +kernel

private theorem indexEq4306 : cutSame index4306 :=
  cutJoin [false,false] index4306 (by rfl) (by rfl) indexEq4307 indexEq4308

private theorem indexEq4304 : cutSame index4304 :=
  cutJoin [false,false] index4304 (by rfl) (by rfl) indexEq4305 indexEq4306

private theorem indexEq4302 : cutSame index4302 :=
  cutJoin [false,false] index4302 (by rfl) (by rfl) indexEq4303 indexEq4304

private theorem indexEq4300 : cutSame index4300 :=
  cutJoin [false,false,true,false,false] index4300 (by rfl) (by rfl) indexEq4301 indexEq4302

private theorem indexEq4298 : cutSame index4298 :=
  cutJoin [false,false] index4298 (by rfl) (by rfl) indexEq4299 indexEq4300

private theorem indexEq4296 : cutSame index4296 :=
  cutJoin [false] index4296 (by rfl) (by rfl) indexEq4297 indexEq4298

private theorem indexEq4294 : cutSame index4294 :=
  cutJoin [true] index4294 (by rfl) (by rfl) indexEq4295 indexEq4296

private theorem indexEq4292 : cutSame index4292 :=
  cutJoin [true] index4292 (by rfl) (by rfl) indexEq4293 indexEq4294

private theorem indexEq4290 : cutSame index4290 :=
  cutJoin [true] index4290 (by rfl) (by rfl) indexEq4291 indexEq4292

private theorem indexEq4287 : cutSame index4287 :=
  cutJoin [true] index4287 (by rfl) (by rfl) indexEq4289 indexEq4290

private theorem indexEq4288 : cutSame index4288 := by
  decide +kernel

private theorem indexEq4286 : cutSame index4286 :=
  cutJoin [false,false] index4286 (by rfl) (by rfl) indexEq4287 indexEq4288

private theorem indexEq4284 : cutSame index4284 :=
  cutJoin [false,false] index4284 (by rfl) (by rfl) indexEq4285 indexEq4286

private theorem indexEq4282 : cutSame index4282 :=
  cutJoin [false,false] index4282 (by rfl) (by rfl) indexEq4283 indexEq4284

private theorem indexEq4280 : cutSame index4280 :=
  cutJoin [false,false,true,false,false] index4280 (by rfl) (by rfl) indexEq4281 indexEq4282

private theorem indexEq4278 : cutSame index4278 :=
  cutJoin [false,false] index4278 (by rfl) (by rfl) indexEq4279 indexEq4280

private theorem indexEq4276 : cutSame index4276 :=
  cutJoin [false,false] index4276 (by rfl) (by rfl) indexEq4277 indexEq4278

private theorem indexEq4274 : cutSame index4274 :=
  cutJoin [false,false] index4274 (by rfl) (by rfl) indexEq4275 indexEq4276

private theorem indexEq4271 : cutSame index4271 :=
  cutJoin [false,true,false,false,true,false,false] index4271 (by rfl) (by rfl) indexEq4273 indexEq4274

private def index4315 : Formula × Formula := cutLeft [false,false] index4272

private def index4316 : Formula × Formula := cutRight [false,false] index4272

private theorem indexEq4315 : cutSame index4315 := by
  decide +kernel

private def index4317 : Formula × Formula := cutLeft [false,false] index4316

private def index4318 : Formula × Formula := cutRight [false,false] index4316

private theorem indexEq4317 : cutSame index4317 := by
  decide +kernel

private def index4319 : Formula × Formula := cutLeft [false,false] index4318

private def index4320 : Formula × Formula := cutRight [false,false] index4318

private theorem indexEq4319 : cutSame index4319 := by
  decide +kernel

private def index4321 : Formula × Formula := cutLeft [false,false,true,false,false] index4320

private def index4322 : Formula × Formula := cutRight [false,false,true,false,false] index4320

private theorem indexEq4321 : cutSame index4321 := by
  decide +kernel

private def index4323 : Formula × Formula := cutLeft [false,false] index4322

private def index4324 : Formula × Formula := cutRight [false,false] index4322

private theorem indexEq4323 : cutSame index4323 := by
  decide +kernel

private def index4325 : Formula × Formula := cutLeft [false,false] index4324

private def index4326 : Formula × Formula := cutRight [false,false] index4324

private theorem indexEq4325 : cutSame index4325 := by
  decide +kernel

private def index4327 : Formula × Formula := cutLeft [false,false] index4326

private def index4328 : Formula × Formula := cutRight [false,false] index4326

private def index4329 : Formula × Formula := cutLeft [true] index4327

private def index4330 : Formula × Formula := cutRight [true] index4327

private theorem indexEq4329 : cutSame index4329 := by
  decide +kernel

private def index4331 : Formula × Formula := cutLeft [true] index4330

private def index4332 : Formula × Formula := cutRight [true] index4330

private theorem indexEq4331 : cutSame index4331 := by
  decide +kernel

private def index4333 : Formula × Formula := cutLeft [true] index4332

private def index4334 : Formula × Formula := cutRight [true] index4332

private theorem indexEq4333 : cutSame index4333 := by
  decide +kernel

private theorem indexEq4334 : cutSame index4334 := by
  decide +kernel

private theorem indexEq4332 : cutSame index4332 :=
  cutJoin [true] index4332 (by rfl) (by rfl) indexEq4333 indexEq4334

private theorem indexEq4330 : cutSame index4330 :=
  cutJoin [true] index4330 (by rfl) (by rfl) indexEq4331 indexEq4332

private theorem indexEq4327 : cutSame index4327 :=
  cutJoin [true] index4327 (by rfl) (by rfl) indexEq4329 indexEq4330

private theorem indexEq4328 : cutSame index4328 := by
  decide +kernel

private theorem indexEq4326 : cutSame index4326 :=
  cutJoin [false,false] index4326 (by rfl) (by rfl) indexEq4327 indexEq4328

private theorem indexEq4324 : cutSame index4324 :=
  cutJoin [false,false] index4324 (by rfl) (by rfl) indexEq4325 indexEq4326

private theorem indexEq4322 : cutSame index4322 :=
  cutJoin [false,false] index4322 (by rfl) (by rfl) indexEq4323 indexEq4324

private theorem indexEq4320 : cutSame index4320 :=
  cutJoin [false,false,true,false,false] index4320 (by rfl) (by rfl) indexEq4321 indexEq4322

private theorem indexEq4318 : cutSame index4318 :=
  cutJoin [false,false] index4318 (by rfl) (by rfl) indexEq4319 indexEq4320

private theorem indexEq4316 : cutSame index4316 :=
  cutJoin [false,false] index4316 (by rfl) (by rfl) indexEq4317 indexEq4318

private theorem indexEq4272 : cutSame index4272 :=
  cutJoin [false,false] index4272 (by rfl) (by rfl) indexEq4315 indexEq4316

private theorem indexEq4269 : cutSame index4269 :=
  cutJoin [false,true,false,false,true,false,false] index4269 (by rfl) (by rfl) indexEq4271 indexEq4272

private theorem indexEq4270 : cutSame index4270 := by
  decide +kernel

private theorem indexEq4268 : cutSame index4268 :=
  cutJoin [false,false] index4268 (by rfl) (by rfl) indexEq4269 indexEq4270

private theorem indexEq4265 : cutSame index4265 :=
  cutJoin [false,true,false,false,true,false,false] index4265 (by rfl) (by rfl) indexEq4267 indexEq4268

private def index4335 : Formula × Formula := cutLeft [false,false] index4266

private def index4336 : Formula × Formula := cutRight [false,false] index4266

private theorem indexEq4335 : cutSame index4335 := by
  decide +kernel

private def index4337 : Formula × Formula := cutLeft [false,false] index4336

private def index4338 : Formula × Formula := cutRight [false,false] index4336

private theorem indexEq4337 : cutSame index4337 := by
  decide +kernel

private def index4339 : Formula × Formula := cutLeft [false,false,true,false,false] index4338

private def index4340 : Formula × Formula := cutRight [false,false,true,false,false] index4338

private theorem indexEq4339 : cutSame index4339 := by
  decide +kernel

private def index4341 : Formula × Formula := cutLeft [false,false] index4340

private def index4342 : Formula × Formula := cutRight [false,false] index4340

private theorem indexEq4341 : cutSame index4341 := by
  decide +kernel

private def index4343 : Formula × Formula := cutLeft [false,false] index4342

private def index4344 : Formula × Formula := cutRight [false,false] index4342

private theorem indexEq4343 : cutSame index4343 := by
  decide +kernel

private def index4345 : Formula × Formula := cutLeft [false,false] index4344

private def index4346 : Formula × Formula := cutRight [false,false] index4344

private def index4347 : Formula × Formula := cutLeft [true] index4345

private def index4348 : Formula × Formula := cutRight [true] index4345

private theorem indexEq4347 : cutSame index4347 := by
  decide +kernel

private def index4349 : Formula × Formula := cutLeft [true] index4348

private def index4350 : Formula × Formula := cutRight [true] index4348

private theorem indexEq4349 : cutSame index4349 := by
  decide +kernel

private def index4351 : Formula × Formula := cutLeft [true] index4350

private def index4352 : Formula × Formula := cutRight [true] index4350

private theorem indexEq4351 : cutSame index4351 := by
  decide +kernel

private def index4353 : Formula × Formula := cutLeft [true] index4352

private def index4354 : Formula × Formula := cutRight [true] index4352

private theorem indexEq4353 : cutSame index4353 := by
  decide +kernel

private def index4355 : Formula × Formula := cutLeft [false] index4354

private def index4356 : Formula × Formula := cutRight [false] index4354

private theorem indexEq4355 : cutSame index4355 := by
  decide +kernel

private def index4357 : Formula × Formula := cutLeft [false,false] index4356

private def index4358 : Formula × Formula := cutRight [false,false] index4356

private theorem indexEq4357 : cutSame index4357 := by
  decide +kernel

private def index4359 : Formula × Formula := cutLeft [false,false,true,false,false] index4358

private def index4360 : Formula × Formula := cutRight [false,false,true,false,false] index4358

private theorem indexEq4359 : cutSame index4359 := by
  decide +kernel

private def index4361 : Formula × Formula := cutLeft [false,false] index4360

private def index4362 : Formula × Formula := cutRight [false,false] index4360

private theorem indexEq4361 : cutSame index4361 := by
  decide +kernel

private def index4363 : Formula × Formula := cutLeft [false,false] index4362

private def index4364 : Formula × Formula := cutRight [false,false] index4362

private theorem indexEq4363 : cutSame index4363 := by
  decide +kernel

private def index4365 : Formula × Formula := cutLeft [false,false] index4364

private def index4366 : Formula × Formula := cutRight [false,false] index4364

private def index4367 : Formula × Formula := cutLeft [true] index4365

private def index4368 : Formula × Formula := cutRight [true] index4365

private theorem indexEq4367 : cutSame index4367 := by
  decide +kernel

private def index4369 : Formula × Formula := cutLeft [true] index4368

private def index4370 : Formula × Formula := cutRight [true] index4368

private theorem indexEq4369 : cutSame index4369 := by
  decide +kernel

private def index4371 : Formula × Formula := cutLeft [true] index4370

private def index4372 : Formula × Formula := cutRight [true] index4370

private theorem indexEq4371 : cutSame index4371 := by
  decide +kernel

private theorem indexEq4372 : cutSame index4372 := by
  decide +kernel

private theorem indexEq4370 : cutSame index4370 :=
  cutJoin [true] index4370 (by rfl) (by rfl) indexEq4371 indexEq4372

private theorem indexEq4368 : cutSame index4368 :=
  cutJoin [true] index4368 (by rfl) (by rfl) indexEq4369 indexEq4370

private theorem indexEq4365 : cutSame index4365 :=
  cutJoin [true] index4365 (by rfl) (by rfl) indexEq4367 indexEq4368

private theorem indexEq4366 : cutSame index4366 := by
  decide +kernel

private theorem indexEq4364 : cutSame index4364 :=
  cutJoin [false,false] index4364 (by rfl) (by rfl) indexEq4365 indexEq4366

private theorem indexEq4362 : cutSame index4362 :=
  cutJoin [false,false] index4362 (by rfl) (by rfl) indexEq4363 indexEq4364

private theorem indexEq4360 : cutSame index4360 :=
  cutJoin [false,false] index4360 (by rfl) (by rfl) indexEq4361 indexEq4362

private theorem indexEq4358 : cutSame index4358 :=
  cutJoin [false,false,true,false,false] index4358 (by rfl) (by rfl) indexEq4359 indexEq4360

private theorem indexEq4356 : cutSame index4356 :=
  cutJoin [false,false] index4356 (by rfl) (by rfl) indexEq4357 indexEq4358

private theorem indexEq4354 : cutSame index4354 :=
  cutJoin [false] index4354 (by rfl) (by rfl) indexEq4355 indexEq4356

private theorem indexEq4352 : cutSame index4352 :=
  cutJoin [true] index4352 (by rfl) (by rfl) indexEq4353 indexEq4354

private theorem indexEq4350 : cutSame index4350 :=
  cutJoin [true] index4350 (by rfl) (by rfl) indexEq4351 indexEq4352

private theorem indexEq4348 : cutSame index4348 :=
  cutJoin [true] index4348 (by rfl) (by rfl) indexEq4349 indexEq4350

private theorem indexEq4345 : cutSame index4345 :=
  cutJoin [true] index4345 (by rfl) (by rfl) indexEq4347 indexEq4348

private theorem indexEq4346 : cutSame index4346 := by
  decide +kernel

private theorem indexEq4344 : cutSame index4344 :=
  cutJoin [false,false] index4344 (by rfl) (by rfl) indexEq4345 indexEq4346

private theorem indexEq4342 : cutSame index4342 :=
  cutJoin [false,false] index4342 (by rfl) (by rfl) indexEq4343 indexEq4344

private theorem indexEq4340 : cutSame index4340 :=
  cutJoin [false,false] index4340 (by rfl) (by rfl) indexEq4341 indexEq4342

private theorem indexEq4338 : cutSame index4338 :=
  cutJoin [false,false,true,false,false] index4338 (by rfl) (by rfl) indexEq4339 indexEq4340

private theorem indexEq4336 : cutSame index4336 :=
  cutJoin [false,false] index4336 (by rfl) (by rfl) indexEq4337 indexEq4338

private theorem indexEq4266 : cutSame index4266 :=
  cutJoin [false,false] index4266 (by rfl) (by rfl) indexEq4335 indexEq4336

private theorem indexEq4220 : cutSame index4220 :=
  cutJoin [false,false] index4220 (by rfl) (by rfl) indexEq4265 indexEq4266

private theorem indexEq4217 : cutSame index4217 :=
  cutJoin [false,true,false,false,true,false,false] index4217 (by rfl) (by rfl) indexEq4219 indexEq4220

private theorem indexEq4218 : cutSame index4218 := by
  decide +kernel

private theorem indexEq4216 : cutSame index4216 :=
  cutJoin [false,false] index4216 (by rfl) (by rfl) indexEq4217 indexEq4218

private theorem indexEq4213 : cutSame index4213 :=
  cutJoin [false,true,false,false,true,false,false] index4213 (by rfl) (by rfl) indexEq4215 indexEq4216

private def index4373 : Formula × Formula := cutLeft [false,false,true,false,false,true,false,false] index4214

private def index4374 : Formula × Formula := cutRight [false,false,true,false,false,true,false,false] index4214

private theorem indexEq4373 : cutSame index4373 := by
  decide +kernel

private def index4375 : Formula × Formula := cutLeft [false,false] index4374

private def index4376 : Formula × Formula := cutRight [false,false] index4374

private def index4377 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4375

private def index4378 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4375

private theorem indexEq4377 : cutSame index4377 := by
  decide +kernel

private def index4379 : Formula × Formula := cutLeft [false,false] index4378

private def index4380 : Formula × Formula := cutRight [false,false] index4378

private def index4381 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4379

private def index4382 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4379

private def index4383 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4381

private def index4384 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4381

private def index4385 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4383

private def index4386 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4383

private def index4387 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4385

private def index4388 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4385

private theorem indexEq4387 : cutSame index4387 := by
  decide +kernel

private def index4389 : Formula × Formula := cutLeft [false,false] index4388

private def index4390 : Formula × Formula := cutRight [false,false] index4388

private theorem indexEq4389 : cutSame index4389 := by
  decide +kernel

private def index4391 : Formula × Formula := cutLeft [false,false] index4390

private def index4392 : Formula × Formula := cutRight [false,false] index4390

private theorem indexEq4391 : cutSame index4391 := by
  decide +kernel

private def index4393 : Formula × Formula := cutLeft [false,false] index4392

private def index4394 : Formula × Formula := cutRight [false,false] index4392

private theorem indexEq4393 : cutSame index4393 := by
  decide +kernel

private def index4395 : Formula × Formula := cutLeft [false,false,true,false,false] index4394

private def index4396 : Formula × Formula := cutRight [false,false,true,false,false] index4394

private theorem indexEq4395 : cutSame index4395 := by
  decide +kernel

private def index4397 : Formula × Formula := cutLeft [false,false] index4396

private def index4398 : Formula × Formula := cutRight [false,false] index4396

private theorem indexEq4397 : cutSame index4397 := by
  decide +kernel

private def index4399 : Formula × Formula := cutLeft [false,false] index4398

private def index4400 : Formula × Formula := cutRight [false,false] index4398

private theorem indexEq4399 : cutSame index4399 := by
  decide +kernel

private def index4401 : Formula × Formula := cutLeft [false,false] index4400

private def index4402 : Formula × Formula := cutRight [false,false] index4400

private def index4403 : Formula × Formula := cutLeft [true] index4401

private def index4404 : Formula × Formula := cutRight [true] index4401

private theorem indexEq4403 : cutSame index4403 := by
  decide +kernel

private def index4405 : Formula × Formula := cutLeft [true] index4404

private def index4406 : Formula × Formula := cutRight [true] index4404

private theorem indexEq4405 : cutSame index4405 := by
  decide +kernel

private def index4407 : Formula × Formula := cutLeft [true] index4406

private def index4408 : Formula × Formula := cutRight [true] index4406

private theorem indexEq4407 : cutSame index4407 := by
  decide +kernel

private def index4409 : Formula × Formula := cutLeft [true] index4408

private def index4410 : Formula × Formula := cutRight [true] index4408

private theorem indexEq4409 : cutSame index4409 := by
  decide +kernel

private def index4411 : Formula × Formula := cutLeft [false] index4410

private def index4412 : Formula × Formula := cutRight [false] index4410

private theorem indexEq4411 : cutSame index4411 := by
  decide +kernel

private def index4413 : Formula × Formula := cutLeft [false,false] index4412

private def index4414 : Formula × Formula := cutRight [false,false] index4412

private theorem indexEq4413 : cutSame index4413 := by
  decide +kernel

private def index4415 : Formula × Formula := cutLeft [false,false,true,false,false] index4414

private def index4416 : Formula × Formula := cutRight [false,false,true,false,false] index4414

private theorem indexEq4415 : cutSame index4415 := by
  decide +kernel

private def index4417 : Formula × Formula := cutLeft [false,false] index4416

private def index4418 : Formula × Formula := cutRight [false,false] index4416

private theorem indexEq4417 : cutSame index4417 := by
  decide +kernel

private def index4419 : Formula × Formula := cutLeft [false,false] index4418

private def index4420 : Formula × Formula := cutRight [false,false] index4418

private theorem indexEq4419 : cutSame index4419 := by
  decide +kernel

private def index4421 : Formula × Formula := cutLeft [false,false] index4420

private def index4422 : Formula × Formula := cutRight [false,false] index4420

private def index4423 : Formula × Formula := cutLeft [true] index4421

private def index4424 : Formula × Formula := cutRight [true] index4421

private theorem indexEq4423 : cutSame index4423 := by
  decide +kernel

private def index4425 : Formula × Formula := cutLeft [true] index4424

private def index4426 : Formula × Formula := cutRight [true] index4424

private theorem indexEq4425 : cutSame index4425 := by
  decide +kernel

private def index4427 : Formula × Formula := cutLeft [true] index4426

private def index4428 : Formula × Formula := cutRight [true] index4426

private theorem indexEq4427 : cutSame index4427 := by
  decide +kernel

private theorem indexEq4428 : cutSame index4428 := by
  decide +kernel

private theorem indexEq4426 : cutSame index4426 :=
  cutJoin [true] index4426 (by rfl) (by rfl) indexEq4427 indexEq4428

private theorem indexEq4424 : cutSame index4424 :=
  cutJoin [true] index4424 (by rfl) (by rfl) indexEq4425 indexEq4426

private theorem indexEq4421 : cutSame index4421 :=
  cutJoin [true] index4421 (by rfl) (by rfl) indexEq4423 indexEq4424

private theorem indexEq4422 : cutSame index4422 := by
  decide +kernel

private theorem indexEq4420 : cutSame index4420 :=
  cutJoin [false,false] index4420 (by rfl) (by rfl) indexEq4421 indexEq4422

private theorem indexEq4418 : cutSame index4418 :=
  cutJoin [false,false] index4418 (by rfl) (by rfl) indexEq4419 indexEq4420

private theorem indexEq4416 : cutSame index4416 :=
  cutJoin [false,false] index4416 (by rfl) (by rfl) indexEq4417 indexEq4418

private theorem indexEq4414 : cutSame index4414 :=
  cutJoin [false,false,true,false,false] index4414 (by rfl) (by rfl) indexEq4415 indexEq4416

private theorem indexEq4412 : cutSame index4412 :=
  cutJoin [false,false] index4412 (by rfl) (by rfl) indexEq4413 indexEq4414

private theorem indexEq4410 : cutSame index4410 :=
  cutJoin [false] index4410 (by rfl) (by rfl) indexEq4411 indexEq4412

private theorem indexEq4408 : cutSame index4408 :=
  cutJoin [true] index4408 (by rfl) (by rfl) indexEq4409 indexEq4410

private theorem indexEq4406 : cutSame index4406 :=
  cutJoin [true] index4406 (by rfl) (by rfl) indexEq4407 indexEq4408

private theorem indexEq4404 : cutSame index4404 :=
  cutJoin [true] index4404 (by rfl) (by rfl) indexEq4405 indexEq4406

private theorem indexEq4401 : cutSame index4401 :=
  cutJoin [true] index4401 (by rfl) (by rfl) indexEq4403 indexEq4404

private theorem indexEq4402 : cutSame index4402 := by
  decide +kernel

private theorem indexEq4400 : cutSame index4400 :=
  cutJoin [false,false] index4400 (by rfl) (by rfl) indexEq4401 indexEq4402

private theorem indexEq4398 : cutSame index4398 :=
  cutJoin [false,false] index4398 (by rfl) (by rfl) indexEq4399 indexEq4400

private theorem indexEq4396 : cutSame index4396 :=
  cutJoin [false,false] index4396 (by rfl) (by rfl) indexEq4397 indexEq4398

private theorem indexEq4394 : cutSame index4394 :=
  cutJoin [false,false,true,false,false] index4394 (by rfl) (by rfl) indexEq4395 indexEq4396

private theorem indexEq4392 : cutSame index4392 :=
  cutJoin [false,false] index4392 (by rfl) (by rfl) indexEq4393 indexEq4394

private theorem indexEq4390 : cutSame index4390 :=
  cutJoin [false,false] index4390 (by rfl) (by rfl) indexEq4391 indexEq4392

private theorem indexEq4388 : cutSame index4388 :=
  cutJoin [false,false] index4388 (by rfl) (by rfl) indexEq4389 indexEq4390

private theorem indexEq4385 : cutSame index4385 :=
  cutJoin [false,true,false,false,true,false,false] index4385 (by rfl) (by rfl) indexEq4387 indexEq4388

private theorem indexEq4386 : cutSame index4386 := by
  decide +kernel

private theorem indexEq4383 : cutSame index4383 :=
  cutJoin [false,true,false,false,true,false,false] index4383 (by rfl) (by rfl) indexEq4385 indexEq4386

private def index4429 : Formula × Formula := cutLeft [false,false] index4384

private def index4430 : Formula × Formula := cutRight [false,false] index4384

private def index4431 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4429

private def index4432 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4429

private theorem indexEq4431 : cutSame index4431 := by
  decide +kernel

private def index4433 : Formula × Formula := cutLeft [false,false] index4432

private def index4434 : Formula × Formula := cutRight [false,false] index4432

private def index4435 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4433

private def index4436 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4433

private def index4437 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4435

private def index4438 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4435

private theorem indexEq4437 : cutSame index4437 := by
  decide +kernel

private def index4439 : Formula × Formula := cutLeft [false,false] index4438

private def index4440 : Formula × Formula := cutRight [false,false] index4438

private theorem indexEq4439 : cutSame index4439 := by
  decide +kernel

private def index4441 : Formula × Formula := cutLeft [false,false] index4440

private def index4442 : Formula × Formula := cutRight [false,false] index4440

private theorem indexEq4441 : cutSame index4441 := by
  decide +kernel

private def index4443 : Formula × Formula := cutLeft [false,false] index4442

private def index4444 : Formula × Formula := cutRight [false,false] index4442

private theorem indexEq4443 : cutSame index4443 := by
  decide +kernel

private def index4445 : Formula × Formula := cutLeft [false,false,true,false,false] index4444

private def index4446 : Formula × Formula := cutRight [false,false,true,false,false] index4444

private theorem indexEq4445 : cutSame index4445 := by
  decide +kernel

private def index4447 : Formula × Formula := cutLeft [false,false] index4446

private def index4448 : Formula × Formula := cutRight [false,false] index4446

private theorem indexEq4447 : cutSame index4447 := by
  decide +kernel

private def index4449 : Formula × Formula := cutLeft [false,false] index4448

private def index4450 : Formula × Formula := cutRight [false,false] index4448

private theorem indexEq4449 : cutSame index4449 := by
  decide +kernel

private def index4451 : Formula × Formula := cutLeft [false,false] index4450

private def index4452 : Formula × Formula := cutRight [false,false] index4450

private def index4453 : Formula × Formula := cutLeft [true] index4451

private def index4454 : Formula × Formula := cutRight [true] index4451

private theorem indexEq4453 : cutSame index4453 := by
  decide +kernel

private def index4455 : Formula × Formula := cutLeft [true] index4454

private def index4456 : Formula × Formula := cutRight [true] index4454

private theorem indexEq4455 : cutSame index4455 := by
  decide +kernel

private def index4457 : Formula × Formula := cutLeft [true] index4456

private def index4458 : Formula × Formula := cutRight [true] index4456

private theorem indexEq4457 : cutSame index4457 := by
  decide +kernel

private def index4459 : Formula × Formula := cutLeft [true] index4458

private def index4460 : Formula × Formula := cutRight [true] index4458

private theorem indexEq4459 : cutSame index4459 := by
  decide +kernel

private def index4461 : Formula × Formula := cutLeft [false] index4460

private def index4462 : Formula × Formula := cutRight [false] index4460

private theorem indexEq4461 : cutSame index4461 := by
  decide +kernel

private def index4463 : Formula × Formula := cutLeft [false,false] index4462

private def index4464 : Formula × Formula := cutRight [false,false] index4462

private theorem indexEq4463 : cutSame index4463 := by
  decide +kernel

private def index4465 : Formula × Formula := cutLeft [false,false,true,false,false] index4464

private def index4466 : Formula × Formula := cutRight [false,false,true,false,false] index4464

private theorem indexEq4465 : cutSame index4465 := by
  decide +kernel

private def index4467 : Formula × Formula := cutLeft [false,false] index4466

private def index4468 : Formula × Formula := cutRight [false,false] index4466

private theorem indexEq4467 : cutSame index4467 := by
  decide +kernel

private def index4469 : Formula × Formula := cutLeft [false,false] index4468

private def index4470 : Formula × Formula := cutRight [false,false] index4468

private theorem indexEq4469 : cutSame index4469 := by
  decide +kernel

private def index4471 : Formula × Formula := cutLeft [false,false] index4470

private def index4472 : Formula × Formula := cutRight [false,false] index4470

private def index4473 : Formula × Formula := cutLeft [true] index4471

private def index4474 : Formula × Formula := cutRight [true] index4471

private theorem indexEq4473 : cutSame index4473 := by
  decide +kernel

private def index4475 : Formula × Formula := cutLeft [true] index4474

private def index4476 : Formula × Formula := cutRight [true] index4474

private theorem indexEq4475 : cutSame index4475 := by
  decide +kernel

private def index4477 : Formula × Formula := cutLeft [true] index4476

private def index4478 : Formula × Formula := cutRight [true] index4476

private theorem indexEq4477 : cutSame index4477 := by
  decide +kernel

private theorem indexEq4478 : cutSame index4478 := by
  decide +kernel

private theorem indexEq4476 : cutSame index4476 :=
  cutJoin [true] index4476 (by rfl) (by rfl) indexEq4477 indexEq4478

private theorem indexEq4474 : cutSame index4474 :=
  cutJoin [true] index4474 (by rfl) (by rfl) indexEq4475 indexEq4476

private theorem indexEq4471 : cutSame index4471 :=
  cutJoin [true] index4471 (by rfl) (by rfl) indexEq4473 indexEq4474

private theorem indexEq4472 : cutSame index4472 := by
  decide +kernel

private theorem indexEq4470 : cutSame index4470 :=
  cutJoin [false,false] index4470 (by rfl) (by rfl) indexEq4471 indexEq4472

private theorem indexEq4468 : cutSame index4468 :=
  cutJoin [false,false] index4468 (by rfl) (by rfl) indexEq4469 indexEq4470

private theorem indexEq4466 : cutSame index4466 :=
  cutJoin [false,false] index4466 (by rfl) (by rfl) indexEq4467 indexEq4468

private theorem indexEq4464 : cutSame index4464 :=
  cutJoin [false,false,true,false,false] index4464 (by rfl) (by rfl) indexEq4465 indexEq4466

private theorem indexEq4462 : cutSame index4462 :=
  cutJoin [false,false] index4462 (by rfl) (by rfl) indexEq4463 indexEq4464

private theorem indexEq4460 : cutSame index4460 :=
  cutJoin [false] index4460 (by rfl) (by rfl) indexEq4461 indexEq4462

private theorem indexEq4458 : cutSame index4458 :=
  cutJoin [true] index4458 (by rfl) (by rfl) indexEq4459 indexEq4460

private theorem indexEq4456 : cutSame index4456 :=
  cutJoin [true] index4456 (by rfl) (by rfl) indexEq4457 indexEq4458

private theorem indexEq4454 : cutSame index4454 :=
  cutJoin [true] index4454 (by rfl) (by rfl) indexEq4455 indexEq4456

private theorem indexEq4451 : cutSame index4451 :=
  cutJoin [true] index4451 (by rfl) (by rfl) indexEq4453 indexEq4454

private theorem indexEq4452 : cutSame index4452 := by
  decide +kernel

private theorem indexEq4450 : cutSame index4450 :=
  cutJoin [false,false] index4450 (by rfl) (by rfl) indexEq4451 indexEq4452

private theorem indexEq4448 : cutSame index4448 :=
  cutJoin [false,false] index4448 (by rfl) (by rfl) indexEq4449 indexEq4450

private theorem indexEq4446 : cutSame index4446 :=
  cutJoin [false,false] index4446 (by rfl) (by rfl) indexEq4447 indexEq4448

private theorem indexEq4444 : cutSame index4444 :=
  cutJoin [false,false,true,false,false] index4444 (by rfl) (by rfl) indexEq4445 indexEq4446

private theorem indexEq4442 : cutSame index4442 :=
  cutJoin [false,false] index4442 (by rfl) (by rfl) indexEq4443 indexEq4444

private theorem indexEq4440 : cutSame index4440 :=
  cutJoin [false,false] index4440 (by rfl) (by rfl) indexEq4441 indexEq4442

private theorem indexEq4438 : cutSame index4438 :=
  cutJoin [false,false] index4438 (by rfl) (by rfl) indexEq4439 indexEq4440

private theorem indexEq4435 : cutSame index4435 :=
  cutJoin [false,true,false,false,true,false,false] index4435 (by rfl) (by rfl) indexEq4437 indexEq4438

private def index4479 : Formula × Formula := cutLeft [false,false] index4436

private def index4480 : Formula × Formula := cutRight [false,false] index4436

private theorem indexEq4479 : cutSame index4479 := by
  decide +kernel

private def index4481 : Formula × Formula := cutLeft [false,false] index4480

private def index4482 : Formula × Formula := cutRight [false,false] index4480

private theorem indexEq4481 : cutSame index4481 := by
  decide +kernel

private def index4483 : Formula × Formula := cutLeft [false,false] index4482

private def index4484 : Formula × Formula := cutRight [false,false] index4482

private theorem indexEq4483 : cutSame index4483 := by
  decide +kernel

private def index4485 : Formula × Formula := cutLeft [false,false,true,false,false] index4484

private def index4486 : Formula × Formula := cutRight [false,false,true,false,false] index4484

private theorem indexEq4485 : cutSame index4485 := by
  decide +kernel

private def index4487 : Formula × Formula := cutLeft [false,false] index4486

private def index4488 : Formula × Formula := cutRight [false,false] index4486

private theorem indexEq4487 : cutSame index4487 := by
  decide +kernel

private def index4489 : Formula × Formula := cutLeft [false,false] index4488

private def index4490 : Formula × Formula := cutRight [false,false] index4488

private theorem indexEq4489 : cutSame index4489 := by
  decide +kernel

private def index4491 : Formula × Formula := cutLeft [false,false] index4490

private def index4492 : Formula × Formula := cutRight [false,false] index4490

private def index4493 : Formula × Formula := cutLeft [true] index4491

private def index4494 : Formula × Formula := cutRight [true] index4491

private theorem indexEq4493 : cutSame index4493 := by
  decide +kernel

private def index4495 : Formula × Formula := cutLeft [true] index4494

private def index4496 : Formula × Formula := cutRight [true] index4494

private theorem indexEq4495 : cutSame index4495 := by
  decide +kernel

private def index4497 : Formula × Formula := cutLeft [true] index4496

private def index4498 : Formula × Formula := cutRight [true] index4496

private theorem indexEq4497 : cutSame index4497 := by
  decide +kernel

private theorem indexEq4498 : cutSame index4498 := by
  decide +kernel

private theorem indexEq4496 : cutSame index4496 :=
  cutJoin [true] index4496 (by rfl) (by rfl) indexEq4497 indexEq4498

private theorem indexEq4494 : cutSame index4494 :=
  cutJoin [true] index4494 (by rfl) (by rfl) indexEq4495 indexEq4496

private theorem indexEq4491 : cutSame index4491 :=
  cutJoin [true] index4491 (by rfl) (by rfl) indexEq4493 indexEq4494

private theorem indexEq4492 : cutSame index4492 := by
  decide +kernel

private theorem indexEq4490 : cutSame index4490 :=
  cutJoin [false,false] index4490 (by rfl) (by rfl) indexEq4491 indexEq4492

private theorem indexEq4488 : cutSame index4488 :=
  cutJoin [false,false] index4488 (by rfl) (by rfl) indexEq4489 indexEq4490

private theorem indexEq4486 : cutSame index4486 :=
  cutJoin [false,false] index4486 (by rfl) (by rfl) indexEq4487 indexEq4488

private theorem indexEq4484 : cutSame index4484 :=
  cutJoin [false,false,true,false,false] index4484 (by rfl) (by rfl) indexEq4485 indexEq4486

private theorem indexEq4482 : cutSame index4482 :=
  cutJoin [false,false] index4482 (by rfl) (by rfl) indexEq4483 indexEq4484

private theorem indexEq4480 : cutSame index4480 :=
  cutJoin [false,false] index4480 (by rfl) (by rfl) indexEq4481 indexEq4482

private theorem indexEq4436 : cutSame index4436 :=
  cutJoin [false,false] index4436 (by rfl) (by rfl) indexEq4479 indexEq4480

private theorem indexEq4433 : cutSame index4433 :=
  cutJoin [false,true,false,false,true,false,false] index4433 (by rfl) (by rfl) indexEq4435 indexEq4436

private theorem indexEq4434 : cutSame index4434 := by
  decide +kernel

private theorem indexEq4432 : cutSame index4432 :=
  cutJoin [false,false] index4432 (by rfl) (by rfl) indexEq4433 indexEq4434

private theorem indexEq4429 : cutSame index4429 :=
  cutJoin [false,true,false,false,true,false,false] index4429 (by rfl) (by rfl) indexEq4431 indexEq4432

private def index4499 : Formula × Formula := cutLeft [false,false] index4430

private def index4500 : Formula × Formula := cutRight [false,false] index4430

private theorem indexEq4499 : cutSame index4499 := by
  decide +kernel

private def index4501 : Formula × Formula := cutLeft [false,false] index4500

private def index4502 : Formula × Formula := cutRight [false,false] index4500

private theorem indexEq4501 : cutSame index4501 := by
  decide +kernel

private def index4503 : Formula × Formula := cutLeft [false,false,true,false,false] index4502

private def index4504 : Formula × Formula := cutRight [false,false,true,false,false] index4502

private theorem indexEq4503 : cutSame index4503 := by
  decide +kernel

private def index4505 : Formula × Formula := cutLeft [false,false] index4504

private def index4506 : Formula × Formula := cutRight [false,false] index4504

private theorem indexEq4505 : cutSame index4505 := by
  decide +kernel

private def index4507 : Formula × Formula := cutLeft [false,false] index4506

private def index4508 : Formula × Formula := cutRight [false,false] index4506

private theorem indexEq4507 : cutSame index4507 := by
  decide +kernel

private def index4509 : Formula × Formula := cutLeft [false,false] index4508

private def index4510 : Formula × Formula := cutRight [false,false] index4508

private def index4511 : Formula × Formula := cutLeft [true] index4509

private def index4512 : Formula × Formula := cutRight [true] index4509

private theorem indexEq4511 : cutSame index4511 := by
  decide +kernel

private def index4513 : Formula × Formula := cutLeft [true] index4512

private def index4514 : Formula × Formula := cutRight [true] index4512

private theorem indexEq4513 : cutSame index4513 := by
  decide +kernel

private def index4515 : Formula × Formula := cutLeft [true] index4514

private def index4516 : Formula × Formula := cutRight [true] index4514

private theorem indexEq4515 : cutSame index4515 := by
  decide +kernel

private def index4517 : Formula × Formula := cutLeft [true] index4516

private def index4518 : Formula × Formula := cutRight [true] index4516

private theorem indexEq4517 : cutSame index4517 := by
  decide +kernel

private def index4519 : Formula × Formula := cutLeft [false] index4518

private def index4520 : Formula × Formula := cutRight [false] index4518

private theorem indexEq4519 : cutSame index4519 := by
  decide +kernel

private def index4521 : Formula × Formula := cutLeft [false,false] index4520

private def index4522 : Formula × Formula := cutRight [false,false] index4520

private theorem indexEq4521 : cutSame index4521 := by
  decide +kernel

private def index4523 : Formula × Formula := cutLeft [false,false,true,false,false] index4522

private def index4524 : Formula × Formula := cutRight [false,false,true,false,false] index4522

private theorem indexEq4523 : cutSame index4523 := by
  decide +kernel

private def index4525 : Formula × Formula := cutLeft [false,false] index4524

private def index4526 : Formula × Formula := cutRight [false,false] index4524

private theorem indexEq4525 : cutSame index4525 := by
  decide +kernel

private def index4527 : Formula × Formula := cutLeft [false,false] index4526

private def index4528 : Formula × Formula := cutRight [false,false] index4526

private theorem indexEq4527 : cutSame index4527 := by
  decide +kernel

private def index4529 : Formula × Formula := cutLeft [false,false] index4528

private def index4530 : Formula × Formula := cutRight [false,false] index4528

private def index4531 : Formula × Formula := cutLeft [true] index4529

private def index4532 : Formula × Formula := cutRight [true] index4529

private theorem indexEq4531 : cutSame index4531 := by
  decide +kernel

private def index4533 : Formula × Formula := cutLeft [true] index4532

private def index4534 : Formula × Formula := cutRight [true] index4532

private theorem indexEq4533 : cutSame index4533 := by
  decide +kernel

private def index4535 : Formula × Formula := cutLeft [true] index4534

private def index4536 : Formula × Formula := cutRight [true] index4534

private theorem indexEq4535 : cutSame index4535 := by
  decide +kernel

private theorem indexEq4536 : cutSame index4536 := by
  decide +kernel

private theorem indexEq4534 : cutSame index4534 :=
  cutJoin [true] index4534 (by rfl) (by rfl) indexEq4535 indexEq4536

private theorem indexEq4532 : cutSame index4532 :=
  cutJoin [true] index4532 (by rfl) (by rfl) indexEq4533 indexEq4534

private theorem indexEq4529 : cutSame index4529 :=
  cutJoin [true] index4529 (by rfl) (by rfl) indexEq4531 indexEq4532

private theorem indexEq4530 : cutSame index4530 := by
  decide +kernel

private theorem indexEq4528 : cutSame index4528 :=
  cutJoin [false,false] index4528 (by rfl) (by rfl) indexEq4529 indexEq4530

private theorem indexEq4526 : cutSame index4526 :=
  cutJoin [false,false] index4526 (by rfl) (by rfl) indexEq4527 indexEq4528

private theorem indexEq4524 : cutSame index4524 :=
  cutJoin [false,false] index4524 (by rfl) (by rfl) indexEq4525 indexEq4526

private theorem indexEq4522 : cutSame index4522 :=
  cutJoin [false,false,true,false,false] index4522 (by rfl) (by rfl) indexEq4523 indexEq4524

private theorem indexEq4520 : cutSame index4520 :=
  cutJoin [false,false] index4520 (by rfl) (by rfl) indexEq4521 indexEq4522

private theorem indexEq4518 : cutSame index4518 :=
  cutJoin [false] index4518 (by rfl) (by rfl) indexEq4519 indexEq4520

private theorem indexEq4516 : cutSame index4516 :=
  cutJoin [true] index4516 (by rfl) (by rfl) indexEq4517 indexEq4518

private theorem indexEq4514 : cutSame index4514 :=
  cutJoin [true] index4514 (by rfl) (by rfl) indexEq4515 indexEq4516

private theorem indexEq4512 : cutSame index4512 :=
  cutJoin [true] index4512 (by rfl) (by rfl) indexEq4513 indexEq4514

private theorem indexEq4509 : cutSame index4509 :=
  cutJoin [true] index4509 (by rfl) (by rfl) indexEq4511 indexEq4512

private theorem indexEq4510 : cutSame index4510 := by
  decide +kernel

private theorem indexEq4508 : cutSame index4508 :=
  cutJoin [false,false] index4508 (by rfl) (by rfl) indexEq4509 indexEq4510

private theorem indexEq4506 : cutSame index4506 :=
  cutJoin [false,false] index4506 (by rfl) (by rfl) indexEq4507 indexEq4508

private theorem indexEq4504 : cutSame index4504 :=
  cutJoin [false,false] index4504 (by rfl) (by rfl) indexEq4505 indexEq4506

private theorem indexEq4502 : cutSame index4502 :=
  cutJoin [false,false,true,false,false] index4502 (by rfl) (by rfl) indexEq4503 indexEq4504

private theorem indexEq4500 : cutSame index4500 :=
  cutJoin [false,false] index4500 (by rfl) (by rfl) indexEq4501 indexEq4502

private theorem indexEq4430 : cutSame index4430 :=
  cutJoin [false,false] index4430 (by rfl) (by rfl) indexEq4499 indexEq4500

private theorem indexEq4384 : cutSame index4384 :=
  cutJoin [false,false] index4384 (by rfl) (by rfl) indexEq4429 indexEq4430

private theorem indexEq4381 : cutSame index4381 :=
  cutJoin [false,true,false,false,true,false,false] index4381 (by rfl) (by rfl) indexEq4383 indexEq4384

private def index4537 : Formula × Formula := cutLeft [false,false] index4382

private def index4538 : Formula × Formula := cutRight [false,false] index4382

private def index4539 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4537

private def index4540 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4537

private theorem indexEq4539 : cutSame index4539 := by
  decide +kernel

private def index4541 : Formula × Formula := cutLeft [false,false] index4540

private def index4542 : Formula × Formula := cutRight [false,false] index4540

private def index4543 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4541

private def index4544 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4541

private def index4545 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4543

private def index4546 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4543

private def index4547 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4545

private def index4548 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4545

private theorem indexEq4547 : cutSame index4547 := by
  decide +kernel

private def index4549 : Formula × Formula := cutLeft [false,false] index4548

private def index4550 : Formula × Formula := cutRight [false,false] index4548

private theorem indexEq4549 : cutSame index4549 := by
  decide +kernel

private def index4551 : Formula × Formula := cutLeft [false,false] index4550

private def index4552 : Formula × Formula := cutRight [false,false] index4550

private theorem indexEq4551 : cutSame index4551 := by
  decide +kernel

private def index4553 : Formula × Formula := cutLeft [false,false] index4552

private def index4554 : Formula × Formula := cutRight [false,false] index4552

private theorem indexEq4553 : cutSame index4553 := by
  decide +kernel

private def index4555 : Formula × Formula := cutLeft [false,false,true,false,false] index4554

private def index4556 : Formula × Formula := cutRight [false,false,true,false,false] index4554

private theorem indexEq4555 : cutSame index4555 := by
  decide +kernel

private def index4557 : Formula × Formula := cutLeft [false,false] index4556

private def index4558 : Formula × Formula := cutRight [false,false] index4556

private theorem indexEq4557 : cutSame index4557 := by
  decide +kernel

private def index4559 : Formula × Formula := cutLeft [false,false] index4558

private def index4560 : Formula × Formula := cutRight [false,false] index4558

private theorem indexEq4559 : cutSame index4559 := by
  decide +kernel

private def index4561 : Formula × Formula := cutLeft [false,false] index4560

private def index4562 : Formula × Formula := cutRight [false,false] index4560

private def index4563 : Formula × Formula := cutLeft [true] index4561

private def index4564 : Formula × Formula := cutRight [true] index4561

private theorem indexEq4563 : cutSame index4563 := by
  decide +kernel

private def index4565 : Formula × Formula := cutLeft [true] index4564

private def index4566 : Formula × Formula := cutRight [true] index4564

private theorem indexEq4565 : cutSame index4565 := by
  decide +kernel

private def index4567 : Formula × Formula := cutLeft [true] index4566

private def index4568 : Formula × Formula := cutRight [true] index4566

private theorem indexEq4567 : cutSame index4567 := by
  decide +kernel

private def index4569 : Formula × Formula := cutLeft [true] index4568

private def index4570 : Formula × Formula := cutRight [true] index4568

private theorem indexEq4569 : cutSame index4569 := by
  decide +kernel

private def index4571 : Formula × Formula := cutLeft [false] index4570

private def index4572 : Formula × Formula := cutRight [false] index4570

private theorem indexEq4571 : cutSame index4571 := by
  decide +kernel

private def index4573 : Formula × Formula := cutLeft [false,false] index4572

private def index4574 : Formula × Formula := cutRight [false,false] index4572

private theorem indexEq4573 : cutSame index4573 := by
  decide +kernel

private def index4575 : Formula × Formula := cutLeft [false,false,true,false,false] index4574

private def index4576 : Formula × Formula := cutRight [false,false,true,false,false] index4574

private theorem indexEq4575 : cutSame index4575 := by
  decide +kernel

private def index4577 : Formula × Formula := cutLeft [false,false] index4576

private def index4578 : Formula × Formula := cutRight [false,false] index4576

private theorem indexEq4577 : cutSame index4577 := by
  decide +kernel

private def index4579 : Formula × Formula := cutLeft [false,false] index4578

private def index4580 : Formula × Formula := cutRight [false,false] index4578

private theorem indexEq4579 : cutSame index4579 := by
  decide +kernel

private def index4581 : Formula × Formula := cutLeft [false,false] index4580

private def index4582 : Formula × Formula := cutRight [false,false] index4580

private def index4583 : Formula × Formula := cutLeft [true] index4581

private def index4584 : Formula × Formula := cutRight [true] index4581

private theorem indexEq4583 : cutSame index4583 := by
  decide +kernel

private def index4585 : Formula × Formula := cutLeft [true] index4584

private def index4586 : Formula × Formula := cutRight [true] index4584

private theorem indexEq4585 : cutSame index4585 := by
  decide +kernel

private def index4587 : Formula × Formula := cutLeft [true] index4586

private def index4588 : Formula × Formula := cutRight [true] index4586

private theorem indexEq4587 : cutSame index4587 := by
  decide +kernel

private theorem indexEq4588 : cutSame index4588 := by
  decide +kernel

private theorem indexEq4586 : cutSame index4586 :=
  cutJoin [true] index4586 (by rfl) (by rfl) indexEq4587 indexEq4588

private theorem indexEq4584 : cutSame index4584 :=
  cutJoin [true] index4584 (by rfl) (by rfl) indexEq4585 indexEq4586

private theorem indexEq4581 : cutSame index4581 :=
  cutJoin [true] index4581 (by rfl) (by rfl) indexEq4583 indexEq4584

private theorem indexEq4582 : cutSame index4582 := by
  decide +kernel

private theorem indexEq4580 : cutSame index4580 :=
  cutJoin [false,false] index4580 (by rfl) (by rfl) indexEq4581 indexEq4582

private theorem indexEq4578 : cutSame index4578 :=
  cutJoin [false,false] index4578 (by rfl) (by rfl) indexEq4579 indexEq4580

private theorem indexEq4576 : cutSame index4576 :=
  cutJoin [false,false] index4576 (by rfl) (by rfl) indexEq4577 indexEq4578

private theorem indexEq4574 : cutSame index4574 :=
  cutJoin [false,false,true,false,false] index4574 (by rfl) (by rfl) indexEq4575 indexEq4576

private theorem indexEq4572 : cutSame index4572 :=
  cutJoin [false,false] index4572 (by rfl) (by rfl) indexEq4573 indexEq4574

private theorem indexEq4570 : cutSame index4570 :=
  cutJoin [false] index4570 (by rfl) (by rfl) indexEq4571 indexEq4572

private theorem indexEq4568 : cutSame index4568 :=
  cutJoin [true] index4568 (by rfl) (by rfl) indexEq4569 indexEq4570

private theorem indexEq4566 : cutSame index4566 :=
  cutJoin [true] index4566 (by rfl) (by rfl) indexEq4567 indexEq4568

private theorem indexEq4564 : cutSame index4564 :=
  cutJoin [true] index4564 (by rfl) (by rfl) indexEq4565 indexEq4566

private theorem indexEq4561 : cutSame index4561 :=
  cutJoin [true] index4561 (by rfl) (by rfl) indexEq4563 indexEq4564

private theorem indexEq4562 : cutSame index4562 := by
  decide +kernel

private theorem indexEq4560 : cutSame index4560 :=
  cutJoin [false,false] index4560 (by rfl) (by rfl) indexEq4561 indexEq4562

private theorem indexEq4558 : cutSame index4558 :=
  cutJoin [false,false] index4558 (by rfl) (by rfl) indexEq4559 indexEq4560

private theorem indexEq4556 : cutSame index4556 :=
  cutJoin [false,false] index4556 (by rfl) (by rfl) indexEq4557 indexEq4558

private theorem indexEq4554 : cutSame index4554 :=
  cutJoin [false,false,true,false,false] index4554 (by rfl) (by rfl) indexEq4555 indexEq4556

private theorem indexEq4552 : cutSame index4552 :=
  cutJoin [false,false] index4552 (by rfl) (by rfl) indexEq4553 indexEq4554

private theorem indexEq4550 : cutSame index4550 :=
  cutJoin [false,false] index4550 (by rfl) (by rfl) indexEq4551 indexEq4552

private theorem indexEq4548 : cutSame index4548 :=
  cutJoin [false,false] index4548 (by rfl) (by rfl) indexEq4549 indexEq4550

private theorem indexEq4545 : cutSame index4545 :=
  cutJoin [false,true,false,false,true,false,false] index4545 (by rfl) (by rfl) indexEq4547 indexEq4548

private theorem indexEq4546 : cutSame index4546 := by
  decide +kernel

private theorem indexEq4543 : cutSame index4543 :=
  cutJoin [false,true,false,false,true,false,false] index4543 (by rfl) (by rfl) indexEq4545 indexEq4546

private def index4589 : Formula × Formula := cutLeft [false,false] index4544

private def index4590 : Formula × Formula := cutRight [false,false] index4544

private theorem indexEq4589 : cutSame index4589 := by
  decide +kernel

private def index4591 : Formula × Formula := cutLeft [false,false] index4590

private def index4592 : Formula × Formula := cutRight [false,false] index4590

private theorem indexEq4591 : cutSame index4591 := by
  decide +kernel

private def index4593 : Formula × Formula := cutLeft [false,false] index4592

private def index4594 : Formula × Formula := cutRight [false,false] index4592

private theorem indexEq4593 : cutSame index4593 := by
  decide +kernel

private def index4595 : Formula × Formula := cutLeft [false,false,true,false,false] index4594

private def index4596 : Formula × Formula := cutRight [false,false,true,false,false] index4594

private theorem indexEq4595 : cutSame index4595 := by
  decide +kernel

private def index4597 : Formula × Formula := cutLeft [false,false] index4596

private def index4598 : Formula × Formula := cutRight [false,false] index4596

private theorem indexEq4597 : cutSame index4597 := by
  decide +kernel

private def index4599 : Formula × Formula := cutLeft [false,false] index4598

private def index4600 : Formula × Formula := cutRight [false,false] index4598

private theorem indexEq4599 : cutSame index4599 := by
  decide +kernel

private def index4601 : Formula × Formula := cutLeft [false,false] index4600

private def index4602 : Formula × Formula := cutRight [false,false] index4600

private def index4603 : Formula × Formula := cutLeft [true] index4601

private def index4604 : Formula × Formula := cutRight [true] index4601

private theorem indexEq4603 : cutSame index4603 := by
  decide +kernel

private def index4605 : Formula × Formula := cutLeft [true] index4604

private def index4606 : Formula × Formula := cutRight [true] index4604

private theorem indexEq4605 : cutSame index4605 := by
  decide +kernel

private def index4607 : Formula × Formula := cutLeft [true] index4606

private def index4608 : Formula × Formula := cutRight [true] index4606

private theorem indexEq4607 : cutSame index4607 := by
  decide +kernel

private theorem indexEq4608 : cutSame index4608 := by
  decide +kernel

private theorem indexEq4606 : cutSame index4606 :=
  cutJoin [true] index4606 (by rfl) (by rfl) indexEq4607 indexEq4608

private theorem indexEq4604 : cutSame index4604 :=
  cutJoin [true] index4604 (by rfl) (by rfl) indexEq4605 indexEq4606

private theorem indexEq4601 : cutSame index4601 :=
  cutJoin [true] index4601 (by rfl) (by rfl) indexEq4603 indexEq4604

private theorem indexEq4602 : cutSame index4602 := by
  decide +kernel

private theorem indexEq4600 : cutSame index4600 :=
  cutJoin [false,false] index4600 (by rfl) (by rfl) indexEq4601 indexEq4602

private theorem indexEq4598 : cutSame index4598 :=
  cutJoin [false,false] index4598 (by rfl) (by rfl) indexEq4599 indexEq4600

private theorem indexEq4596 : cutSame index4596 :=
  cutJoin [false,false] index4596 (by rfl) (by rfl) indexEq4597 indexEq4598

private theorem indexEq4594 : cutSame index4594 :=
  cutJoin [false,false,true,false,false] index4594 (by rfl) (by rfl) indexEq4595 indexEq4596

private theorem indexEq4592 : cutSame index4592 :=
  cutJoin [false,false] index4592 (by rfl) (by rfl) indexEq4593 indexEq4594

private theorem indexEq4590 : cutSame index4590 :=
  cutJoin [false,false] index4590 (by rfl) (by rfl) indexEq4591 indexEq4592

private theorem indexEq4544 : cutSame index4544 :=
  cutJoin [false,false] index4544 (by rfl) (by rfl) indexEq4589 indexEq4590

private theorem indexEq4541 : cutSame index4541 :=
  cutJoin [false,true,false,false,true,false,false] index4541 (by rfl) (by rfl) indexEq4543 indexEq4544

private theorem indexEq4542 : cutSame index4542 := by
  decide +kernel

private theorem indexEq4540 : cutSame index4540 :=
  cutJoin [false,false] index4540 (by rfl) (by rfl) indexEq4541 indexEq4542

private theorem indexEq4537 : cutSame index4537 :=
  cutJoin [false,true,false,false,true,false,false] index4537 (by rfl) (by rfl) indexEq4539 indexEq4540

private def index4609 : Formula × Formula := cutLeft [false,false] index4538

private def index4610 : Formula × Formula := cutRight [false,false] index4538

private theorem indexEq4609 : cutSame index4609 := by
  decide +kernel

private def index4611 : Formula × Formula := cutLeft [false,false] index4610

private def index4612 : Formula × Formula := cutRight [false,false] index4610

private theorem indexEq4611 : cutSame index4611 := by
  decide +kernel

private def index4613 : Formula × Formula := cutLeft [false,false,true,false,false] index4612

private def index4614 : Formula × Formula := cutRight [false,false,true,false,false] index4612

private theorem indexEq4613 : cutSame index4613 := by
  decide +kernel

private def index4615 : Formula × Formula := cutLeft [false,false] index4614

private def index4616 : Formula × Formula := cutRight [false,false] index4614

private theorem indexEq4615 : cutSame index4615 := by
  decide +kernel

private def index4617 : Formula × Formula := cutLeft [false,false] index4616

private def index4618 : Formula × Formula := cutRight [false,false] index4616

private theorem indexEq4617 : cutSame index4617 := by
  decide +kernel

private def index4619 : Formula × Formula := cutLeft [false,false] index4618

private def index4620 : Formula × Formula := cutRight [false,false] index4618

private def index4621 : Formula × Formula := cutLeft [true] index4619

private def index4622 : Formula × Formula := cutRight [true] index4619

private theorem indexEq4621 : cutSame index4621 := by
  decide +kernel

private def index4623 : Formula × Formula := cutLeft [true] index4622

private def index4624 : Formula × Formula := cutRight [true] index4622

private theorem indexEq4623 : cutSame index4623 := by
  decide +kernel

private def index4625 : Formula × Formula := cutLeft [true] index4624

private def index4626 : Formula × Formula := cutRight [true] index4624

private theorem indexEq4625 : cutSame index4625 := by
  decide +kernel

private theorem indexEq4626 : cutSame index4626 := by
  decide +kernel

private theorem indexEq4624 : cutSame index4624 :=
  cutJoin [true] index4624 (by rfl) (by rfl) indexEq4625 indexEq4626

private theorem indexEq4622 : cutSame index4622 :=
  cutJoin [true] index4622 (by rfl) (by rfl) indexEq4623 indexEq4624

private theorem indexEq4619 : cutSame index4619 :=
  cutJoin [true] index4619 (by rfl) (by rfl) indexEq4621 indexEq4622

private theorem indexEq4620 : cutSame index4620 := by
  decide +kernel

private theorem indexEq4618 : cutSame index4618 :=
  cutJoin [false,false] index4618 (by rfl) (by rfl) indexEq4619 indexEq4620

private theorem indexEq4616 : cutSame index4616 :=
  cutJoin [false,false] index4616 (by rfl) (by rfl) indexEq4617 indexEq4618

private theorem indexEq4614 : cutSame index4614 :=
  cutJoin [false,false] index4614 (by rfl) (by rfl) indexEq4615 indexEq4616

private theorem indexEq4612 : cutSame index4612 :=
  cutJoin [false,false,true,false,false] index4612 (by rfl) (by rfl) indexEq4613 indexEq4614

private theorem indexEq4610 : cutSame index4610 :=
  cutJoin [false,false] index4610 (by rfl) (by rfl) indexEq4611 indexEq4612

private theorem indexEq4538 : cutSame index4538 :=
  cutJoin [false,false] index4538 (by rfl) (by rfl) indexEq4609 indexEq4610

private theorem indexEq4382 : cutSame index4382 :=
  cutJoin [false,false] index4382 (by rfl) (by rfl) indexEq4537 indexEq4538

private theorem indexEq4379 : cutSame index4379 :=
  cutJoin [false,true,false,false,true,false,false] index4379 (by rfl) (by rfl) indexEq4381 indexEq4382

private theorem indexEq4380 : cutSame index4380 := by
  decide +kernel

private theorem indexEq4378 : cutSame index4378 :=
  cutJoin [false,false] index4378 (by rfl) (by rfl) indexEq4379 indexEq4380

private theorem indexEq4375 : cutSame index4375 :=
  cutJoin [false,true,false,false,true,false,false] index4375 (by rfl) (by rfl) indexEq4377 indexEq4378

private theorem indexEq4376 : cutSame index4376 := by
  decide +kernel

private theorem indexEq4374 : cutSame index4374 :=
  cutJoin [false,false] index4374 (by rfl) (by rfl) indexEq4375 indexEq4376

private theorem indexEq4214 : cutSame index4214 :=
  cutJoin [false,false,true,false,false,true,false,false] index4214 (by rfl) (by rfl) indexEq4373 indexEq4374

private theorem indexEq4212 : cutSame index4212 :=
  cutJoin [false,false] index4212 (by rfl) (by rfl) indexEq4213 indexEq4214

private theorem indexEq4210 : cutSame index4210 :=
  cutJoin [false,false,true] index4210 (by rfl) (by rfl) indexEq4211 indexEq4212

private theorem indexEq4208 : cutSame index4208 :=
  cutJoin [false,false] index4208 (by rfl) (by rfl) indexEq4209 indexEq4210

private theorem indexEq4158 : cutSame index4158 :=
  cutJoin [false,false,true] index4158 (by rfl) (by rfl) indexEq4207 indexEq4208

private theorem indexEq3686 : cutSame index3686 :=
  cutJoin [false,false] index3686 (by rfl) (by rfl) indexEq4157 indexEq4158

private theorem indexEq3214 : cutSame index3214 :=
  cutJoin [false,false] index3214 (by rfl) (by rfl) indexEq3685 indexEq3686

private theorem indexEq2742 : cutSame index2742 :=
  cutJoin [false,false] index2742 (by rfl) (by rfl) indexEq3213 indexEq3214

private theorem indexEq2270 : cutSame index2270 :=
  cutJoin [false,false] index2270 (by rfl) (by rfl) indexEq2741 indexEq2742

private theorem indexEq2222 : cutSame index2222 :=
  cutJoin [false,false] index2222 (by rfl) (by rfl) indexEq2269 indexEq2270

private theorem indexEq2220 : cutSame index2220 :=
  cutJoin [false,false] index2220 (by rfl) (by rfl) indexEq2221 indexEq2222

private theorem indexEq2172 : cutSame index2172 :=
  cutJoin [false,false,true] index2172 (by rfl) (by rfl) indexEq2219 indexEq2220

private theorem indexEq2170 : cutSame index2170 :=
  cutJoin [false,false] index2170 (by rfl) (by rfl) indexEq2171 indexEq2172

private theorem indexEq2122 : cutSame index2122 :=
  cutJoin [false,false,true] index2122 (by rfl) (by rfl) indexEq2169 indexEq2170

private theorem indexEq2120 : cutSame index2120 :=
  cutJoin [false,false] index2120 (by rfl) (by rfl) indexEq2121 indexEq2122

private theorem indexEq2072 : cutSame index2072 :=
  cutJoin [false,false,true] index2072 (by rfl) (by rfl) indexEq2119 indexEq2120

private theorem indexEq2070 : cutSame index2070 :=
  cutJoin [false,false] index2070 (by rfl) (by rfl) indexEq2071 indexEq2072

private theorem indexEq2022 : cutSame index2022 :=
  cutJoin [false,true] index2022 (by rfl) (by rfl) indexEq2069 indexEq2070

private theorem indexEq2020 : cutSame index2020 :=
  cutJoin [] index2020 (by rfl) (by rfl) indexEq2021 indexEq2022

private theorem indexEq1972 : cutSame index1972 :=
  cutJoin [true] index1972 (by rfl) (by rfl) indexEq2019 indexEq2020

private theorem indexEq1970 : cutSame index1970 :=
  cutJoin [] index1970 (by rfl) (by rfl) indexEq1971 indexEq1972

private theorem indexEq1922 : cutSame index1922 :=
  cutJoin [true] index1922 (by rfl) (by rfl) indexEq1969 indexEq1970

private theorem indexEq1920 : cutSame index1920 :=
  cutJoin [] index1920 (by rfl) (by rfl) indexEq1921 indexEq1922

private theorem indexEq0830 : cutSame index0830 :=
  cutJoin [false,true] index0830 (by rfl) (by rfl) indexEq1919 indexEq1920

private theorem indexEq0208 : cutSame index0208 :=
  cutJoin [false,false] index0208 (by rfl) (by rfl) indexEq0829 indexEq0830

private theorem indexEq0205 : cutSame index0205 :=
  cutJoin [false] index0205 (by rfl) (by rfl) indexEq0207 indexEq0208

private def index4627 : Formula × Formula := cutLeft [false,false] index0206

private def index4628 : Formula × Formula := cutRight [false,false] index0206

private def index4629 : Formula × Formula := cutLeft [false,false,true,false,false,true,false,false] index4627

private def index4630 : Formula × Formula := cutRight [false,false,true,false,false,true,false,false] index4627

private def index4631 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4629

private def index4632 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4629

private theorem indexEq4631 : cutSame index4631 := by
  decide +kernel

private def index4633 : Formula × Formula := cutLeft [false,false] index4632

private def index4634 : Formula × Formula := cutRight [false,false] index4632

private theorem indexEq4633 : cutSame index4633 := by
  decide +kernel

private def index4635 : Formula × Formula := cutLeft [false,false] index4634

private def index4636 : Formula × Formula := cutRight [false,false] index4634

private theorem indexEq4635 : cutSame index4635 := by
  decide +kernel

private def index4637 : Formula × Formula := cutLeft [false,false] index4636

private def index4638 : Formula × Formula := cutRight [false,false] index4636

private theorem indexEq4637 : cutSame index4637 := by
  decide +kernel

private def index4639 : Formula × Formula := cutLeft [false,false,true,false,false] index4638

private def index4640 : Formula × Formula := cutRight [false,false,true,false,false] index4638

private theorem indexEq4639 : cutSame index4639 := by
  decide +kernel

private def index4641 : Formula × Formula := cutLeft [false,false] index4640

private def index4642 : Formula × Formula := cutRight [false,false] index4640

private theorem indexEq4641 : cutSame index4641 := by
  decide +kernel

private def index4643 : Formula × Formula := cutLeft [false,false] index4642

private def index4644 : Formula × Formula := cutRight [false,false] index4642

private theorem indexEq4643 : cutSame index4643 := by
  decide +kernel

private def index4645 : Formula × Formula := cutLeft [false,false] index4644

private def index4646 : Formula × Formula := cutRight [false,false] index4644

private def index4647 : Formula × Formula := cutLeft [true] index4645

private def index4648 : Formula × Formula := cutRight [true] index4645

private theorem indexEq4647 : cutSame index4647 := by
  decide +kernel

private def index4649 : Formula × Formula := cutLeft [true] index4648

private def index4650 : Formula × Formula := cutRight [true] index4648

private theorem indexEq4649 : cutSame index4649 := by
  decide +kernel

private def index4651 : Formula × Formula := cutLeft [true] index4650

private def index4652 : Formula × Formula := cutRight [true] index4650

private theorem indexEq4651 : cutSame index4651 := by
  decide +kernel

private def index4653 : Formula × Formula := cutLeft [true] index4652

private def index4654 : Formula × Formula := cutRight [true] index4652

private theorem indexEq4653 : cutSame index4653 := by
  decide +kernel

private def index4655 : Formula × Formula := cutLeft [false] index4654

private def index4656 : Formula × Formula := cutRight [false] index4654

private theorem indexEq4655 : cutSame index4655 := by
  decide +kernel

private def index4657 : Formula × Formula := cutLeft [false,false] index4656

private def index4658 : Formula × Formula := cutRight [false,false] index4656

private theorem indexEq4657 : cutSame index4657 := by
  decide +kernel

private def index4659 : Formula × Formula := cutLeft [false,false,true,false,false] index4658

private def index4660 : Formula × Formula := cutRight [false,false,true,false,false] index4658

private theorem indexEq4659 : cutSame index4659 := by
  decide +kernel

private def index4661 : Formula × Formula := cutLeft [false,false] index4660

private def index4662 : Formula × Formula := cutRight [false,false] index4660

private theorem indexEq4661 : cutSame index4661 := by
  decide +kernel

private def index4663 : Formula × Formula := cutLeft [false,false] index4662

private def index4664 : Formula × Formula := cutRight [false,false] index4662

private theorem indexEq4663 : cutSame index4663 := by
  decide +kernel

private def index4665 : Formula × Formula := cutLeft [false,false] index4664

private def index4666 : Formula × Formula := cutRight [false,false] index4664

private def index4667 : Formula × Formula := cutLeft [true] index4665

private def index4668 : Formula × Formula := cutRight [true] index4665

private theorem indexEq4667 : cutSame index4667 := by
  decide +kernel

private def index4669 : Formula × Formula := cutLeft [true] index4668

private def index4670 : Formula × Formula := cutRight [true] index4668

private theorem indexEq4669 : cutSame index4669 := by
  decide +kernel

private def index4671 : Formula × Formula := cutLeft [true] index4670

private def index4672 : Formula × Formula := cutRight [true] index4670

private theorem indexEq4671 : cutSame index4671 := by
  decide +kernel

private theorem indexEq4672 : cutSame index4672 := by
  decide +kernel

private theorem indexEq4670 : cutSame index4670 :=
  cutJoin [true] index4670 (by rfl) (by rfl) indexEq4671 indexEq4672

private theorem indexEq4668 : cutSame index4668 :=
  cutJoin [true] index4668 (by rfl) (by rfl) indexEq4669 indexEq4670

private theorem indexEq4665 : cutSame index4665 :=
  cutJoin [true] index4665 (by rfl) (by rfl) indexEq4667 indexEq4668

private theorem indexEq4666 : cutSame index4666 := by
  decide +kernel

private theorem indexEq4664 : cutSame index4664 :=
  cutJoin [false,false] index4664 (by rfl) (by rfl) indexEq4665 indexEq4666

private theorem indexEq4662 : cutSame index4662 :=
  cutJoin [false,false] index4662 (by rfl) (by rfl) indexEq4663 indexEq4664

private theorem indexEq4660 : cutSame index4660 :=
  cutJoin [false,false] index4660 (by rfl) (by rfl) indexEq4661 indexEq4662

private theorem indexEq4658 : cutSame index4658 :=
  cutJoin [false,false,true,false,false] index4658 (by rfl) (by rfl) indexEq4659 indexEq4660

private theorem indexEq4656 : cutSame index4656 :=
  cutJoin [false,false] index4656 (by rfl) (by rfl) indexEq4657 indexEq4658

private theorem indexEq4654 : cutSame index4654 :=
  cutJoin [false] index4654 (by rfl) (by rfl) indexEq4655 indexEq4656

private theorem indexEq4652 : cutSame index4652 :=
  cutJoin [true] index4652 (by rfl) (by rfl) indexEq4653 indexEq4654

private theorem indexEq4650 : cutSame index4650 :=
  cutJoin [true] index4650 (by rfl) (by rfl) indexEq4651 indexEq4652

private theorem indexEq4648 : cutSame index4648 :=
  cutJoin [true] index4648 (by rfl) (by rfl) indexEq4649 indexEq4650

private theorem indexEq4645 : cutSame index4645 :=
  cutJoin [true] index4645 (by rfl) (by rfl) indexEq4647 indexEq4648

private theorem indexEq4646 : cutSame index4646 := by
  decide +kernel

private theorem indexEq4644 : cutSame index4644 :=
  cutJoin [false,false] index4644 (by rfl) (by rfl) indexEq4645 indexEq4646

private theorem indexEq4642 : cutSame index4642 :=
  cutJoin [false,false] index4642 (by rfl) (by rfl) indexEq4643 indexEq4644

private theorem indexEq4640 : cutSame index4640 :=
  cutJoin [false,false] index4640 (by rfl) (by rfl) indexEq4641 indexEq4642

private theorem indexEq4638 : cutSame index4638 :=
  cutJoin [false,false,true,false,false] index4638 (by rfl) (by rfl) indexEq4639 indexEq4640

private theorem indexEq4636 : cutSame index4636 :=
  cutJoin [false,false] index4636 (by rfl) (by rfl) indexEq4637 indexEq4638

private theorem indexEq4634 : cutSame index4634 :=
  cutJoin [false,false] index4634 (by rfl) (by rfl) indexEq4635 indexEq4636

private theorem indexEq4632 : cutSame index4632 :=
  cutJoin [false,false] index4632 (by rfl) (by rfl) indexEq4633 indexEq4634

private theorem indexEq4629 : cutSame index4629 :=
  cutJoin [false,true,false,false,true,false,false] index4629 (by rfl) (by rfl) indexEq4631 indexEq4632

private def index4673 : Formula × Formula := cutLeft [false,false] index4630

private def index4674 : Formula × Formula := cutRight [false,false] index4630

private def index4675 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4673

private def index4676 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4673

private theorem indexEq4675 : cutSame index4675 := by
  decide +kernel

private def index4677 : Formula × Formula := cutLeft [false,false] index4676

private def index4678 : Formula × Formula := cutRight [false,false] index4676

private theorem indexEq4677 : cutSame index4677 := by
  decide +kernel

private def index4679 : Formula × Formula := cutLeft [false,false] index4678

private def index4680 : Formula × Formula := cutRight [false,false] index4678

private theorem indexEq4679 : cutSame index4679 := by
  decide +kernel

private def index4681 : Formula × Formula := cutLeft [false,false] index4680

private def index4682 : Formula × Formula := cutRight [false,false] index4680

private theorem indexEq4681 : cutSame index4681 := by
  decide +kernel

private def index4683 : Formula × Formula := cutLeft [false,false,true,false,false] index4682

private def index4684 : Formula × Formula := cutRight [false,false,true,false,false] index4682

private theorem indexEq4683 : cutSame index4683 := by
  decide +kernel

private def index4685 : Formula × Formula := cutLeft [false,false] index4684

private def index4686 : Formula × Formula := cutRight [false,false] index4684

private theorem indexEq4685 : cutSame index4685 := by
  decide +kernel

private def index4687 : Formula × Formula := cutLeft [false,false] index4686

private def index4688 : Formula × Formula := cutRight [false,false] index4686

private theorem indexEq4687 : cutSame index4687 := by
  decide +kernel

private def index4689 : Formula × Formula := cutLeft [false,false] index4688

private def index4690 : Formula × Formula := cutRight [false,false] index4688

private def index4691 : Formula × Formula := cutLeft [true] index4689

private def index4692 : Formula × Formula := cutRight [true] index4689

private theorem indexEq4691 : cutSame index4691 := by
  decide +kernel

private def index4693 : Formula × Formula := cutLeft [true] index4692

private def index4694 : Formula × Formula := cutRight [true] index4692

private theorem indexEq4693 : cutSame index4693 := by
  decide +kernel

private def index4695 : Formula × Formula := cutLeft [true] index4694

private def index4696 : Formula × Formula := cutRight [true] index4694

private theorem indexEq4695 : cutSame index4695 := by
  decide +kernel

private def index4697 : Formula × Formula := cutLeft [true] index4696

private def index4698 : Formula × Formula := cutRight [true] index4696

private theorem indexEq4697 : cutSame index4697 := by
  decide +kernel

private def index4699 : Formula × Formula := cutLeft [false] index4698

private def index4700 : Formula × Formula := cutRight [false] index4698

private theorem indexEq4699 : cutSame index4699 := by
  decide +kernel

private def index4701 : Formula × Formula := cutLeft [false,false] index4700

private def index4702 : Formula × Formula := cutRight [false,false] index4700

private theorem indexEq4701 : cutSame index4701 := by
  decide +kernel

private def index4703 : Formula × Formula := cutLeft [false,false,true,false,false] index4702

private def index4704 : Formula × Formula := cutRight [false,false,true,false,false] index4702

private theorem indexEq4703 : cutSame index4703 := by
  decide +kernel

private def index4705 : Formula × Formula := cutLeft [false,false] index4704

private def index4706 : Formula × Formula := cutRight [false,false] index4704

private theorem indexEq4705 : cutSame index4705 := by
  decide +kernel

private def index4707 : Formula × Formula := cutLeft [false,false] index4706

private def index4708 : Formula × Formula := cutRight [false,false] index4706

private theorem indexEq4707 : cutSame index4707 := by
  decide +kernel

private def index4709 : Formula × Formula := cutLeft [false,false] index4708

private def index4710 : Formula × Formula := cutRight [false,false] index4708

private def index4711 : Formula × Formula := cutLeft [true] index4709

private def index4712 : Formula × Formula := cutRight [true] index4709

private theorem indexEq4711 : cutSame index4711 := by
  decide +kernel

private def index4713 : Formula × Formula := cutLeft [true] index4712

private def index4714 : Formula × Formula := cutRight [true] index4712

private theorem indexEq4713 : cutSame index4713 := by
  decide +kernel

private def index4715 : Formula × Formula := cutLeft [true] index4714

private def index4716 : Formula × Formula := cutRight [true] index4714

private theorem indexEq4715 : cutSame index4715 := by
  decide +kernel

private theorem indexEq4716 : cutSame index4716 := by
  decide +kernel

private theorem indexEq4714 : cutSame index4714 :=
  cutJoin [true] index4714 (by rfl) (by rfl) indexEq4715 indexEq4716

private theorem indexEq4712 : cutSame index4712 :=
  cutJoin [true] index4712 (by rfl) (by rfl) indexEq4713 indexEq4714

private theorem indexEq4709 : cutSame index4709 :=
  cutJoin [true] index4709 (by rfl) (by rfl) indexEq4711 indexEq4712

private theorem indexEq4710 : cutSame index4710 := by
  decide +kernel

private theorem indexEq4708 : cutSame index4708 :=
  cutJoin [false,false] index4708 (by rfl) (by rfl) indexEq4709 indexEq4710

private theorem indexEq4706 : cutSame index4706 :=
  cutJoin [false,false] index4706 (by rfl) (by rfl) indexEq4707 indexEq4708

private theorem indexEq4704 : cutSame index4704 :=
  cutJoin [false,false] index4704 (by rfl) (by rfl) indexEq4705 indexEq4706

private theorem indexEq4702 : cutSame index4702 :=
  cutJoin [false,false,true,false,false] index4702 (by rfl) (by rfl) indexEq4703 indexEq4704

private theorem indexEq4700 : cutSame index4700 :=
  cutJoin [false,false] index4700 (by rfl) (by rfl) indexEq4701 indexEq4702

private theorem indexEq4698 : cutSame index4698 :=
  cutJoin [false] index4698 (by rfl) (by rfl) indexEq4699 indexEq4700

private theorem indexEq4696 : cutSame index4696 :=
  cutJoin [true] index4696 (by rfl) (by rfl) indexEq4697 indexEq4698

private theorem indexEq4694 : cutSame index4694 :=
  cutJoin [true] index4694 (by rfl) (by rfl) indexEq4695 indexEq4696

private theorem indexEq4692 : cutSame index4692 :=
  cutJoin [true] index4692 (by rfl) (by rfl) indexEq4693 indexEq4694

private theorem indexEq4689 : cutSame index4689 :=
  cutJoin [true] index4689 (by rfl) (by rfl) indexEq4691 indexEq4692

private theorem indexEq4690 : cutSame index4690 := by
  decide +kernel

private theorem indexEq4688 : cutSame index4688 :=
  cutJoin [false,false] index4688 (by rfl) (by rfl) indexEq4689 indexEq4690

private theorem indexEq4686 : cutSame index4686 :=
  cutJoin [false,false] index4686 (by rfl) (by rfl) indexEq4687 indexEq4688

private theorem indexEq4684 : cutSame index4684 :=
  cutJoin [false,false] index4684 (by rfl) (by rfl) indexEq4685 indexEq4686

private theorem indexEq4682 : cutSame index4682 :=
  cutJoin [false,false,true,false,false] index4682 (by rfl) (by rfl) indexEq4683 indexEq4684

private theorem indexEq4680 : cutSame index4680 :=
  cutJoin [false,false] index4680 (by rfl) (by rfl) indexEq4681 indexEq4682

private theorem indexEq4678 : cutSame index4678 :=
  cutJoin [false,false] index4678 (by rfl) (by rfl) indexEq4679 indexEq4680

private theorem indexEq4676 : cutSame index4676 :=
  cutJoin [false,false] index4676 (by rfl) (by rfl) indexEq4677 indexEq4678

private theorem indexEq4673 : cutSame index4673 :=
  cutJoin [false,true,false,false,true,false,false] index4673 (by rfl) (by rfl) indexEq4675 indexEq4676

private theorem indexEq4674 : cutSame index4674 := by
  decide +kernel

private theorem indexEq4630 : cutSame index4630 :=
  cutJoin [false,false] index4630 (by rfl) (by rfl) indexEq4673 indexEq4674

private theorem indexEq4627 : cutSame index4627 :=
  cutJoin [false,false,true,false,false,true,false,false] index4627 (by rfl) (by rfl) indexEq4629 indexEq4630

private def index4717 : Formula × Formula := cutLeft [false,true] index4628

private def index4718 : Formula × Formula := cutRight [false,true] index4628

private theorem indexEq4717 : cutSame index4717 := by
  decide +kernel

private def index4719 : Formula × Formula := cutLeft [] index4718

private def index4720 : Formula × Formula := cutRight [] index4718

private def index4721 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4719

private def index4722 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4719

private theorem indexEq4721 : cutSame index4721 := by
  decide +kernel

private def index4723 : Formula × Formula := cutLeft [false,false] index4722

private def index4724 : Formula × Formula := cutRight [false,false] index4722

private def index4725 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4723

private def index4726 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4723

private theorem indexEq4725 : cutSame index4725 := by
  decide +kernel

private def index4727 : Formula × Formula := cutLeft [false,false] index4726

private def index4728 : Formula × Formula := cutRight [false,false] index4726

private theorem indexEq4727 : cutSame index4727 := by
  decide +kernel

private def index4729 : Formula × Formula := cutLeft [false,false] index4728

private def index4730 : Formula × Formula := cutRight [false,false] index4728

private theorem indexEq4729 : cutSame index4729 := by
  decide +kernel

private def index4731 : Formula × Formula := cutLeft [false,false] index4730

private def index4732 : Formula × Formula := cutRight [false,false] index4730

private theorem indexEq4731 : cutSame index4731 := by
  decide +kernel

private def index4733 : Formula × Formula := cutLeft [false,false,true,false,false] index4732

private def index4734 : Formula × Formula := cutRight [false,false,true,false,false] index4732

private theorem indexEq4733 : cutSame index4733 := by
  decide +kernel

private def index4735 : Formula × Formula := cutLeft [false,false] index4734

private def index4736 : Formula × Formula := cutRight [false,false] index4734

private theorem indexEq4735 : cutSame index4735 := by
  decide +kernel

private def index4737 : Formula × Formula := cutLeft [false,false] index4736

private def index4738 : Formula × Formula := cutRight [false,false] index4736

private theorem indexEq4737 : cutSame index4737 := by
  decide +kernel

private def index4739 : Formula × Formula := cutLeft [false,false] index4738

private def index4740 : Formula × Formula := cutRight [false,false] index4738

private def index4741 : Formula × Formula := cutLeft [true] index4739

private def index4742 : Formula × Formula := cutRight [true] index4739

private theorem indexEq4741 : cutSame index4741 := by
  decide +kernel

private def index4743 : Formula × Formula := cutLeft [true] index4742

private def index4744 : Formula × Formula := cutRight [true] index4742

private theorem indexEq4743 : cutSame index4743 := by
  decide +kernel

private def index4745 : Formula × Formula := cutLeft [true] index4744

private def index4746 : Formula × Formula := cutRight [true] index4744

private theorem indexEq4745 : cutSame index4745 := by
  decide +kernel

private def index4747 : Formula × Formula := cutLeft [true] index4746

private def index4748 : Formula × Formula := cutRight [true] index4746

private theorem indexEq4747 : cutSame index4747 := by
  decide +kernel

private def index4749 : Formula × Formula := cutLeft [false] index4748

private def index4750 : Formula × Formula := cutRight [false] index4748

private theorem indexEq4749 : cutSame index4749 := by
  decide +kernel

private def index4751 : Formula × Formula := cutLeft [false,false] index4750

private def index4752 : Formula × Formula := cutRight [false,false] index4750

private theorem indexEq4751 : cutSame index4751 := by
  decide +kernel

private def index4753 : Formula × Formula := cutLeft [false,false,true,false,false] index4752

private def index4754 : Formula × Formula := cutRight [false,false,true,false,false] index4752

private theorem indexEq4753 : cutSame index4753 := by
  decide +kernel

private def index4755 : Formula × Formula := cutLeft [false,false] index4754

private def index4756 : Formula × Formula := cutRight [false,false] index4754

private theorem indexEq4755 : cutSame index4755 := by
  decide +kernel

private def index4757 : Formula × Formula := cutLeft [false,false] index4756

private def index4758 : Formula × Formula := cutRight [false,false] index4756

private theorem indexEq4757 : cutSame index4757 := by
  decide +kernel

private def index4759 : Formula × Formula := cutLeft [false,false] index4758

private def index4760 : Formula × Formula := cutRight [false,false] index4758

private def index4761 : Formula × Formula := cutLeft [true] index4759

private def index4762 : Formula × Formula := cutRight [true] index4759

private theorem indexEq4761 : cutSame index4761 := by
  decide +kernel

private def index4763 : Formula × Formula := cutLeft [true] index4762

private def index4764 : Formula × Formula := cutRight [true] index4762

private theorem indexEq4763 : cutSame index4763 := by
  decide +kernel

private def index4765 : Formula × Formula := cutLeft [true] index4764

private def index4766 : Formula × Formula := cutRight [true] index4764

private theorem indexEq4765 : cutSame index4765 := by
  decide +kernel

private theorem indexEq4766 : cutSame index4766 := by
  decide +kernel

private theorem indexEq4764 : cutSame index4764 :=
  cutJoin [true] index4764 (by rfl) (by rfl) indexEq4765 indexEq4766

private theorem indexEq4762 : cutSame index4762 :=
  cutJoin [true] index4762 (by rfl) (by rfl) indexEq4763 indexEq4764

private theorem indexEq4759 : cutSame index4759 :=
  cutJoin [true] index4759 (by rfl) (by rfl) indexEq4761 indexEq4762

private theorem indexEq4760 : cutSame index4760 := by
  decide +kernel

private theorem indexEq4758 : cutSame index4758 :=
  cutJoin [false,false] index4758 (by rfl) (by rfl) indexEq4759 indexEq4760

private theorem indexEq4756 : cutSame index4756 :=
  cutJoin [false,false] index4756 (by rfl) (by rfl) indexEq4757 indexEq4758

private theorem indexEq4754 : cutSame index4754 :=
  cutJoin [false,false] index4754 (by rfl) (by rfl) indexEq4755 indexEq4756

private theorem indexEq4752 : cutSame index4752 :=
  cutJoin [false,false,true,false,false] index4752 (by rfl) (by rfl) indexEq4753 indexEq4754

private theorem indexEq4750 : cutSame index4750 :=
  cutJoin [false,false] index4750 (by rfl) (by rfl) indexEq4751 indexEq4752

private theorem indexEq4748 : cutSame index4748 :=
  cutJoin [false] index4748 (by rfl) (by rfl) indexEq4749 indexEq4750

private theorem indexEq4746 : cutSame index4746 :=
  cutJoin [true] index4746 (by rfl) (by rfl) indexEq4747 indexEq4748

private theorem indexEq4744 : cutSame index4744 :=
  cutJoin [true] index4744 (by rfl) (by rfl) indexEq4745 indexEq4746

private theorem indexEq4742 : cutSame index4742 :=
  cutJoin [true] index4742 (by rfl) (by rfl) indexEq4743 indexEq4744

private theorem indexEq4739 : cutSame index4739 :=
  cutJoin [true] index4739 (by rfl) (by rfl) indexEq4741 indexEq4742

private theorem indexEq4740 : cutSame index4740 := by
  decide +kernel

private theorem indexEq4738 : cutSame index4738 :=
  cutJoin [false,false] index4738 (by rfl) (by rfl) indexEq4739 indexEq4740

private theorem indexEq4736 : cutSame index4736 :=
  cutJoin [false,false] index4736 (by rfl) (by rfl) indexEq4737 indexEq4738

private theorem indexEq4734 : cutSame index4734 :=
  cutJoin [false,false] index4734 (by rfl) (by rfl) indexEq4735 indexEq4736

private theorem indexEq4732 : cutSame index4732 :=
  cutJoin [false,false,true,false,false] index4732 (by rfl) (by rfl) indexEq4733 indexEq4734

private theorem indexEq4730 : cutSame index4730 :=
  cutJoin [false,false] index4730 (by rfl) (by rfl) indexEq4731 indexEq4732

private theorem indexEq4728 : cutSame index4728 :=
  cutJoin [false,false] index4728 (by rfl) (by rfl) indexEq4729 indexEq4730

private theorem indexEq4726 : cutSame index4726 :=
  cutJoin [false,false] index4726 (by rfl) (by rfl) indexEq4727 indexEq4728

private theorem indexEq4723 : cutSame index4723 :=
  cutJoin [false,true,false,false,true,false,false] index4723 (by rfl) (by rfl) indexEq4725 indexEq4726

private theorem indexEq4724 : cutSame index4724 := by
  decide +kernel

private theorem indexEq4722 : cutSame index4722 :=
  cutJoin [false,false] index4722 (by rfl) (by rfl) indexEq4723 indexEq4724

private theorem indexEq4719 : cutSame index4719 :=
  cutJoin [false,true,false,false,true,false,false] index4719 (by rfl) (by rfl) indexEq4721 indexEq4722

private def index4767 : Formula × Formula := cutLeft [] index4720

private def index4768 : Formula × Formula := cutRight [] index4720

private theorem indexEq4767 : cutSame index4767 := by
  decide +kernel

private def index4769 : Formula × Formula := cutLeft [false,false] index4768

private def index4770 : Formula × Formula := cutRight [false,false] index4768

private def index4771 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4769

private def index4772 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4769

private theorem indexEq4771 : cutSame index4771 := by
  decide +kernel

private def index4773 : Formula × Formula := cutLeft [false,false] index4772

private def index4774 : Formula × Formula := cutRight [false,false] index4772

private def index4775 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4773

private def index4776 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4773

private def index4777 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4775

private def index4778 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4775

private theorem indexEq4777 : cutSame index4777 := by
  decide +kernel

private def index4779 : Formula × Formula := cutLeft [false,false] index4778

private def index4780 : Formula × Formula := cutRight [false,false] index4778

private theorem indexEq4779 : cutSame index4779 := by
  decide +kernel

private def index4781 : Formula × Formula := cutLeft [false,false] index4780

private def index4782 : Formula × Formula := cutRight [false,false] index4780

private theorem indexEq4781 : cutSame index4781 := by
  decide +kernel

private def index4783 : Formula × Formula := cutLeft [false,false] index4782

private def index4784 : Formula × Formula := cutRight [false,false] index4782

private theorem indexEq4783 : cutSame index4783 := by
  decide +kernel

private def index4785 : Formula × Formula := cutLeft [false,false,true,false,false] index4784

private def index4786 : Formula × Formula := cutRight [false,false,true,false,false] index4784

private theorem indexEq4785 : cutSame index4785 := by
  decide +kernel

private def index4787 : Formula × Formula := cutLeft [false,false] index4786

private def index4788 : Formula × Formula := cutRight [false,false] index4786

private theorem indexEq4787 : cutSame index4787 := by
  decide +kernel

private def index4789 : Formula × Formula := cutLeft [false,false] index4788

private def index4790 : Formula × Formula := cutRight [false,false] index4788

private theorem indexEq4789 : cutSame index4789 := by
  decide +kernel

private def index4791 : Formula × Formula := cutLeft [false,false] index4790

private def index4792 : Formula × Formula := cutRight [false,false] index4790

private def index4793 : Formula × Formula := cutLeft [true] index4791

private def index4794 : Formula × Formula := cutRight [true] index4791

private theorem indexEq4793 : cutSame index4793 := by
  decide +kernel

private def index4795 : Formula × Formula := cutLeft [true] index4794

private def index4796 : Formula × Formula := cutRight [true] index4794

private theorem indexEq4795 : cutSame index4795 := by
  decide +kernel

private def index4797 : Formula × Formula := cutLeft [true] index4796

private def index4798 : Formula × Formula := cutRight [true] index4796

private theorem indexEq4797 : cutSame index4797 := by
  decide +kernel

private def index4799 : Formula × Formula := cutLeft [true] index4798

private def index4800 : Formula × Formula := cutRight [true] index4798

private theorem indexEq4799 : cutSame index4799 := by
  decide +kernel

private def index4801 : Formula × Formula := cutLeft [false] index4800

private def index4802 : Formula × Formula := cutRight [false] index4800

private theorem indexEq4801 : cutSame index4801 := by
  decide +kernel

private def index4803 : Formula × Formula := cutLeft [false,false] index4802

private def index4804 : Formula × Formula := cutRight [false,false] index4802

private theorem indexEq4803 : cutSame index4803 := by
  decide +kernel

private def index4805 : Formula × Formula := cutLeft [false,false,true,false,false] index4804

private def index4806 : Formula × Formula := cutRight [false,false,true,false,false] index4804

private theorem indexEq4805 : cutSame index4805 := by
  decide +kernel

private def index4807 : Formula × Formula := cutLeft [false,false] index4806

private def index4808 : Formula × Formula := cutRight [false,false] index4806

private theorem indexEq4807 : cutSame index4807 := by
  decide +kernel

private def index4809 : Formula × Formula := cutLeft [false,false] index4808

private def index4810 : Formula × Formula := cutRight [false,false] index4808

private theorem indexEq4809 : cutSame index4809 := by
  decide +kernel

private def index4811 : Formula × Formula := cutLeft [false,false] index4810

private def index4812 : Formula × Formula := cutRight [false,false] index4810

private def index4813 : Formula × Formula := cutLeft [true] index4811

private def index4814 : Formula × Formula := cutRight [true] index4811

private theorem indexEq4813 : cutSame index4813 := by
  decide +kernel

private def index4815 : Formula × Formula := cutLeft [true] index4814

private def index4816 : Formula × Formula := cutRight [true] index4814

private theorem indexEq4815 : cutSame index4815 := by
  decide +kernel

private def index4817 : Formula × Formula := cutLeft [true] index4816

private def index4818 : Formula × Formula := cutRight [true] index4816

private theorem indexEq4817 : cutSame index4817 := by
  decide +kernel

private theorem indexEq4818 : cutSame index4818 := by
  decide +kernel

private theorem indexEq4816 : cutSame index4816 :=
  cutJoin [true] index4816 (by rfl) (by rfl) indexEq4817 indexEq4818

private theorem indexEq4814 : cutSame index4814 :=
  cutJoin [true] index4814 (by rfl) (by rfl) indexEq4815 indexEq4816

private theorem indexEq4811 : cutSame index4811 :=
  cutJoin [true] index4811 (by rfl) (by rfl) indexEq4813 indexEq4814

private theorem indexEq4812 : cutSame index4812 := by
  decide +kernel

private theorem indexEq4810 : cutSame index4810 :=
  cutJoin [false,false] index4810 (by rfl) (by rfl) indexEq4811 indexEq4812

private theorem indexEq4808 : cutSame index4808 :=
  cutJoin [false,false] index4808 (by rfl) (by rfl) indexEq4809 indexEq4810

private theorem indexEq4806 : cutSame index4806 :=
  cutJoin [false,false] index4806 (by rfl) (by rfl) indexEq4807 indexEq4808

private theorem indexEq4804 : cutSame index4804 :=
  cutJoin [false,false,true,false,false] index4804 (by rfl) (by rfl) indexEq4805 indexEq4806

private theorem indexEq4802 : cutSame index4802 :=
  cutJoin [false,false] index4802 (by rfl) (by rfl) indexEq4803 indexEq4804

private theorem indexEq4800 : cutSame index4800 :=
  cutJoin [false] index4800 (by rfl) (by rfl) indexEq4801 indexEq4802

private theorem indexEq4798 : cutSame index4798 :=
  cutJoin [true] index4798 (by rfl) (by rfl) indexEq4799 indexEq4800

private theorem indexEq4796 : cutSame index4796 :=
  cutJoin [true] index4796 (by rfl) (by rfl) indexEq4797 indexEq4798

private theorem indexEq4794 : cutSame index4794 :=
  cutJoin [true] index4794 (by rfl) (by rfl) indexEq4795 indexEq4796

private theorem indexEq4791 : cutSame index4791 :=
  cutJoin [true] index4791 (by rfl) (by rfl) indexEq4793 indexEq4794

private theorem indexEq4792 : cutSame index4792 := by
  decide +kernel

private theorem indexEq4790 : cutSame index4790 :=
  cutJoin [false,false] index4790 (by rfl) (by rfl) indexEq4791 indexEq4792

private theorem indexEq4788 : cutSame index4788 :=
  cutJoin [false,false] index4788 (by rfl) (by rfl) indexEq4789 indexEq4790

private theorem indexEq4786 : cutSame index4786 :=
  cutJoin [false,false] index4786 (by rfl) (by rfl) indexEq4787 indexEq4788

private theorem indexEq4784 : cutSame index4784 :=
  cutJoin [false,false,true,false,false] index4784 (by rfl) (by rfl) indexEq4785 indexEq4786

private theorem indexEq4782 : cutSame index4782 :=
  cutJoin [false,false] index4782 (by rfl) (by rfl) indexEq4783 indexEq4784

private theorem indexEq4780 : cutSame index4780 :=
  cutJoin [false,false] index4780 (by rfl) (by rfl) indexEq4781 indexEq4782

private theorem indexEq4778 : cutSame index4778 :=
  cutJoin [false,false] index4778 (by rfl) (by rfl) indexEq4779 indexEq4780

private theorem indexEq4775 : cutSame index4775 :=
  cutJoin [false,true,false,false,true,false,false] index4775 (by rfl) (by rfl) indexEq4777 indexEq4778

private theorem indexEq4776 : cutSame index4776 := by
  decide +kernel

private theorem indexEq4773 : cutSame index4773 :=
  cutJoin [false,true,false,false,true,false,false] index4773 (by rfl) (by rfl) indexEq4775 indexEq4776

private theorem indexEq4774 : cutSame index4774 := by
  decide +kernel

private theorem indexEq4772 : cutSame index4772 :=
  cutJoin [false,false] index4772 (by rfl) (by rfl) indexEq4773 indexEq4774

private theorem indexEq4769 : cutSame index4769 :=
  cutJoin [false,true,false,false,true,false,false] index4769 (by rfl) (by rfl) indexEq4771 indexEq4772

private def index4819 : Formula × Formula := cutLeft [false,false,true] index4770

private def index4820 : Formula × Formula := cutRight [false,false,true] index4770

private theorem indexEq4819 : cutSame index4819 := by
  decide +kernel

private def index4821 : Formula × Formula := cutLeft [false,false] index4820

private def index4822 : Formula × Formula := cutRight [false,false] index4820

private theorem indexEq4821 : cutSame index4821 := by
  decide +kernel

private def index4823 : Formula × Formula := cutLeft [false,false,true] index4822

private def index4824 : Formula × Formula := cutRight [false,false,true] index4822

private theorem indexEq4823 : cutSame index4823 := by
  decide +kernel

private def index4825 : Formula × Formula := cutLeft [false,false] index4824

private def index4826 : Formula × Formula := cutRight [false,false] index4824

private def index4827 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4825

private def index4828 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4825

private theorem indexEq4827 : cutSame index4827 := by
  decide +kernel

private def index4829 : Formula × Formula := cutLeft [false,false] index4828

private def index4830 : Formula × Formula := cutRight [false,false] index4828

private def index4831 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4829

private def index4832 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4829

private def index4833 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4831

private def index4834 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4831

private def index4835 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4833

private def index4836 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4833

private theorem indexEq4835 : cutSame index4835 := by
  decide +kernel

private def index4837 : Formula × Formula := cutLeft [false,false] index4836

private def index4838 : Formula × Formula := cutRight [false,false] index4836

private theorem indexEq4837 : cutSame index4837 := by
  decide +kernel

private def index4839 : Formula × Formula := cutLeft [false,false] index4838

private def index4840 : Formula × Formula := cutRight [false,false] index4838

private theorem indexEq4839 : cutSame index4839 := by
  decide +kernel

private def index4841 : Formula × Formula := cutLeft [false,false] index4840

private def index4842 : Formula × Formula := cutRight [false,false] index4840

private theorem indexEq4841 : cutSame index4841 := by
  decide +kernel

private def index4843 : Formula × Formula := cutLeft [false,false,true,false,false] index4842

private def index4844 : Formula × Formula := cutRight [false,false,true,false,false] index4842

private theorem indexEq4843 : cutSame index4843 := by
  decide +kernel

private def index4845 : Formula × Formula := cutLeft [false,false] index4844

private def index4846 : Formula × Formula := cutRight [false,false] index4844

private theorem indexEq4845 : cutSame index4845 := by
  decide +kernel

private def index4847 : Formula × Formula := cutLeft [false,false] index4846

private def index4848 : Formula × Formula := cutRight [false,false] index4846

private theorem indexEq4847 : cutSame index4847 := by
  decide +kernel

private def index4849 : Formula × Formula := cutLeft [false,false] index4848

private def index4850 : Formula × Formula := cutRight [false,false] index4848

private def index4851 : Formula × Formula := cutLeft [true] index4849

private def index4852 : Formula × Formula := cutRight [true] index4849

private theorem indexEq4851 : cutSame index4851 := by
  decide +kernel

private def index4853 : Formula × Formula := cutLeft [true] index4852

private def index4854 : Formula × Formula := cutRight [true] index4852

private theorem indexEq4853 : cutSame index4853 := by
  decide +kernel

private def index4855 : Formula × Formula := cutLeft [true] index4854

private def index4856 : Formula × Formula := cutRight [true] index4854

private theorem indexEq4855 : cutSame index4855 := by
  decide +kernel

private def index4857 : Formula × Formula := cutLeft [true] index4856

private def index4858 : Formula × Formula := cutRight [true] index4856

private theorem indexEq4857 : cutSame index4857 := by
  decide +kernel

private def index4859 : Formula × Formula := cutLeft [false] index4858

private def index4860 : Formula × Formula := cutRight [false] index4858

private theorem indexEq4859 : cutSame index4859 := by
  decide +kernel

private def index4861 : Formula × Formula := cutLeft [false,false] index4860

private def index4862 : Formula × Formula := cutRight [false,false] index4860

private theorem indexEq4861 : cutSame index4861 := by
  decide +kernel

private def index4863 : Formula × Formula := cutLeft [false,false,true,false,false] index4862

private def index4864 : Formula × Formula := cutRight [false,false,true,false,false] index4862

private theorem indexEq4863 : cutSame index4863 := by
  decide +kernel

private def index4865 : Formula × Formula := cutLeft [false,false] index4864

private def index4866 : Formula × Formula := cutRight [false,false] index4864

private theorem indexEq4865 : cutSame index4865 := by
  decide +kernel

private def index4867 : Formula × Formula := cutLeft [false,false] index4866

private def index4868 : Formula × Formula := cutRight [false,false] index4866

private theorem indexEq4867 : cutSame index4867 := by
  decide +kernel

private def index4869 : Formula × Formula := cutLeft [false,false] index4868

private def index4870 : Formula × Formula := cutRight [false,false] index4868

private def index4871 : Formula × Formula := cutLeft [true] index4869

private def index4872 : Formula × Formula := cutRight [true] index4869

private theorem indexEq4871 : cutSame index4871 := by
  decide +kernel

private def index4873 : Formula × Formula := cutLeft [true] index4872

private def index4874 : Formula × Formula := cutRight [true] index4872

private theorem indexEq4873 : cutSame index4873 := by
  decide +kernel

private def index4875 : Formula × Formula := cutLeft [true] index4874

private def index4876 : Formula × Formula := cutRight [true] index4874

private theorem indexEq4875 : cutSame index4875 := by
  decide +kernel

private theorem indexEq4876 : cutSame index4876 := by
  decide +kernel

private theorem indexEq4874 : cutSame index4874 :=
  cutJoin [true] index4874 (by rfl) (by rfl) indexEq4875 indexEq4876

private theorem indexEq4872 : cutSame index4872 :=
  cutJoin [true] index4872 (by rfl) (by rfl) indexEq4873 indexEq4874

private theorem indexEq4869 : cutSame index4869 :=
  cutJoin [true] index4869 (by rfl) (by rfl) indexEq4871 indexEq4872

private theorem indexEq4870 : cutSame index4870 := by
  decide +kernel

private theorem indexEq4868 : cutSame index4868 :=
  cutJoin [false,false] index4868 (by rfl) (by rfl) indexEq4869 indexEq4870

private theorem indexEq4866 : cutSame index4866 :=
  cutJoin [false,false] index4866 (by rfl) (by rfl) indexEq4867 indexEq4868

private theorem indexEq4864 : cutSame index4864 :=
  cutJoin [false,false] index4864 (by rfl) (by rfl) indexEq4865 indexEq4866

private theorem indexEq4862 : cutSame index4862 :=
  cutJoin [false,false,true,false,false] index4862 (by rfl) (by rfl) indexEq4863 indexEq4864

private theorem indexEq4860 : cutSame index4860 :=
  cutJoin [false,false] index4860 (by rfl) (by rfl) indexEq4861 indexEq4862

private theorem indexEq4858 : cutSame index4858 :=
  cutJoin [false] index4858 (by rfl) (by rfl) indexEq4859 indexEq4860

private theorem indexEq4856 : cutSame index4856 :=
  cutJoin [true] index4856 (by rfl) (by rfl) indexEq4857 indexEq4858

private theorem indexEq4854 : cutSame index4854 :=
  cutJoin [true] index4854 (by rfl) (by rfl) indexEq4855 indexEq4856

private theorem indexEq4852 : cutSame index4852 :=
  cutJoin [true] index4852 (by rfl) (by rfl) indexEq4853 indexEq4854

private theorem indexEq4849 : cutSame index4849 :=
  cutJoin [true] index4849 (by rfl) (by rfl) indexEq4851 indexEq4852

private theorem indexEq4850 : cutSame index4850 := by
  decide +kernel

private theorem indexEq4848 : cutSame index4848 :=
  cutJoin [false,false] index4848 (by rfl) (by rfl) indexEq4849 indexEq4850

private theorem indexEq4846 : cutSame index4846 :=
  cutJoin [false,false] index4846 (by rfl) (by rfl) indexEq4847 indexEq4848

private theorem indexEq4844 : cutSame index4844 :=
  cutJoin [false,false] index4844 (by rfl) (by rfl) indexEq4845 indexEq4846

private theorem indexEq4842 : cutSame index4842 :=
  cutJoin [false,false,true,false,false] index4842 (by rfl) (by rfl) indexEq4843 indexEq4844

private theorem indexEq4840 : cutSame index4840 :=
  cutJoin [false,false] index4840 (by rfl) (by rfl) indexEq4841 indexEq4842

private theorem indexEq4838 : cutSame index4838 :=
  cutJoin [false,false] index4838 (by rfl) (by rfl) indexEq4839 indexEq4840

private theorem indexEq4836 : cutSame index4836 :=
  cutJoin [false,false] index4836 (by rfl) (by rfl) indexEq4837 indexEq4838

private theorem indexEq4833 : cutSame index4833 :=
  cutJoin [false,true,false,false,true,false,false] index4833 (by rfl) (by rfl) indexEq4835 indexEq4836

private theorem indexEq4834 : cutSame index4834 := by
  decide +kernel

private theorem indexEq4831 : cutSame index4831 :=
  cutJoin [false,true,false,false,true,false,false] index4831 (by rfl) (by rfl) indexEq4833 indexEq4834

private def index4877 : Formula × Formula := cutLeft [false,false] index4832

private def index4878 : Formula × Formula := cutRight [false,false] index4832

private def index4879 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4877

private def index4880 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4877

private theorem indexEq4879 : cutSame index4879 := by
  decide +kernel

private def index4881 : Formula × Formula := cutLeft [false,false] index4880

private def index4882 : Formula × Formula := cutRight [false,false] index4880

private def index4883 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4881

private def index4884 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4881

private def index4885 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4883

private def index4886 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4883

private theorem indexEq4885 : cutSame index4885 := by
  decide +kernel

private def index4887 : Formula × Formula := cutLeft [false,false] index4886

private def index4888 : Formula × Formula := cutRight [false,false] index4886

private theorem indexEq4887 : cutSame index4887 := by
  decide +kernel

private def index4889 : Formula × Formula := cutLeft [false,false] index4888

private def index4890 : Formula × Formula := cutRight [false,false] index4888

private theorem indexEq4889 : cutSame index4889 := by
  decide +kernel

private def index4891 : Formula × Formula := cutLeft [false,false] index4890

private def index4892 : Formula × Formula := cutRight [false,false] index4890

private theorem indexEq4891 : cutSame index4891 := by
  decide +kernel

private def index4893 : Formula × Formula := cutLeft [false,false,true,false,false] index4892

private def index4894 : Formula × Formula := cutRight [false,false,true,false,false] index4892

private theorem indexEq4893 : cutSame index4893 := by
  decide +kernel

private def index4895 : Formula × Formula := cutLeft [false,false] index4894

private def index4896 : Formula × Formula := cutRight [false,false] index4894

private theorem indexEq4895 : cutSame index4895 := by
  decide +kernel

private def index4897 : Formula × Formula := cutLeft [false,false] index4896

private def index4898 : Formula × Formula := cutRight [false,false] index4896

private theorem indexEq4897 : cutSame index4897 := by
  decide +kernel

private def index4899 : Formula × Formula := cutLeft [false,false] index4898

private def index4900 : Formula × Formula := cutRight [false,false] index4898

private def index4901 : Formula × Formula := cutLeft [true] index4899

private def index4902 : Formula × Formula := cutRight [true] index4899

private theorem indexEq4901 : cutSame index4901 := by
  decide +kernel

private def index4903 : Formula × Formula := cutLeft [true] index4902

private def index4904 : Formula × Formula := cutRight [true] index4902

private theorem indexEq4903 : cutSame index4903 := by
  decide +kernel

private def index4905 : Formula × Formula := cutLeft [true] index4904

private def index4906 : Formula × Formula := cutRight [true] index4904

private theorem indexEq4905 : cutSame index4905 := by
  decide +kernel

private def index4907 : Formula × Formula := cutLeft [true] index4906

private def index4908 : Formula × Formula := cutRight [true] index4906

private theorem indexEq4907 : cutSame index4907 := by
  decide +kernel

private def index4909 : Formula × Formula := cutLeft [false] index4908

private def index4910 : Formula × Formula := cutRight [false] index4908

private theorem indexEq4909 : cutSame index4909 := by
  decide +kernel

private def index4911 : Formula × Formula := cutLeft [false,false] index4910

private def index4912 : Formula × Formula := cutRight [false,false] index4910

private theorem indexEq4911 : cutSame index4911 := by
  decide +kernel

private def index4913 : Formula × Formula := cutLeft [false,false,true,false,false] index4912

private def index4914 : Formula × Formula := cutRight [false,false,true,false,false] index4912

private theorem indexEq4913 : cutSame index4913 := by
  decide +kernel

private def index4915 : Formula × Formula := cutLeft [false,false] index4914

private def index4916 : Formula × Formula := cutRight [false,false] index4914

private theorem indexEq4915 : cutSame index4915 := by
  decide +kernel

private def index4917 : Formula × Formula := cutLeft [false,false] index4916

private def index4918 : Formula × Formula := cutRight [false,false] index4916

private theorem indexEq4917 : cutSame index4917 := by
  decide +kernel

private def index4919 : Formula × Formula := cutLeft [false,false] index4918

private def index4920 : Formula × Formula := cutRight [false,false] index4918

private def index4921 : Formula × Formula := cutLeft [true] index4919

private def index4922 : Formula × Formula := cutRight [true] index4919

private theorem indexEq4921 : cutSame index4921 := by
  decide +kernel

private def index4923 : Formula × Formula := cutLeft [true] index4922

private def index4924 : Formula × Formula := cutRight [true] index4922

private theorem indexEq4923 : cutSame index4923 := by
  decide +kernel

private def index4925 : Formula × Formula := cutLeft [true] index4924

private def index4926 : Formula × Formula := cutRight [true] index4924

private theorem indexEq4925 : cutSame index4925 := by
  decide +kernel

private theorem indexEq4926 : cutSame index4926 := by
  decide +kernel

private theorem indexEq4924 : cutSame index4924 :=
  cutJoin [true] index4924 (by rfl) (by rfl) indexEq4925 indexEq4926

private theorem indexEq4922 : cutSame index4922 :=
  cutJoin [true] index4922 (by rfl) (by rfl) indexEq4923 indexEq4924

private theorem indexEq4919 : cutSame index4919 :=
  cutJoin [true] index4919 (by rfl) (by rfl) indexEq4921 indexEq4922

private theorem indexEq4920 : cutSame index4920 := by
  decide +kernel

private theorem indexEq4918 : cutSame index4918 :=
  cutJoin [false,false] index4918 (by rfl) (by rfl) indexEq4919 indexEq4920

private theorem indexEq4916 : cutSame index4916 :=
  cutJoin [false,false] index4916 (by rfl) (by rfl) indexEq4917 indexEq4918

private theorem indexEq4914 : cutSame index4914 :=
  cutJoin [false,false] index4914 (by rfl) (by rfl) indexEq4915 indexEq4916

private theorem indexEq4912 : cutSame index4912 :=
  cutJoin [false,false,true,false,false] index4912 (by rfl) (by rfl) indexEq4913 indexEq4914

private theorem indexEq4910 : cutSame index4910 :=
  cutJoin [false,false] index4910 (by rfl) (by rfl) indexEq4911 indexEq4912

private theorem indexEq4908 : cutSame index4908 :=
  cutJoin [false] index4908 (by rfl) (by rfl) indexEq4909 indexEq4910

private theorem indexEq4906 : cutSame index4906 :=
  cutJoin [true] index4906 (by rfl) (by rfl) indexEq4907 indexEq4908

private theorem indexEq4904 : cutSame index4904 :=
  cutJoin [true] index4904 (by rfl) (by rfl) indexEq4905 indexEq4906

private theorem indexEq4902 : cutSame index4902 :=
  cutJoin [true] index4902 (by rfl) (by rfl) indexEq4903 indexEq4904

private theorem indexEq4899 : cutSame index4899 :=
  cutJoin [true] index4899 (by rfl) (by rfl) indexEq4901 indexEq4902

private theorem indexEq4900 : cutSame index4900 := by
  decide +kernel

private theorem indexEq4898 : cutSame index4898 :=
  cutJoin [false,false] index4898 (by rfl) (by rfl) indexEq4899 indexEq4900

private theorem indexEq4896 : cutSame index4896 :=
  cutJoin [false,false] index4896 (by rfl) (by rfl) indexEq4897 indexEq4898

private theorem indexEq4894 : cutSame index4894 :=
  cutJoin [false,false] index4894 (by rfl) (by rfl) indexEq4895 indexEq4896

private theorem indexEq4892 : cutSame index4892 :=
  cutJoin [false,false,true,false,false] index4892 (by rfl) (by rfl) indexEq4893 indexEq4894

private theorem indexEq4890 : cutSame index4890 :=
  cutJoin [false,false] index4890 (by rfl) (by rfl) indexEq4891 indexEq4892

private theorem indexEq4888 : cutSame index4888 :=
  cutJoin [false,false] index4888 (by rfl) (by rfl) indexEq4889 indexEq4890

private theorem indexEq4886 : cutSame index4886 :=
  cutJoin [false,false] index4886 (by rfl) (by rfl) indexEq4887 indexEq4888

private theorem indexEq4883 : cutSame index4883 :=
  cutJoin [false,true,false,false,true,false,false] index4883 (by rfl) (by rfl) indexEq4885 indexEq4886

private def index4927 : Formula × Formula := cutLeft [false,false] index4884

private def index4928 : Formula × Formula := cutRight [false,false] index4884

private theorem indexEq4927 : cutSame index4927 := by
  decide +kernel

private def index4929 : Formula × Formula := cutLeft [false,false] index4928

private def index4930 : Formula × Formula := cutRight [false,false] index4928

private theorem indexEq4929 : cutSame index4929 := by
  decide +kernel

private def index4931 : Formula × Formula := cutLeft [false,false] index4930

private def index4932 : Formula × Formula := cutRight [false,false] index4930

private theorem indexEq4931 : cutSame index4931 := by
  decide +kernel

private def index4933 : Formula × Formula := cutLeft [false,false,true,false,false] index4932

private def index4934 : Formula × Formula := cutRight [false,false,true,false,false] index4932

private theorem indexEq4933 : cutSame index4933 := by
  decide +kernel

private def index4935 : Formula × Formula := cutLeft [false,false] index4934

private def index4936 : Formula × Formula := cutRight [false,false] index4934

private theorem indexEq4935 : cutSame index4935 := by
  decide +kernel

private def index4937 : Formula × Formula := cutLeft [false,false] index4936

private def index4938 : Formula × Formula := cutRight [false,false] index4936

private theorem indexEq4937 : cutSame index4937 := by
  decide +kernel

private def index4939 : Formula × Formula := cutLeft [false,false] index4938

private def index4940 : Formula × Formula := cutRight [false,false] index4938

private def index4941 : Formula × Formula := cutLeft [true] index4939

private def index4942 : Formula × Formula := cutRight [true] index4939

private theorem indexEq4941 : cutSame index4941 := by
  decide +kernel

private def index4943 : Formula × Formula := cutLeft [true] index4942

private def index4944 : Formula × Formula := cutRight [true] index4942

private theorem indexEq4943 : cutSame index4943 := by
  decide +kernel

private def index4945 : Formula × Formula := cutLeft [true] index4944

private def index4946 : Formula × Formula := cutRight [true] index4944

private theorem indexEq4945 : cutSame index4945 := by
  decide +kernel

private theorem indexEq4946 : cutSame index4946 := by
  decide +kernel

private theorem indexEq4944 : cutSame index4944 :=
  cutJoin [true] index4944 (by rfl) (by rfl) indexEq4945 indexEq4946

private theorem indexEq4942 : cutSame index4942 :=
  cutJoin [true] index4942 (by rfl) (by rfl) indexEq4943 indexEq4944

private theorem indexEq4939 : cutSame index4939 :=
  cutJoin [true] index4939 (by rfl) (by rfl) indexEq4941 indexEq4942

private theorem indexEq4940 : cutSame index4940 := by
  decide +kernel

private theorem indexEq4938 : cutSame index4938 :=
  cutJoin [false,false] index4938 (by rfl) (by rfl) indexEq4939 indexEq4940

private theorem indexEq4936 : cutSame index4936 :=
  cutJoin [false,false] index4936 (by rfl) (by rfl) indexEq4937 indexEq4938

private theorem indexEq4934 : cutSame index4934 :=
  cutJoin [false,false] index4934 (by rfl) (by rfl) indexEq4935 indexEq4936

private theorem indexEq4932 : cutSame index4932 :=
  cutJoin [false,false,true,false,false] index4932 (by rfl) (by rfl) indexEq4933 indexEq4934

private theorem indexEq4930 : cutSame index4930 :=
  cutJoin [false,false] index4930 (by rfl) (by rfl) indexEq4931 indexEq4932

private theorem indexEq4928 : cutSame index4928 :=
  cutJoin [false,false] index4928 (by rfl) (by rfl) indexEq4929 indexEq4930

private theorem indexEq4884 : cutSame index4884 :=
  cutJoin [false,false] index4884 (by rfl) (by rfl) indexEq4927 indexEq4928

private theorem indexEq4881 : cutSame index4881 :=
  cutJoin [false,true,false,false,true,false,false] index4881 (by rfl) (by rfl) indexEq4883 indexEq4884

private theorem indexEq4882 : cutSame index4882 := by
  decide +kernel

private theorem indexEq4880 : cutSame index4880 :=
  cutJoin [false,false] index4880 (by rfl) (by rfl) indexEq4881 indexEq4882

private theorem indexEq4877 : cutSame index4877 :=
  cutJoin [false,true,false,false,true,false,false] index4877 (by rfl) (by rfl) indexEq4879 indexEq4880

private def index4947 : Formula × Formula := cutLeft [false,false] index4878

private def index4948 : Formula × Formula := cutRight [false,false] index4878

private theorem indexEq4947 : cutSame index4947 := by
  decide +kernel

private def index4949 : Formula × Formula := cutLeft [false,false] index4948

private def index4950 : Formula × Formula := cutRight [false,false] index4948

private theorem indexEq4949 : cutSame index4949 := by
  decide +kernel

private def index4951 : Formula × Formula := cutLeft [false,false,true,false,false] index4950

private def index4952 : Formula × Formula := cutRight [false,false,true,false,false] index4950

private theorem indexEq4951 : cutSame index4951 := by
  decide +kernel

private def index4953 : Formula × Formula := cutLeft [false,false] index4952

private def index4954 : Formula × Formula := cutRight [false,false] index4952

private theorem indexEq4953 : cutSame index4953 := by
  decide +kernel

private def index4955 : Formula × Formula := cutLeft [false,false] index4954

private def index4956 : Formula × Formula := cutRight [false,false] index4954

private theorem indexEq4955 : cutSame index4955 := by
  decide +kernel

private def index4957 : Formula × Formula := cutLeft [false,false] index4956

private def index4958 : Formula × Formula := cutRight [false,false] index4956

private def index4959 : Formula × Formula := cutLeft [true] index4957

private def index4960 : Formula × Formula := cutRight [true] index4957

private theorem indexEq4959 : cutSame index4959 := by
  decide +kernel

private def index4961 : Formula × Formula := cutLeft [true] index4960

private def index4962 : Formula × Formula := cutRight [true] index4960

private theorem indexEq4961 : cutSame index4961 := by
  decide +kernel

private def index4963 : Formula × Formula := cutLeft [true] index4962

private def index4964 : Formula × Formula := cutRight [true] index4962

private theorem indexEq4963 : cutSame index4963 := by
  decide +kernel

private def index4965 : Formula × Formula := cutLeft [true] index4964

private def index4966 : Formula × Formula := cutRight [true] index4964

private theorem indexEq4965 : cutSame index4965 := by
  decide +kernel

private def index4967 : Formula × Formula := cutLeft [false] index4966

private def index4968 : Formula × Formula := cutRight [false] index4966

private theorem indexEq4967 : cutSame index4967 := by
  decide +kernel

private def index4969 : Formula × Formula := cutLeft [false,false] index4968

private def index4970 : Formula × Formula := cutRight [false,false] index4968

private theorem indexEq4969 : cutSame index4969 := by
  decide +kernel

private def index4971 : Formula × Formula := cutLeft [false,false,true,false,false] index4970

private def index4972 : Formula × Formula := cutRight [false,false,true,false,false] index4970

private theorem indexEq4971 : cutSame index4971 := by
  decide +kernel

private def index4973 : Formula × Formula := cutLeft [false,false] index4972

private def index4974 : Formula × Formula := cutRight [false,false] index4972

private theorem indexEq4973 : cutSame index4973 := by
  decide +kernel

private def index4975 : Formula × Formula := cutLeft [false,false] index4974

private def index4976 : Formula × Formula := cutRight [false,false] index4974

private theorem indexEq4975 : cutSame index4975 := by
  decide +kernel

private def index4977 : Formula × Formula := cutLeft [false,false] index4976

private def index4978 : Formula × Formula := cutRight [false,false] index4976

private def index4979 : Formula × Formula := cutLeft [true] index4977

private def index4980 : Formula × Formula := cutRight [true] index4977

private theorem indexEq4979 : cutSame index4979 := by
  decide +kernel

private def index4981 : Formula × Formula := cutLeft [true] index4980

private def index4982 : Formula × Formula := cutRight [true] index4980

private theorem indexEq4981 : cutSame index4981 := by
  decide +kernel

private def index4983 : Formula × Formula := cutLeft [true] index4982

private def index4984 : Formula × Formula := cutRight [true] index4982

private theorem indexEq4983 : cutSame index4983 := by
  decide +kernel

private theorem indexEq4984 : cutSame index4984 := by
  decide +kernel

private theorem indexEq4982 : cutSame index4982 :=
  cutJoin [true] index4982 (by rfl) (by rfl) indexEq4983 indexEq4984

private theorem indexEq4980 : cutSame index4980 :=
  cutJoin [true] index4980 (by rfl) (by rfl) indexEq4981 indexEq4982

private theorem indexEq4977 : cutSame index4977 :=
  cutJoin [true] index4977 (by rfl) (by rfl) indexEq4979 indexEq4980

private theorem indexEq4978 : cutSame index4978 := by
  decide +kernel

private theorem indexEq4976 : cutSame index4976 :=
  cutJoin [false,false] index4976 (by rfl) (by rfl) indexEq4977 indexEq4978

private theorem indexEq4974 : cutSame index4974 :=
  cutJoin [false,false] index4974 (by rfl) (by rfl) indexEq4975 indexEq4976

private theorem indexEq4972 : cutSame index4972 :=
  cutJoin [false,false] index4972 (by rfl) (by rfl) indexEq4973 indexEq4974

private theorem indexEq4970 : cutSame index4970 :=
  cutJoin [false,false,true,false,false] index4970 (by rfl) (by rfl) indexEq4971 indexEq4972

private theorem indexEq4968 : cutSame index4968 :=
  cutJoin [false,false] index4968 (by rfl) (by rfl) indexEq4969 indexEq4970

private theorem indexEq4966 : cutSame index4966 :=
  cutJoin [false] index4966 (by rfl) (by rfl) indexEq4967 indexEq4968

private theorem indexEq4964 : cutSame index4964 :=
  cutJoin [true] index4964 (by rfl) (by rfl) indexEq4965 indexEq4966

private theorem indexEq4962 : cutSame index4962 :=
  cutJoin [true] index4962 (by rfl) (by rfl) indexEq4963 indexEq4964

private theorem indexEq4960 : cutSame index4960 :=
  cutJoin [true] index4960 (by rfl) (by rfl) indexEq4961 indexEq4962

private theorem indexEq4957 : cutSame index4957 :=
  cutJoin [true] index4957 (by rfl) (by rfl) indexEq4959 indexEq4960

private theorem indexEq4958 : cutSame index4958 := by
  decide +kernel

private theorem indexEq4956 : cutSame index4956 :=
  cutJoin [false,false] index4956 (by rfl) (by rfl) indexEq4957 indexEq4958

private theorem indexEq4954 : cutSame index4954 :=
  cutJoin [false,false] index4954 (by rfl) (by rfl) indexEq4955 indexEq4956

private theorem indexEq4952 : cutSame index4952 :=
  cutJoin [false,false] index4952 (by rfl) (by rfl) indexEq4953 indexEq4954

private theorem indexEq4950 : cutSame index4950 :=
  cutJoin [false,false,true,false,false] index4950 (by rfl) (by rfl) indexEq4951 indexEq4952

private theorem indexEq4948 : cutSame index4948 :=
  cutJoin [false,false] index4948 (by rfl) (by rfl) indexEq4949 indexEq4950

private theorem indexEq4878 : cutSame index4878 :=
  cutJoin [false,false] index4878 (by rfl) (by rfl) indexEq4947 indexEq4948

private theorem indexEq4832 : cutSame index4832 :=
  cutJoin [false,false] index4832 (by rfl) (by rfl) indexEq4877 indexEq4878

private theorem indexEq4829 : cutSame index4829 :=
  cutJoin [false,true,false,false,true,false,false] index4829 (by rfl) (by rfl) indexEq4831 indexEq4832

private theorem indexEq4830 : cutSame index4830 := by
  decide +kernel

private theorem indexEq4828 : cutSame index4828 :=
  cutJoin [false,false] index4828 (by rfl) (by rfl) indexEq4829 indexEq4830

private theorem indexEq4825 : cutSame index4825 :=
  cutJoin [false,true,false,false,true,false,false] index4825 (by rfl) (by rfl) indexEq4827 indexEq4828

private def index4985 : Formula × Formula := cutLeft [false,false,true,false,false,true,false,false] index4826

private def index4986 : Formula × Formula := cutRight [false,false,true,false,false,true,false,false] index4826

private theorem indexEq4985 : cutSame index4985 := by
  decide +kernel

private def index4987 : Formula × Formula := cutLeft [false,false] index4986

private def index4988 : Formula × Formula := cutRight [false,false] index4986

private def index4989 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4987

private def index4990 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4987

private theorem indexEq4989 : cutSame index4989 := by
  decide +kernel

private def index4991 : Formula × Formula := cutLeft [false,false] index4990

private def index4992 : Formula × Formula := cutRight [false,false] index4990

private def index4993 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4991

private def index4994 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4991

private def index4995 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4993

private def index4996 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4993

private def index4997 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4995

private def index4998 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4995

private def index4999 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index4997

private def index5000 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index4997

private theorem indexEq4999 : cutSame index4999 := by
  decide +kernel

private def index5001 : Formula × Formula := cutLeft [false,false] index5000

private def index5002 : Formula × Formula := cutRight [false,false] index5000

private theorem indexEq5001 : cutSame index5001 := by
  decide +kernel

private def index5003 : Formula × Formula := cutLeft [false,false] index5002

private def index5004 : Formula × Formula := cutRight [false,false] index5002

private theorem indexEq5003 : cutSame index5003 := by
  decide +kernel

private def index5005 : Formula × Formula := cutLeft [false,false] index5004

private def index5006 : Formula × Formula := cutRight [false,false] index5004

private theorem indexEq5005 : cutSame index5005 := by
  decide +kernel

private def index5007 : Formula × Formula := cutLeft [false,false,true,false,false] index5006

private def index5008 : Formula × Formula := cutRight [false,false,true,false,false] index5006

private theorem indexEq5007 : cutSame index5007 := by
  decide +kernel

private def index5009 : Formula × Formula := cutLeft [false,false] index5008

private def index5010 : Formula × Formula := cutRight [false,false] index5008

private theorem indexEq5009 : cutSame index5009 := by
  decide +kernel

private def index5011 : Formula × Formula := cutLeft [false,false] index5010

private def index5012 : Formula × Formula := cutRight [false,false] index5010

private theorem indexEq5011 : cutSame index5011 := by
  decide +kernel

private def index5013 : Formula × Formula := cutLeft [false,false] index5012

private def index5014 : Formula × Formula := cutRight [false,false] index5012

private def index5015 : Formula × Formula := cutLeft [true] index5013

private def index5016 : Formula × Formula := cutRight [true] index5013

private theorem indexEq5015 : cutSame index5015 := by
  decide +kernel

private def index5017 : Formula × Formula := cutLeft [true] index5016

private def index5018 : Formula × Formula := cutRight [true] index5016

private theorem indexEq5017 : cutSame index5017 := by
  decide +kernel

private def index5019 : Formula × Formula := cutLeft [true] index5018

private def index5020 : Formula × Formula := cutRight [true] index5018

private theorem indexEq5019 : cutSame index5019 := by
  decide +kernel

private def index5021 : Formula × Formula := cutLeft [true] index5020

private def index5022 : Formula × Formula := cutRight [true] index5020

private theorem indexEq5021 : cutSame index5021 := by
  decide +kernel

private def index5023 : Formula × Formula := cutLeft [false] index5022

private def index5024 : Formula × Formula := cutRight [false] index5022

private theorem indexEq5023 : cutSame index5023 := by
  decide +kernel

private def index5025 : Formula × Formula := cutLeft [false,false] index5024

private def index5026 : Formula × Formula := cutRight [false,false] index5024

private theorem indexEq5025 : cutSame index5025 := by
  decide +kernel

private def index5027 : Formula × Formula := cutLeft [false,false,true,false,false] index5026

private def index5028 : Formula × Formula := cutRight [false,false,true,false,false] index5026

private theorem indexEq5027 : cutSame index5027 := by
  decide +kernel

private def index5029 : Formula × Formula := cutLeft [false,false] index5028

private def index5030 : Formula × Formula := cutRight [false,false] index5028

private theorem indexEq5029 : cutSame index5029 := by
  decide +kernel

private def index5031 : Formula × Formula := cutLeft [false,false] index5030

private def index5032 : Formula × Formula := cutRight [false,false] index5030

private theorem indexEq5031 : cutSame index5031 := by
  decide +kernel

private def index5033 : Formula × Formula := cutLeft [false,false] index5032

private def index5034 : Formula × Formula := cutRight [false,false] index5032

private def index5035 : Formula × Formula := cutLeft [true] index5033

private def index5036 : Formula × Formula := cutRight [true] index5033

private theorem indexEq5035 : cutSame index5035 := by
  decide +kernel

private def index5037 : Formula × Formula := cutLeft [true] index5036

private def index5038 : Formula × Formula := cutRight [true] index5036

private theorem indexEq5037 : cutSame index5037 := by
  decide +kernel

private def index5039 : Formula × Formula := cutLeft [true] index5038

private def index5040 : Formula × Formula := cutRight [true] index5038

private theorem indexEq5039 : cutSame index5039 := by
  decide +kernel

private theorem indexEq5040 : cutSame index5040 := by
  decide +kernel

private theorem indexEq5038 : cutSame index5038 :=
  cutJoin [true] index5038 (by rfl) (by rfl) indexEq5039 indexEq5040

private theorem indexEq5036 : cutSame index5036 :=
  cutJoin [true] index5036 (by rfl) (by rfl) indexEq5037 indexEq5038

private theorem indexEq5033 : cutSame index5033 :=
  cutJoin [true] index5033 (by rfl) (by rfl) indexEq5035 indexEq5036

private theorem indexEq5034 : cutSame index5034 := by
  decide +kernel

private theorem indexEq5032 : cutSame index5032 :=
  cutJoin [false,false] index5032 (by rfl) (by rfl) indexEq5033 indexEq5034

private theorem indexEq5030 : cutSame index5030 :=
  cutJoin [false,false] index5030 (by rfl) (by rfl) indexEq5031 indexEq5032

private theorem indexEq5028 : cutSame index5028 :=
  cutJoin [false,false] index5028 (by rfl) (by rfl) indexEq5029 indexEq5030

private theorem indexEq5026 : cutSame index5026 :=
  cutJoin [false,false,true,false,false] index5026 (by rfl) (by rfl) indexEq5027 indexEq5028

private theorem indexEq5024 : cutSame index5024 :=
  cutJoin [false,false] index5024 (by rfl) (by rfl) indexEq5025 indexEq5026

private theorem indexEq5022 : cutSame index5022 :=
  cutJoin [false] index5022 (by rfl) (by rfl) indexEq5023 indexEq5024

private theorem indexEq5020 : cutSame index5020 :=
  cutJoin [true] index5020 (by rfl) (by rfl) indexEq5021 indexEq5022

private theorem indexEq5018 : cutSame index5018 :=
  cutJoin [true] index5018 (by rfl) (by rfl) indexEq5019 indexEq5020

private theorem indexEq5016 : cutSame index5016 :=
  cutJoin [true] index5016 (by rfl) (by rfl) indexEq5017 indexEq5018

private theorem indexEq5013 : cutSame index5013 :=
  cutJoin [true] index5013 (by rfl) (by rfl) indexEq5015 indexEq5016

private theorem indexEq5014 : cutSame index5014 := by
  decide +kernel

private theorem indexEq5012 : cutSame index5012 :=
  cutJoin [false,false] index5012 (by rfl) (by rfl) indexEq5013 indexEq5014

private theorem indexEq5010 : cutSame index5010 :=
  cutJoin [false,false] index5010 (by rfl) (by rfl) indexEq5011 indexEq5012

private theorem indexEq5008 : cutSame index5008 :=
  cutJoin [false,false] index5008 (by rfl) (by rfl) indexEq5009 indexEq5010

private theorem indexEq5006 : cutSame index5006 :=
  cutJoin [false,false,true,false,false] index5006 (by rfl) (by rfl) indexEq5007 indexEq5008

private theorem indexEq5004 : cutSame index5004 :=
  cutJoin [false,false] index5004 (by rfl) (by rfl) indexEq5005 indexEq5006

private theorem indexEq5002 : cutSame index5002 :=
  cutJoin [false,false] index5002 (by rfl) (by rfl) indexEq5003 indexEq5004

private theorem indexEq5000 : cutSame index5000 :=
  cutJoin [false,false] index5000 (by rfl) (by rfl) indexEq5001 indexEq5002

private theorem indexEq4997 : cutSame index4997 :=
  cutJoin [false,true,false,false,true,false,false] index4997 (by rfl) (by rfl) indexEq4999 indexEq5000

private theorem indexEq4998 : cutSame index4998 := by
  decide +kernel

private theorem indexEq4995 : cutSame index4995 :=
  cutJoin [false,true,false,false,true,false,false] index4995 (by rfl) (by rfl) indexEq4997 indexEq4998

private def index5041 : Formula × Formula := cutLeft [false,false] index4996

private def index5042 : Formula × Formula := cutRight [false,false] index4996

private def index5043 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index5041

private def index5044 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index5041

private theorem indexEq5043 : cutSame index5043 := by
  decide +kernel

private def index5045 : Formula × Formula := cutLeft [false,false] index5044

private def index5046 : Formula × Formula := cutRight [false,false] index5044

private def index5047 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index5045

private def index5048 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index5045

private def index5049 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index5047

private def index5050 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index5047

private theorem indexEq5049 : cutSame index5049 := by
  decide +kernel

private def index5051 : Formula × Formula := cutLeft [false,false] index5050

private def index5052 : Formula × Formula := cutRight [false,false] index5050

private theorem indexEq5051 : cutSame index5051 := by
  decide +kernel

private def index5053 : Formula × Formula := cutLeft [false,false] index5052

private def index5054 : Formula × Formula := cutRight [false,false] index5052

private theorem indexEq5053 : cutSame index5053 := by
  decide +kernel

private def index5055 : Formula × Formula := cutLeft [false,false] index5054

private def index5056 : Formula × Formula := cutRight [false,false] index5054

private theorem indexEq5055 : cutSame index5055 := by
  decide +kernel

private def index5057 : Formula × Formula := cutLeft [false,false,true,false,false] index5056

private def index5058 : Formula × Formula := cutRight [false,false,true,false,false] index5056

private theorem indexEq5057 : cutSame index5057 := by
  decide +kernel

private def index5059 : Formula × Formula := cutLeft [false,false] index5058

private def index5060 : Formula × Formula := cutRight [false,false] index5058

private theorem indexEq5059 : cutSame index5059 := by
  decide +kernel

private def index5061 : Formula × Formula := cutLeft [false,false] index5060

private def index5062 : Formula × Formula := cutRight [false,false] index5060

private theorem indexEq5061 : cutSame index5061 := by
  decide +kernel

private def index5063 : Formula × Formula := cutLeft [false,false] index5062

private def index5064 : Formula × Formula := cutRight [false,false] index5062

private def index5065 : Formula × Formula := cutLeft [true] index5063

private def index5066 : Formula × Formula := cutRight [true] index5063

private theorem indexEq5065 : cutSame index5065 := by
  decide +kernel

private def index5067 : Formula × Formula := cutLeft [true] index5066

private def index5068 : Formula × Formula := cutRight [true] index5066

private theorem indexEq5067 : cutSame index5067 := by
  decide +kernel

private def index5069 : Formula × Formula := cutLeft [true] index5068

private def index5070 : Formula × Formula := cutRight [true] index5068

private theorem indexEq5069 : cutSame index5069 := by
  decide +kernel

private def index5071 : Formula × Formula := cutLeft [true] index5070

private def index5072 : Formula × Formula := cutRight [true] index5070

private theorem indexEq5071 : cutSame index5071 := by
  decide +kernel

private def index5073 : Formula × Formula := cutLeft [false] index5072

private def index5074 : Formula × Formula := cutRight [false] index5072

private theorem indexEq5073 : cutSame index5073 := by
  decide +kernel

private def index5075 : Formula × Formula := cutLeft [false,false] index5074

private def index5076 : Formula × Formula := cutRight [false,false] index5074

private theorem indexEq5075 : cutSame index5075 := by
  decide +kernel

private def index5077 : Formula × Formula := cutLeft [false,false,true,false,false] index5076

private def index5078 : Formula × Formula := cutRight [false,false,true,false,false] index5076

private theorem indexEq5077 : cutSame index5077 := by
  decide +kernel

private def index5079 : Formula × Formula := cutLeft [false,false] index5078

private def index5080 : Formula × Formula := cutRight [false,false] index5078

private theorem indexEq5079 : cutSame index5079 := by
  decide +kernel

private def index5081 : Formula × Formula := cutLeft [false,false] index5080

private def index5082 : Formula × Formula := cutRight [false,false] index5080

private theorem indexEq5081 : cutSame index5081 := by
  decide +kernel

private def index5083 : Formula × Formula := cutLeft [false,false] index5082

private def index5084 : Formula × Formula := cutRight [false,false] index5082

private def index5085 : Formula × Formula := cutLeft [true] index5083

private def index5086 : Formula × Formula := cutRight [true] index5083

private theorem indexEq5085 : cutSame index5085 := by
  decide +kernel

private def index5087 : Formula × Formula := cutLeft [true] index5086

private def index5088 : Formula × Formula := cutRight [true] index5086

private theorem indexEq5087 : cutSame index5087 := by
  decide +kernel

private def index5089 : Formula × Formula := cutLeft [true] index5088

private def index5090 : Formula × Formula := cutRight [true] index5088

private theorem indexEq5089 : cutSame index5089 := by
  decide +kernel

private theorem indexEq5090 : cutSame index5090 := by
  decide +kernel

private theorem indexEq5088 : cutSame index5088 :=
  cutJoin [true] index5088 (by rfl) (by rfl) indexEq5089 indexEq5090

private theorem indexEq5086 : cutSame index5086 :=
  cutJoin [true] index5086 (by rfl) (by rfl) indexEq5087 indexEq5088

private theorem indexEq5083 : cutSame index5083 :=
  cutJoin [true] index5083 (by rfl) (by rfl) indexEq5085 indexEq5086

private theorem indexEq5084 : cutSame index5084 := by
  decide +kernel

private theorem indexEq5082 : cutSame index5082 :=
  cutJoin [false,false] index5082 (by rfl) (by rfl) indexEq5083 indexEq5084

private theorem indexEq5080 : cutSame index5080 :=
  cutJoin [false,false] index5080 (by rfl) (by rfl) indexEq5081 indexEq5082

private theorem indexEq5078 : cutSame index5078 :=
  cutJoin [false,false] index5078 (by rfl) (by rfl) indexEq5079 indexEq5080

private theorem indexEq5076 : cutSame index5076 :=
  cutJoin [false,false,true,false,false] index5076 (by rfl) (by rfl) indexEq5077 indexEq5078

private theorem indexEq5074 : cutSame index5074 :=
  cutJoin [false,false] index5074 (by rfl) (by rfl) indexEq5075 indexEq5076

private theorem indexEq5072 : cutSame index5072 :=
  cutJoin [false] index5072 (by rfl) (by rfl) indexEq5073 indexEq5074

private theorem indexEq5070 : cutSame index5070 :=
  cutJoin [true] index5070 (by rfl) (by rfl) indexEq5071 indexEq5072

private theorem indexEq5068 : cutSame index5068 :=
  cutJoin [true] index5068 (by rfl) (by rfl) indexEq5069 indexEq5070

private theorem indexEq5066 : cutSame index5066 :=
  cutJoin [true] index5066 (by rfl) (by rfl) indexEq5067 indexEq5068

private theorem indexEq5063 : cutSame index5063 :=
  cutJoin [true] index5063 (by rfl) (by rfl) indexEq5065 indexEq5066

private theorem indexEq5064 : cutSame index5064 := by
  decide +kernel

private theorem indexEq5062 : cutSame index5062 :=
  cutJoin [false,false] index5062 (by rfl) (by rfl) indexEq5063 indexEq5064

private theorem indexEq5060 : cutSame index5060 :=
  cutJoin [false,false] index5060 (by rfl) (by rfl) indexEq5061 indexEq5062

private theorem indexEq5058 : cutSame index5058 :=
  cutJoin [false,false] index5058 (by rfl) (by rfl) indexEq5059 indexEq5060

private theorem indexEq5056 : cutSame index5056 :=
  cutJoin [false,false,true,false,false] index5056 (by rfl) (by rfl) indexEq5057 indexEq5058

private theorem indexEq5054 : cutSame index5054 :=
  cutJoin [false,false] index5054 (by rfl) (by rfl) indexEq5055 indexEq5056

private theorem indexEq5052 : cutSame index5052 :=
  cutJoin [false,false] index5052 (by rfl) (by rfl) indexEq5053 indexEq5054

private theorem indexEq5050 : cutSame index5050 :=
  cutJoin [false,false] index5050 (by rfl) (by rfl) indexEq5051 indexEq5052

private theorem indexEq5047 : cutSame index5047 :=
  cutJoin [false,true,false,false,true,false,false] index5047 (by rfl) (by rfl) indexEq5049 indexEq5050

private def index5091 : Formula × Formula := cutLeft [false,false] index5048

private def index5092 : Formula × Formula := cutRight [false,false] index5048

private theorem indexEq5091 : cutSame index5091 := by
  decide +kernel

private def index5093 : Formula × Formula := cutLeft [false,false] index5092

private def index5094 : Formula × Formula := cutRight [false,false] index5092

private theorem indexEq5093 : cutSame index5093 := by
  decide +kernel

private def index5095 : Formula × Formula := cutLeft [false,false] index5094

private def index5096 : Formula × Formula := cutRight [false,false] index5094

private theorem indexEq5095 : cutSame index5095 := by
  decide +kernel

private def index5097 : Formula × Formula := cutLeft [false,false,true,false,false] index5096

private def index5098 : Formula × Formula := cutRight [false,false,true,false,false] index5096

private theorem indexEq5097 : cutSame index5097 := by
  decide +kernel

private def index5099 : Formula × Formula := cutLeft [false,false] index5098

private def index5100 : Formula × Formula := cutRight [false,false] index5098

private theorem indexEq5099 : cutSame index5099 := by
  decide +kernel

private def index5101 : Formula × Formula := cutLeft [false,false] index5100

private def index5102 : Formula × Formula := cutRight [false,false] index5100

private theorem indexEq5101 : cutSame index5101 := by
  decide +kernel

private def index5103 : Formula × Formula := cutLeft [false,false] index5102

private def index5104 : Formula × Formula := cutRight [false,false] index5102

private def index5105 : Formula × Formula := cutLeft [true] index5103

private def index5106 : Formula × Formula := cutRight [true] index5103

private theorem indexEq5105 : cutSame index5105 := by
  decide +kernel

private def index5107 : Formula × Formula := cutLeft [true] index5106

private def index5108 : Formula × Formula := cutRight [true] index5106

private theorem indexEq5107 : cutSame index5107 := by
  decide +kernel

private def index5109 : Formula × Formula := cutLeft [true] index5108

private def index5110 : Formula × Formula := cutRight [true] index5108

private theorem indexEq5109 : cutSame index5109 := by
  decide +kernel

private theorem indexEq5110 : cutSame index5110 := by
  decide +kernel

private theorem indexEq5108 : cutSame index5108 :=
  cutJoin [true] index5108 (by rfl) (by rfl) indexEq5109 indexEq5110

private theorem indexEq5106 : cutSame index5106 :=
  cutJoin [true] index5106 (by rfl) (by rfl) indexEq5107 indexEq5108

private theorem indexEq5103 : cutSame index5103 :=
  cutJoin [true] index5103 (by rfl) (by rfl) indexEq5105 indexEq5106

private theorem indexEq5104 : cutSame index5104 := by
  decide +kernel

private theorem indexEq5102 : cutSame index5102 :=
  cutJoin [false,false] index5102 (by rfl) (by rfl) indexEq5103 indexEq5104

private theorem indexEq5100 : cutSame index5100 :=
  cutJoin [false,false] index5100 (by rfl) (by rfl) indexEq5101 indexEq5102

private theorem indexEq5098 : cutSame index5098 :=
  cutJoin [false,false] index5098 (by rfl) (by rfl) indexEq5099 indexEq5100

private theorem indexEq5096 : cutSame index5096 :=
  cutJoin [false,false,true,false,false] index5096 (by rfl) (by rfl) indexEq5097 indexEq5098

private theorem indexEq5094 : cutSame index5094 :=
  cutJoin [false,false] index5094 (by rfl) (by rfl) indexEq5095 indexEq5096

private theorem indexEq5092 : cutSame index5092 :=
  cutJoin [false,false] index5092 (by rfl) (by rfl) indexEq5093 indexEq5094

private theorem indexEq5048 : cutSame index5048 :=
  cutJoin [false,false] index5048 (by rfl) (by rfl) indexEq5091 indexEq5092

private theorem indexEq5045 : cutSame index5045 :=
  cutJoin [false,true,false,false,true,false,false] index5045 (by rfl) (by rfl) indexEq5047 indexEq5048

private theorem indexEq5046 : cutSame index5046 := by
  decide +kernel

private theorem indexEq5044 : cutSame index5044 :=
  cutJoin [false,false] index5044 (by rfl) (by rfl) indexEq5045 indexEq5046

private theorem indexEq5041 : cutSame index5041 :=
  cutJoin [false,true,false,false,true,false,false] index5041 (by rfl) (by rfl) indexEq5043 indexEq5044

private def index5111 : Formula × Formula := cutLeft [false,false] index5042

private def index5112 : Formula × Formula := cutRight [false,false] index5042

private theorem indexEq5111 : cutSame index5111 := by
  decide +kernel

private def index5113 : Formula × Formula := cutLeft [false,false] index5112

private def index5114 : Formula × Formula := cutRight [false,false] index5112

private theorem indexEq5113 : cutSame index5113 := by
  decide +kernel

private def index5115 : Formula × Formula := cutLeft [false,false,true,false,false] index5114

private def index5116 : Formula × Formula := cutRight [false,false,true,false,false] index5114

private theorem indexEq5115 : cutSame index5115 := by
  decide +kernel

private def index5117 : Formula × Formula := cutLeft [false,false] index5116

private def index5118 : Formula × Formula := cutRight [false,false] index5116

private theorem indexEq5117 : cutSame index5117 := by
  decide +kernel

private def index5119 : Formula × Formula := cutLeft [false,false] index5118

private def index5120 : Formula × Formula := cutRight [false,false] index5118

private theorem indexEq5119 : cutSame index5119 := by
  decide +kernel

private def index5121 : Formula × Formula := cutLeft [false,false] index5120

private def index5122 : Formula × Formula := cutRight [false,false] index5120

private def index5123 : Formula × Formula := cutLeft [true] index5121

private def index5124 : Formula × Formula := cutRight [true] index5121

private theorem indexEq5123 : cutSame index5123 := by
  decide +kernel

private def index5125 : Formula × Formula := cutLeft [true] index5124

private def index5126 : Formula × Formula := cutRight [true] index5124

private theorem indexEq5125 : cutSame index5125 := by
  decide +kernel

private def index5127 : Formula × Formula := cutLeft [true] index5126

private def index5128 : Formula × Formula := cutRight [true] index5126

private theorem indexEq5127 : cutSame index5127 := by
  decide +kernel

private def index5129 : Formula × Formula := cutLeft [true] index5128

private def index5130 : Formula × Formula := cutRight [true] index5128

private theorem indexEq5129 : cutSame index5129 := by
  decide +kernel

private def index5131 : Formula × Formula := cutLeft [false] index5130

private def index5132 : Formula × Formula := cutRight [false] index5130

private theorem indexEq5131 : cutSame index5131 := by
  decide +kernel

private def index5133 : Formula × Formula := cutLeft [false,false] index5132

private def index5134 : Formula × Formula := cutRight [false,false] index5132

private theorem indexEq5133 : cutSame index5133 := by
  decide +kernel

private def index5135 : Formula × Formula := cutLeft [false,false,true,false,false] index5134

private def index5136 : Formula × Formula := cutRight [false,false,true,false,false] index5134

private theorem indexEq5135 : cutSame index5135 := by
  decide +kernel

private def index5137 : Formula × Formula := cutLeft [false,false] index5136

private def index5138 : Formula × Formula := cutRight [false,false] index5136

private theorem indexEq5137 : cutSame index5137 := by
  decide +kernel

private def index5139 : Formula × Formula := cutLeft [false,false] index5138

private def index5140 : Formula × Formula := cutRight [false,false] index5138

private theorem indexEq5139 : cutSame index5139 := by
  decide +kernel

private def index5141 : Formula × Formula := cutLeft [false,false] index5140

private def index5142 : Formula × Formula := cutRight [false,false] index5140

private def index5143 : Formula × Formula := cutLeft [true] index5141

private def index5144 : Formula × Formula := cutRight [true] index5141

private theorem indexEq5143 : cutSame index5143 := by
  decide +kernel

private def index5145 : Formula × Formula := cutLeft [true] index5144

private def index5146 : Formula × Formula := cutRight [true] index5144

private theorem indexEq5145 : cutSame index5145 := by
  decide +kernel

private def index5147 : Formula × Formula := cutLeft [true] index5146

private def index5148 : Formula × Formula := cutRight [true] index5146

private theorem indexEq5147 : cutSame index5147 := by
  decide +kernel

private theorem indexEq5148 : cutSame index5148 := by
  decide +kernel

private theorem indexEq5146 : cutSame index5146 :=
  cutJoin [true] index5146 (by rfl) (by rfl) indexEq5147 indexEq5148

private theorem indexEq5144 : cutSame index5144 :=
  cutJoin [true] index5144 (by rfl) (by rfl) indexEq5145 indexEq5146

private theorem indexEq5141 : cutSame index5141 :=
  cutJoin [true] index5141 (by rfl) (by rfl) indexEq5143 indexEq5144

private theorem indexEq5142 : cutSame index5142 := by
  decide +kernel

private theorem indexEq5140 : cutSame index5140 :=
  cutJoin [false,false] index5140 (by rfl) (by rfl) indexEq5141 indexEq5142

private theorem indexEq5138 : cutSame index5138 :=
  cutJoin [false,false] index5138 (by rfl) (by rfl) indexEq5139 indexEq5140

private theorem indexEq5136 : cutSame index5136 :=
  cutJoin [false,false] index5136 (by rfl) (by rfl) indexEq5137 indexEq5138

private theorem indexEq5134 : cutSame index5134 :=
  cutJoin [false,false,true,false,false] index5134 (by rfl) (by rfl) indexEq5135 indexEq5136

private theorem indexEq5132 : cutSame index5132 :=
  cutJoin [false,false] index5132 (by rfl) (by rfl) indexEq5133 indexEq5134

private theorem indexEq5130 : cutSame index5130 :=
  cutJoin [false] index5130 (by rfl) (by rfl) indexEq5131 indexEq5132

private theorem indexEq5128 : cutSame index5128 :=
  cutJoin [true] index5128 (by rfl) (by rfl) indexEq5129 indexEq5130

private theorem indexEq5126 : cutSame index5126 :=
  cutJoin [true] index5126 (by rfl) (by rfl) indexEq5127 indexEq5128

private theorem indexEq5124 : cutSame index5124 :=
  cutJoin [true] index5124 (by rfl) (by rfl) indexEq5125 indexEq5126

private theorem indexEq5121 : cutSame index5121 :=
  cutJoin [true] index5121 (by rfl) (by rfl) indexEq5123 indexEq5124

private theorem indexEq5122 : cutSame index5122 := by
  decide +kernel

private theorem indexEq5120 : cutSame index5120 :=
  cutJoin [false,false] index5120 (by rfl) (by rfl) indexEq5121 indexEq5122

private theorem indexEq5118 : cutSame index5118 :=
  cutJoin [false,false] index5118 (by rfl) (by rfl) indexEq5119 indexEq5120

private theorem indexEq5116 : cutSame index5116 :=
  cutJoin [false,false] index5116 (by rfl) (by rfl) indexEq5117 indexEq5118

private theorem indexEq5114 : cutSame index5114 :=
  cutJoin [false,false,true,false,false] index5114 (by rfl) (by rfl) indexEq5115 indexEq5116

private theorem indexEq5112 : cutSame index5112 :=
  cutJoin [false,false] index5112 (by rfl) (by rfl) indexEq5113 indexEq5114

private theorem indexEq5042 : cutSame index5042 :=
  cutJoin [false,false] index5042 (by rfl) (by rfl) indexEq5111 indexEq5112

private theorem indexEq4996 : cutSame index4996 :=
  cutJoin [false,false] index4996 (by rfl) (by rfl) indexEq5041 indexEq5042

private theorem indexEq4993 : cutSame index4993 :=
  cutJoin [false,true,false,false,true,false,false] index4993 (by rfl) (by rfl) indexEq4995 indexEq4996

private def index5149 : Formula × Formula := cutLeft [false,false] index4994

private def index5150 : Formula × Formula := cutRight [false,false] index4994

private def index5151 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index5149

private def index5152 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index5149

private theorem indexEq5151 : cutSame index5151 := by
  decide +kernel

private def index5153 : Formula × Formula := cutLeft [false,false] index5152

private def index5154 : Formula × Formula := cutRight [false,false] index5152

private def index5155 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index5153

private def index5156 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index5153

private def index5157 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index5155

private def index5158 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index5155

private def index5159 : Formula × Formula := cutLeft [false,true,false,false,true,false,false] index5157

private def index5160 : Formula × Formula := cutRight [false,true,false,false,true,false,false] index5157

private theorem indexEq5159 : cutSame index5159 := by
  decide +kernel

private def index5161 : Formula × Formula := cutLeft [false,false] index5160

private def index5162 : Formula × Formula := cutRight [false,false] index5160

private theorem indexEq5161 : cutSame index5161 := by
  decide +kernel

private def index5163 : Formula × Formula := cutLeft [false,false] index5162

private def index5164 : Formula × Formula := cutRight [false,false] index5162

private theorem indexEq5163 : cutSame index5163 := by
  decide +kernel

private def index5165 : Formula × Formula := cutLeft [false,false] index5164

private def index5166 : Formula × Formula := cutRight [false,false] index5164

private theorem indexEq5165 : cutSame index5165 := by
  decide +kernel

private def index5167 : Formula × Formula := cutLeft [false,false,true,false,false] index5166

private def index5168 : Formula × Formula := cutRight [false,false,true,false,false] index5166

private theorem indexEq5167 : cutSame index5167 := by
  decide +kernel

private def index5169 : Formula × Formula := cutLeft [false,false] index5168

private def index5170 : Formula × Formula := cutRight [false,false] index5168

private theorem indexEq5169 : cutSame index5169 := by
  decide +kernel

private def index5171 : Formula × Formula := cutLeft [false,false] index5170

private def index5172 : Formula × Formula := cutRight [false,false] index5170

private theorem indexEq5171 : cutSame index5171 := by
  decide +kernel

private def index5173 : Formula × Formula := cutLeft [false,false] index5172

private def index5174 : Formula × Formula := cutRight [false,false] index5172

private def index5175 : Formula × Formula := cutLeft [true] index5173

private def index5176 : Formula × Formula := cutRight [true] index5173

private theorem indexEq5175 : cutSame index5175 := by
  decide +kernel

private def index5177 : Formula × Formula := cutLeft [true] index5176

private def index5178 : Formula × Formula := cutRight [true] index5176

private theorem indexEq5177 : cutSame index5177 := by
  decide +kernel

private def index5179 : Formula × Formula := cutLeft [true] index5178

private def index5180 : Formula × Formula := cutRight [true] index5178

private theorem indexEq5179 : cutSame index5179 := by
  decide +kernel

private def index5181 : Formula × Formula := cutLeft [true] index5180

private def index5182 : Formula × Formula := cutRight [true] index5180

private theorem indexEq5181 : cutSame index5181 := by
  decide +kernel

private def index5183 : Formula × Formula := cutLeft [false] index5182

private def index5184 : Formula × Formula := cutRight [false] index5182

private theorem indexEq5183 : cutSame index5183 := by
  decide +kernel

private def index5185 : Formula × Formula := cutLeft [false,false] index5184

private def index5186 : Formula × Formula := cutRight [false,false] index5184

private theorem indexEq5185 : cutSame index5185 := by
  decide +kernel

private def index5187 : Formula × Formula := cutLeft [false,false,true,false,false] index5186

private def index5188 : Formula × Formula := cutRight [false,false,true,false,false] index5186

private theorem indexEq5187 : cutSame index5187 := by
  decide +kernel

private def index5189 : Formula × Formula := cutLeft [false,false] index5188

private def index5190 : Formula × Formula := cutRight [false,false] index5188

private theorem indexEq5189 : cutSame index5189 := by
  decide +kernel

private def index5191 : Formula × Formula := cutLeft [false,false] index5190

private def index5192 : Formula × Formula := cutRight [false,false] index5190

private theorem indexEq5191 : cutSame index5191 := by
  decide +kernel

private def index5193 : Formula × Formula := cutLeft [false,false] index5192

private def index5194 : Formula × Formula := cutRight [false,false] index5192

private def index5195 : Formula × Formula := cutLeft [true] index5193

private def index5196 : Formula × Formula := cutRight [true] index5193

private theorem indexEq5195 : cutSame index5195 := by
  decide +kernel

private def index5197 : Formula × Formula := cutLeft [true] index5196

private def index5198 : Formula × Formula := cutRight [true] index5196

private theorem indexEq5197 : cutSame index5197 := by
  decide +kernel

private def index5199 : Formula × Formula := cutLeft [true] index5198

private def index5200 : Formula × Formula := cutRight [true] index5198

private theorem indexEq5199 : cutSame index5199 := by
  decide +kernel

private theorem indexEq5200 : cutSame index5200 := by
  decide +kernel

private theorem indexEq5198 : cutSame index5198 :=
  cutJoin [true] index5198 (by rfl) (by rfl) indexEq5199 indexEq5200

private theorem indexEq5196 : cutSame index5196 :=
  cutJoin [true] index5196 (by rfl) (by rfl) indexEq5197 indexEq5198

private theorem indexEq5193 : cutSame index5193 :=
  cutJoin [true] index5193 (by rfl) (by rfl) indexEq5195 indexEq5196

private theorem indexEq5194 : cutSame index5194 := by
  decide +kernel

private theorem indexEq5192 : cutSame index5192 :=
  cutJoin [false,false] index5192 (by rfl) (by rfl) indexEq5193 indexEq5194

private theorem indexEq5190 : cutSame index5190 :=
  cutJoin [false,false] index5190 (by rfl) (by rfl) indexEq5191 indexEq5192

private theorem indexEq5188 : cutSame index5188 :=
  cutJoin [false,false] index5188 (by rfl) (by rfl) indexEq5189 indexEq5190

private theorem indexEq5186 : cutSame index5186 :=
  cutJoin [false,false,true,false,false] index5186 (by rfl) (by rfl) indexEq5187 indexEq5188

private theorem indexEq5184 : cutSame index5184 :=
  cutJoin [false,false] index5184 (by rfl) (by rfl) indexEq5185 indexEq5186

private theorem indexEq5182 : cutSame index5182 :=
  cutJoin [false] index5182 (by rfl) (by rfl) indexEq5183 indexEq5184

private theorem indexEq5180 : cutSame index5180 :=
  cutJoin [true] index5180 (by rfl) (by rfl) indexEq5181 indexEq5182

private theorem indexEq5178 : cutSame index5178 :=
  cutJoin [true] index5178 (by rfl) (by rfl) indexEq5179 indexEq5180

private theorem indexEq5176 : cutSame index5176 :=
  cutJoin [true] index5176 (by rfl) (by rfl) indexEq5177 indexEq5178

private theorem indexEq5173 : cutSame index5173 :=
  cutJoin [true] index5173 (by rfl) (by rfl) indexEq5175 indexEq5176

private theorem indexEq5174 : cutSame index5174 := by
  decide +kernel

private theorem indexEq5172 : cutSame index5172 :=
  cutJoin [false,false] index5172 (by rfl) (by rfl) indexEq5173 indexEq5174

private theorem indexEq5170 : cutSame index5170 :=
  cutJoin [false,false] index5170 (by rfl) (by rfl) indexEq5171 indexEq5172

private theorem indexEq5168 : cutSame index5168 :=
  cutJoin [false,false] index5168 (by rfl) (by rfl) indexEq5169 indexEq5170

private theorem indexEq5166 : cutSame index5166 :=
  cutJoin [false,false,true,false,false] index5166 (by rfl) (by rfl) indexEq5167 indexEq5168

private theorem indexEq5164 : cutSame index5164 :=
  cutJoin [false,false] index5164 (by rfl) (by rfl) indexEq5165 indexEq5166

private theorem indexEq5162 : cutSame index5162 :=
  cutJoin [false,false] index5162 (by rfl) (by rfl) indexEq5163 indexEq5164

private theorem indexEq5160 : cutSame index5160 :=
  cutJoin [false,false] index5160 (by rfl) (by rfl) indexEq5161 indexEq5162

private theorem indexEq5157 : cutSame index5157 :=
  cutJoin [false,true,false,false,true,false,false] index5157 (by rfl) (by rfl) indexEq5159 indexEq5160

private theorem indexEq5158 : cutSame index5158 := by
  decide +kernel

private theorem indexEq5155 : cutSame index5155 :=
  cutJoin [false,true,false,false,true,false,false] index5155 (by rfl) (by rfl) indexEq5157 indexEq5158

private def index5201 : Formula × Formula := cutLeft [false,false] index5156

private def index5202 : Formula × Formula := cutRight [false,false] index5156

private theorem indexEq5201 : cutSame index5201 := by
  decide +kernel

private def index5203 : Formula × Formula := cutLeft [false,false] index5202

private def index5204 : Formula × Formula := cutRight [false,false] index5202

private theorem indexEq5203 : cutSame index5203 := by
  decide +kernel

private def index5205 : Formula × Formula := cutLeft [false,false] index5204

private def index5206 : Formula × Formula := cutRight [false,false] index5204

private theorem indexEq5205 : cutSame index5205 := by
  decide +kernel

private def index5207 : Formula × Formula := cutLeft [false,false,true,false,false] index5206

private def index5208 : Formula × Formula := cutRight [false,false,true,false,false] index5206

private theorem indexEq5207 : cutSame index5207 := by
  decide +kernel

private def index5209 : Formula × Formula := cutLeft [false,false] index5208

private def index5210 : Formula × Formula := cutRight [false,false] index5208

private theorem indexEq5209 : cutSame index5209 := by
  decide +kernel

private def index5211 : Formula × Formula := cutLeft [false,false] index5210

private def index5212 : Formula × Formula := cutRight [false,false] index5210

private theorem indexEq5211 : cutSame index5211 := by
  decide +kernel

private def index5213 : Formula × Formula := cutLeft [false,false] index5212

private def index5214 : Formula × Formula := cutRight [false,false] index5212

private def index5215 : Formula × Formula := cutLeft [true] index5213

private def index5216 : Formula × Formula := cutRight [true] index5213

private theorem indexEq5215 : cutSame index5215 := by
  decide +kernel

private def index5217 : Formula × Formula := cutLeft [true] index5216

private def index5218 : Formula × Formula := cutRight [true] index5216

private theorem indexEq5217 : cutSame index5217 := by
  decide +kernel

private def index5219 : Formula × Formula := cutLeft [true] index5218

private def index5220 : Formula × Formula := cutRight [true] index5218

private theorem indexEq5219 : cutSame index5219 := by
  decide +kernel

private theorem indexEq5220 : cutSame index5220 := by
  decide +kernel

private theorem indexEq5218 : cutSame index5218 :=
  cutJoin [true] index5218 (by rfl) (by rfl) indexEq5219 indexEq5220

private theorem indexEq5216 : cutSame index5216 :=
  cutJoin [true] index5216 (by rfl) (by rfl) indexEq5217 indexEq5218

private theorem indexEq5213 : cutSame index5213 :=
  cutJoin [true] index5213 (by rfl) (by rfl) indexEq5215 indexEq5216

private theorem indexEq5214 : cutSame index5214 := by
  decide +kernel

private theorem indexEq5212 : cutSame index5212 :=
  cutJoin [false,false] index5212 (by rfl) (by rfl) indexEq5213 indexEq5214

private theorem indexEq5210 : cutSame index5210 :=
  cutJoin [false,false] index5210 (by rfl) (by rfl) indexEq5211 indexEq5212

private theorem indexEq5208 : cutSame index5208 :=
  cutJoin [false,false] index5208 (by rfl) (by rfl) indexEq5209 indexEq5210

private theorem indexEq5206 : cutSame index5206 :=
  cutJoin [false,false,true,false,false] index5206 (by rfl) (by rfl) indexEq5207 indexEq5208

private theorem indexEq5204 : cutSame index5204 :=
  cutJoin [false,false] index5204 (by rfl) (by rfl) indexEq5205 indexEq5206

private theorem indexEq5202 : cutSame index5202 :=
  cutJoin [false,false] index5202 (by rfl) (by rfl) indexEq5203 indexEq5204

private theorem indexEq5156 : cutSame index5156 :=
  cutJoin [false,false] index5156 (by rfl) (by rfl) indexEq5201 indexEq5202

private theorem indexEq5153 : cutSame index5153 :=
  cutJoin [false,true,false,false,true,false,false] index5153 (by rfl) (by rfl) indexEq5155 indexEq5156

private theorem indexEq5154 : cutSame index5154 := by
  decide +kernel

private theorem indexEq5152 : cutSame index5152 :=
  cutJoin [false,false] index5152 (by rfl) (by rfl) indexEq5153 indexEq5154

private theorem indexEq5149 : cutSame index5149 :=
  cutJoin [false,true,false,false,true,false,false] index5149 (by rfl) (by rfl) indexEq5151 indexEq5152

private def index5221 : Formula × Formula := cutLeft [false,false] index5150

private def index5222 : Formula × Formula := cutRight [false,false] index5150

private theorem indexEq5221 : cutSame index5221 := by
  decide +kernel

private def index5223 : Formula × Formula := cutLeft [false,false] index5222

private def index5224 : Formula × Formula := cutRight [false,false] index5222

private theorem indexEq5223 : cutSame index5223 := by
  decide +kernel

private def index5225 : Formula × Formula := cutLeft [false,false,true,false,false] index5224

private def index5226 : Formula × Formula := cutRight [false,false,true,false,false] index5224

private theorem indexEq5225 : cutSame index5225 := by
  decide +kernel

private def index5227 : Formula × Formula := cutLeft [false,false] index5226

private def index5228 : Formula × Formula := cutRight [false,false] index5226

private theorem indexEq5227 : cutSame index5227 := by
  decide +kernel

private def index5229 : Formula × Formula := cutLeft [false,false] index5228

private def index5230 : Formula × Formula := cutRight [false,false] index5228

private theorem indexEq5229 : cutSame index5229 := by
  decide +kernel

private def index5231 : Formula × Formula := cutLeft [false,false] index5230

private def index5232 : Formula × Formula := cutRight [false,false] index5230

private def index5233 : Formula × Formula := cutLeft [true] index5231

private def index5234 : Formula × Formula := cutRight [true] index5231

private theorem indexEq5233 : cutSame index5233 := by
  decide +kernel

private def index5235 : Formula × Formula := cutLeft [true] index5234

private def index5236 : Formula × Formula := cutRight [true] index5234

private theorem indexEq5235 : cutSame index5235 := by
  decide +kernel

private def index5237 : Formula × Formula := cutLeft [true] index5236

private def index5238 : Formula × Formula := cutRight [true] index5236

private theorem indexEq5237 : cutSame index5237 := by
  decide +kernel

private theorem indexEq5238 : cutSame index5238 := by
  decide +kernel

private theorem indexEq5236 : cutSame index5236 :=
  cutJoin [true] index5236 (by rfl) (by rfl) indexEq5237 indexEq5238

private theorem indexEq5234 : cutSame index5234 :=
  cutJoin [true] index5234 (by rfl) (by rfl) indexEq5235 indexEq5236

private theorem indexEq5231 : cutSame index5231 :=
  cutJoin [true] index5231 (by rfl) (by rfl) indexEq5233 indexEq5234

private theorem indexEq5232 : cutSame index5232 := by
  decide +kernel

private theorem indexEq5230 : cutSame index5230 :=
  cutJoin [false,false] index5230 (by rfl) (by rfl) indexEq5231 indexEq5232

private theorem indexEq5228 : cutSame index5228 :=
  cutJoin [false,false] index5228 (by rfl) (by rfl) indexEq5229 indexEq5230

private theorem indexEq5226 : cutSame index5226 :=
  cutJoin [false,false] index5226 (by rfl) (by rfl) indexEq5227 indexEq5228

private theorem indexEq5224 : cutSame index5224 :=
  cutJoin [false,false,true,false,false] index5224 (by rfl) (by rfl) indexEq5225 indexEq5226

private theorem indexEq5222 : cutSame index5222 :=
  cutJoin [false,false] index5222 (by rfl) (by rfl) indexEq5223 indexEq5224

private theorem indexEq5150 : cutSame index5150 :=
  cutJoin [false,false] index5150 (by rfl) (by rfl) indexEq5221 indexEq5222

private theorem indexEq4994 : cutSame index4994 :=
  cutJoin [false,false] index4994 (by rfl) (by rfl) indexEq5149 indexEq5150

private theorem indexEq4991 : cutSame index4991 :=
  cutJoin [false,true,false,false,true,false,false] index4991 (by rfl) (by rfl) indexEq4993 indexEq4994

private theorem indexEq4992 : cutSame index4992 := by
  decide +kernel

private theorem indexEq4990 : cutSame index4990 :=
  cutJoin [false,false] index4990 (by rfl) (by rfl) indexEq4991 indexEq4992

private theorem indexEq4987 : cutSame index4987 :=
  cutJoin [false,true,false,false,true,false,false] index4987 (by rfl) (by rfl) indexEq4989 indexEq4990

private theorem indexEq4988 : cutSame index4988 := by
  decide +kernel

private theorem indexEq4986 : cutSame index4986 :=
  cutJoin [false,false] index4986 (by rfl) (by rfl) indexEq4987 indexEq4988

private theorem indexEq4826 : cutSame index4826 :=
  cutJoin [false,false,true,false,false,true,false,false] index4826 (by rfl) (by rfl) indexEq4985 indexEq4986

private theorem indexEq4824 : cutSame index4824 :=
  cutJoin [false,false] index4824 (by rfl) (by rfl) indexEq4825 indexEq4826

private theorem indexEq4822 : cutSame index4822 :=
  cutJoin [false,false,true] index4822 (by rfl) (by rfl) indexEq4823 indexEq4824

private theorem indexEq4820 : cutSame index4820 :=
  cutJoin [false,false] index4820 (by rfl) (by rfl) indexEq4821 indexEq4822

private theorem indexEq4770 : cutSame index4770 :=
  cutJoin [false,false,true] index4770 (by rfl) (by rfl) indexEq4819 indexEq4820

private theorem indexEq4768 : cutSame index4768 :=
  cutJoin [false,false] index4768 (by rfl) (by rfl) indexEq4769 indexEq4770

private theorem indexEq4720 : cutSame index4720 :=
  cutJoin [] index4720 (by rfl) (by rfl) indexEq4767 indexEq4768

private theorem indexEq4718 : cutSame index4718 :=
  cutJoin [] index4718 (by rfl) (by rfl) indexEq4719 indexEq4720

private theorem indexEq4628 : cutSame index4628 :=
  cutJoin [false,true] index4628 (by rfl) (by rfl) indexEq4717 indexEq4718

private theorem indexEq0206 : cutSame index0206 :=
  cutJoin [false,false] index0206 (by rfl) (by rfl) indexEq4627 indexEq4628

private theorem indexEq0008 : cutSame index0008 :=
  cutJoin [false,false] index0008 (by rfl) (by rfl) indexEq0205 indexEq0206

private theorem indexEq0006 : cutSame index0006 :=
  cutJoin [false,false] index0006 (by rfl) (by rfl) indexEq0007 indexEq0008

private theorem indexEq0004 : cutSame index0004 :=
  cutJoin [false,false] index0004 (by rfl) (by rfl) indexEq0005 indexEq0006

private theorem indexEq0002 : cutSame index0002 :=
  cutJoin [false,false,true] index0002 (by rfl) (by rfl) indexEq0003 indexEq0004

private theorem indexEq0000 : cutSame index0000 :=
  cutJoin [false,true] index0000 (by rfl) (by rfl) indexEq0001 indexEq0002

private theorem fixedIndices :
    indices id shifted = indices id (rawBody Shared.parameter) := by
  have literal : indices id shifted =
      indices id (fromB (B.sigmaHat.body.sub 0 parameter)) :=
    congrArg (fun p : B.Fm => indices id (fromB p)) Translation.FixedNames.literalShift
  exact literal.trans indexEq0000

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
end LTF.EXPORT.Shared.Origin
