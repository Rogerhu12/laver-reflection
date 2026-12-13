import LTF.LA34.Inputs

/-! Second I4 interface, for tapes where extension need not preserve
checking. These are the object and model predicates of ReferenceSegment,
ReferenceAlternative and ReferenceInduction at 8d19c9e. Only syntactic
decomposition and segment geometry are required from I4. -/
namespace LTF.LA34.Segments
open Laver.Arith (Proof Form Term Context)
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal LTF.B.Internal.Replay
open LTF.F.Internal
open LTF.Endpoint (r)

set_option maxRecDepth 4096
set_option maxHeartbeats 300000
variable {M : Type} [Ops M]

def joinTape (u s p : M) := add u (mul s p)
def modusTape (p u s k a b : M) :=
  row b (three 1 k (num 0) a) (joinTape u s p)
def Cert (d w l q : M) :=
  sat (ext (recCode d w l q) Fin.elim0) (Horn.prov fixedRules (.var 0))
def Span (d w : M) := ∃ e, w = pow (num 2) e ∧ lt d w
def Cut (d c : M) := ∃ w t, Span c w ∧ d = joinTape c w t
def Segment (d c : M) := ∃ i u, Drops d i u ∧ Cut u c
def impCode (a b : M) := binaryCode 3 a b

def Place (d t p i u : M) : Prop :=
  Drops p i u ∧ lt u t ∧ ∃ k, Drops d k u

def Available (P : M → Prop) (t u a : M) : Prop :=
  lt u t ∧ Checked u a ∧ P a

def LeftCase (P : M → Prop) (t u q : M) : Prop :=
  Available P t u q ∨
  ∃ f g s k b, u = modusTape f g s k b q ∧ Drops (joinTape g s f) k f ∧
    Runs Raw.meta g (pair s k) ∧ Available P t f (impCode b q) ∧ Available P t g b

def RightCase (P : M → Prop) (t u v a : M) : Prop :=
  Available P t v a ∨
  ∃ c s r z, v = joinTape c s u ∧ v = row a r z ∧ (∃ i, Cert c s i a) ∧ Available P t c a

def DataAt (P : M → Prop) (d t p i j a q : M) : Prop :=
  ∃ u v, Place d t p i u ∧ Place d t p j v ∧
    LeftCase P t u (impCode a q) ∧ RightCase P t u v a

def inTape : Form 7 :=
  .ex (.ex (.ex (.ex (.ex (.and (A.Outer.suffix (.var 9) (.var 4) (.var 3))
    (.and (.eq (.var 2) (.pow (.num 2) (.var 0)))
      (.and (.lt (.var 5) (.var 2))
        (.eq (.var 3) (.add (.var 5) (.mul (.var 2) (.var 1)))))))))))

def segmentValid (truth : Form 7) : Form 7 :=
  .imp inTape (.all (.imp (B.prfAt (.var 1) (.var 0)) (skip truth)))

def ctx : Context 7 := Code.below (segmentValid r.truth) :: r.context

/-- All six fields can be specialized directly from I4. The predicate
in decompose is True. In particular this input never supplies truth. -/
structure Geometry : Prop where
  parts : ∀ {N : Type} [Ops N] [IsPA N] {t z p i j a q : N},
    Checked t q → t = row z (three 1 i j a) p →
    q = z ∧ DataAt (fun _ => True) t t p i j a q
  suffix : ∀ {N : Type} [Ops N] [IsPA N] {d k u : N}, Drops d k u → Segment d u
  drop : ∀ {N : Type} [Ops N] [IsPA N] {d c k u : N},
    Segment d c → Drops c k u → Segment d u
  cut : ∀ {N : Type} [Ops N] [IsPA N] {d u c : N},
    Segment d u → Cut u c → Segment d c
  width : ∀ {N : Type} [Ops N] [IsPA N] {c s k a : N}, Cert c s k a → Span c s
  meta : ∀ {N : Type} [Ops N] [IsPA N] {g s k : N},
    Runs Raw.meta g (pair s k) → Span g s

/-! At integration/I4 8d19c9e, the six arguments below are, in order,

* `fun chk wire => decompose (P := fun _ => True) (fun _ _ _ _ => True.intro)
    ⟨num 0,drops_start _⟩ chk wire`
* `Segment.suffix`, `Segment.drop`, `Segment.cut`, `certSpan`, `metaSpan`.

The occurrence of the current tape in the first coordinate of DataAt
is intentional. The segment proof below returns these drops to the
ambient proof using the second and third fields.
-/
variable [IsPA M]

theorem inTapeAt (ρ : Fin 6 → M) (t : M) :
    sat (ext t ρ) inTape ↔ Segment (ρ 3) t := by
  simp only [inTape,sat_ex,sat_and,sat_suffix,sat]
  constructor
  · rintro ⟨k,u,w,b,e,hk,hw,hl,hu⟩
    exact ⟨k,u,hk,w,b,⟨e,hw,hl⟩,hu⟩
  · rintro ⟨k,u,hk,w,b,⟨e,hw,hl⟩,hu⟩
    exact ⟨k,u,w,b,e,hk,hw,hl,hu⟩

theorem segmentAt (ρ : Fin 6 → M) (t : M) (truth : Form 7) :
    sat (ext t ρ) (segmentValid truth) ↔
      (Segment (ρ 3) t → ∀ c, Checked t c → sat (ext c ρ) truth) := by
  simp only [segmentValid,sat,inTapeAt,I.Lines.prf,I.sat_skip]
  <;> rfl

/-- The host suffix clause still has priority. Only a detached
component needs the stronger induction hypothesis. -/
theorem earlier {ρ : Fin 6 → M} {t u c : M} (g : SatCtx (ext t ρ) ctx)
    (sm : lt u t) (st : Segment (ρ 3) u) (chk : Checked u c) :
    sat (ext c ρ) r.truth := by
  by_cases suf : sat (ext u ρ) I.Lines.suffix
  · have prev := (I.Lines.below_iff ρ t (I.Lines.valid r.truth)).mp
      (g _ (.tail _ (.head _))) u sm
    exact (I.sat_skip ρ u c r.truth).mp
      (prev suf c ((I.Lines.prf (ext c (ext u ρ)) (.var 1) (.var 0)).mpr chk))
  · have prev := (I.Lines.below_iff ρ t (segmentValid r.truth)).mp (g _ (.head _)) u sm
    exact (segmentAt ρ u r.truth).mp prev st c chk

end LTF.LA34.Segments
