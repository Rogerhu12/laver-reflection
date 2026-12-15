import LTF.TOP2.LanguageGuardCut
import LTF.TOP2.LabelCollect

/-!
# Closing the trial rows under intersections

Fix the base reader o and an independent test formula T. A label
inside the copy stores two PA bitsets. They select primitive rows and primitive
ranges respectively. The primitive edge already includes the external
tests T. At a composite label the actual cell guard intersects the
stored family with one more range.

An active composite must select at least one primitive parent in
the copy. Empty masks and families of high rows alone do not qualify.
Every old row is therefore contained in a particular old primitive row.
The union of two masks retains the witness from the left parent.
With a positive first path marker this gives the literal cut law.

The test T stays fixed throughout this construction. A formula for the
primitive edge is not reinterpreted on the composite edge.
-/
namespace LTF.TOP2.Intersections
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (Data positive positive_spec positive_unique not_numeric numeric numeric_spec first)
open LTF.G.UnitPA.Coded (data path number_below truthTag reading)
open LTF.L1.Rows (rel un atRel atUn)
open LTF.H6.Names.Code (digit sat_digit)
open LabelCollect (All)
open Extension (slots)

variable {M : Type} [Ops M]

/-- The two internal bitsets refer to this one primitive data set. -/
def base (f : Form 10) (o : Form 13) (T : Form 11) : Data :=
  Guard.guarded f (Extension.extend f o T)

def code (p tail b r : M) : M :=
  pair (pair p tail) (pair (num 1) (pair b r))

/-- Bind the marker, the remaining cell data and the two masks.
At that point the old destination and the input have slots 8 and 5. -/
private def packed (A : Form 17) : Form 13 :=
  .ex (.ex (.ex (.ex (.and
    (.eq (.var 8) (G.UnitPA.pack (G.UnitPA.pack (.var 3) (.var 2))
      (G.UnitPA.pack (.num 1) (G.UnitPA.pack (.var 1) (.var 0))))) A))))

private def tag (f : Form 10) (o : Form 13) : Form 13 :=
  .and (un 5 (data f o).old 4) (packed
    (.ex (.and (digit (.var 2) (.var 0)) (un 10 (data f o).old 0))))

private def evaluate (d : Data) : Form 13 :=
  packed (.and (rel 9 (LabelCollect.test d.edge) 5 1)
    (rel 9 (LabelCollect.test d.range) 5 0))

def combine (f : Form 10) (o : Form 13) (T : Form 11) : Form 13 :=
  .and (.imp (tag f o) (evaluate (base f o T))) (.imp (.neg (tag f o)) o)

/-- The same alternative-reader extension, now with the old masks
available. The copy and range formulas are unchanged. -/
def result (f : Form 10) (o : Form 13) (T : Form 11) : Data :=
  Guard.guarded f (Extension.extend f (combine f o T) T)

variable (f : Form 10) (o : Form 13) (T : Form 11)

def anchored (ρ : Fin 8 → M) (b : M) :=
  ∃ a, bit b a ∧ sat (ext a ρ) (data f o).old

def active (ρ : Fin 8 → M) (z : M) :=
  sat (ext z ρ) (data f o).old ∧ ∃ p tail b r, z = code p tail b r ∧ anchored f o ρ b

private theorem sat_packed (ρ : Fin 8 → M) (t y x k z : M) (A : Form 17) :
    sat (slots ρ t y x k z) (packed A) ↔
      ∃ p tail b r, z = code p tail b r ∧
        sat (ext r (ext b (ext tail (ext p (slots ρ t y x k z))))) A := by
  rw [packed,sat_ex]
  apply exists_congr
  intro p
  rw [sat_ex]
  apply exists_congr
  intro tail
  rw [sat_ex]
  apply exists_congr
  intro b
  rw [sat_ex]
  apply exists_congr
  intro r
  rw [sat_and] <;> rfl

private theorem sat_tag (ρ : Fin 8 → M) (t y x k z : M) :
    sat (slots ρ t y x k z) (tag f o) ↔ active f o ρ z := by
  rw [tag,sat_and,atUn 5,sat_packed]
  refine and_congr Iff.rfl ?_
  apply exists_congr
  intro p
  apply exists_congr
  intro tail
  apply exists_congr
  intro b
  apply exists_congr
  intro r
  refine and_congr Iff.rfl ?_
  rw [sat_ex]
  apply exists_congr
  intro a
  rw [sat_and,sat_digit,atUn 10] <;> rfl

private theorem ordinary (ρ : Fin 8 → M) (t y x k z : M) (off : ¬ active f o ρ z) :
    sat (slots ρ t y x k z) (combine f o T) ↔ sat (slots ρ t y x k z) o := by
  have no := mt (sat_tag f o ρ t y x k z).mp off
  rw [combine,sat_and]
  exact ⟨fun h => h.2 no,fun h => ⟨fun hit => (no hit).elim,fun _ => h⟩⟩

private theorem keep (ρ : Fin 8 → M) (t y x k z : M) (off : ¬ active f o ρ z) :
    sat (slots ρ t y x k z) (Extension.extend f (combine f o T) T) ↔
      sat (slots ρ t y x k z) (Extension.extend f o T) := by
  by_cases h : Extension.Reserved f o ρ z
  · exact (Extension.alternative f (combine f o T) T ρ t y x k z h).trans
      (Extension.alternative f o T ρ t y x k z h).symm
  · exact (Extension.original f (combine f o T) T ρ t y x k z h).trans
      ((ordinary f o T ρ t y x k z off).trans
        (Extension.original f o T ρ t y x k z h).symm)

theorem primitive (ρ : Fin 8 → M) (y z : M) (off : ¬ active f o ρ z) :
    sat (ext y (ext z ρ)) (result f o T).edge ↔
      sat (ext y (ext z ρ)) (base f o T).edge := by
  rw [result,base,Guard.edgeAt f (Extension.extend f (combine f o T) T),
    Guard.edgeAt f (Extension.extend f o T)]
  refine and_congr ?_ Iff.rfl
  rw [Extension.edgeAt f (Extension.extend f (combine f o T) T),
    Extension.edgeAt f (Extension.extend f o T)]
  refine imp_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [Extension.sat_reading,Extension.sat_reading]
  exact and_congr Iff.rfl (imp_congr Iff.rfl (keep f o T ρ _ _ _ _ z off))

theorem originalOfNotActive (ρ : Fin 8 → M) (x z : M) (hz : TagCut.prior f o ρ z)
    (off : ¬ active f o ρ z) :
    GuardCut.edge f (combine f o T) ρ x z ↔ GuardCut.edge f o ρ x z :=
  (GuardCut.old f (combine f o T) T ρ x z hz).symm.trans
    ((primitive f o T ρ x z off).trans (GuardCut.old f o T ρ x z hz))

theorem original (ρ : Fin 8 → M) (x z : M) (hz : TagCut.prior f o ρ z)
    (off : ∀ m tail b r, z ≠ code m tail b r) :
    GuardCut.edge f (combine f o T) ρ x z ↔ GuardCut.edge f o ρ x z := by
  apply originalOfNotActive f o T ρ x z hz
  rintro ⟨_,m,tail,b,r,h,_⟩
  exact off m tail b r h

variable [IsPA M]

omit [IsPA M] in
private theorem sat_evaluate (d : Data) (ρ : Fin 8 → M) (t y x k z : M) :
    sat (slots ρ t y x k z) (evaluate d) ↔
      ∃ p tail b r, z = code p tail b r ∧ All d.edge ρ y b ∧ All d.range ρ y r := by
  rw [evaluate,sat_packed]
  apply exists_congr
  intro p
  apply exists_congr
  intro tail
  apply exists_congr
  intro b
  apply exists_congr
  intro r
  rw [sat_and,atRel 9,atRel 9,LabelCollect.sat_test,LabelCollect.sat_test] <;> rfl

private theorem decoded (ρ : Fin 8 → M) (t y x k p tail b r : M)
    (held : sat (ext (code p tail b r) ρ) (data f o).old)
    (valid : anchored f o ρ b) :
    sat (slots ρ t y x k (code p tail b r)) (combine f o T) ↔
      All (base f o T).edge ρ y b ∧ All (base f o T).range ρ y r := by
  let z := code p tail b r
  have hit := (sat_tag f o ρ t y x k z).mpr ⟨held,p,tail,b,r,rfl,valid⟩
  rw [combine,sat_and]
  have read := sat_evaluate (base f o T) ρ t y x k z
  constructor
  · intro h
    obtain ⟨_,_,u,v,eq,hb,hr⟩ := read.mp (h.1 hit)
    have masks : pair b r = pair u v := (pair_inj (pair_inj eq).2).2
    obtain ⟨rfl,rfl⟩ := pair_inj masks
    exact ⟨hb,hr⟩
  · rintro ⟨hb,hr⟩
    exact ⟨fun _ => read.mpr ⟨p,tail,b,r,rfl,hb,hr⟩,fun no => (no hit).elim⟩

private theorem nontruth (ρ : Fin 8 → M) (p tail b r : M) :
    ¬ sat (ext (code p tail b r) ρ) truthTag := by
  intro h
  rw [truthTag,sat_ex] at h
  obtain ⟨c,h⟩ := h
  obtain ⟨s,h⟩ := (sat_ex ..).mp h
  change code p tail b r = pair c (pair (num 0) s) at h
  have eq : (num 1 : M) = num 0 := (pair_inj (pair_inj h).2).1
  exact (by decide : (1 : Nat) ≠ 0) (num_inj.mp eq)

/-- The guard at a composite destination contributes exactly one
additional range. The two stored masks are read on the primitive data. -/
theorem composite (ρ : Fin 8 → M) (y p tail b r : M)
    (held : sat (ext (code p tail b r) ρ) (data f o).old)
    (valid : anchored f o ρ b) :
    sat (ext y (ext (code p tail b r) ρ)) (result f o T).edge ↔
      sat (ext y (ext (code p tail b r) ρ)) (base f o T).range ∧
      All (base f o T).edge ρ y b ∧ All (base f o T).range ρ y r := by
  let z := code p tail b r
  let t := Extension.arrival ρ y z
  let x := val ρ Data.zero
  let k := val ρ G.UnitPA.Coded.start
  have pos : sat (ext p (ext z ρ)) positive :=
    (positive_spec ρ p z).mpr ⟨tail,pair (num 1) (pair b r),rfl⟩
  have no := nontruth ρ p tail b r
  have branch : sat (slots ρ t y x k z) (reading (combine f o T)) ↔
      sat (slots ρ t y x k z) (combine f o T) := by
    rw [Extension.sat_reading]
    exact ⟨fun h => h.2 no,fun h => ⟨fun a => (no a).elim,fun _ => h⟩⟩
  have actual := branch.trans (decoded f o T ρ t y x k p tail b r held valid)
  rw [result,Guard.alternative f (Extension.extend f (combine f o T) T) ρ y z no,
    Extension.old f (combine f o T) T ρ y z held,Extension.edgeAt]
  constructor
  · intro h
    obtain ⟨a,e⟩ := h (not_numeric ρ p y z pos)
    exact ⟨a,actual.mp e⟩
  · exact fun h _ => ⟨h.1,actual.mpr h.2⟩

private theorem oneBit (A : Form 10) (ρ : Fin 8 → M) (z : M) :
    ∃ b, bit b z ∧ ∀ y, All A ρ y b ↔ sat (ext y (ext z ρ)) A := by
  obtain ⟨b,hb⟩ := Inst.bit_insert (num 0) z
  have hit := (hb z).mpr (.inr rfl)
  refine ⟨b,hit,fun y => ⟨fun h => h z hit,?_⟩⟩
  intro e i hi
  rcases (hb i).mp hi with bad|rfl
  · exact LabelCollect.empty A ρ y i bad
  · exact e

private theorem combineBits (A : Form 10) (ρ : Fin 8 → M) (c d : M) :
    ∃ b, (∀ u, bit c u → bit b u) ∧
      ∀ y, All A ρ y b ↔ All A ρ y c ∧ All A ρ y d := by
  obtain ⟨b,hb⟩ := Inst.bit_union c d
  refine ⟨b,fun u h => (hb u).mpr (.inl h),fun y => ?_⟩
  exact ⟨fun h => ⟨fun u e => h u ((hb u).mpr (.inl e)),
    fun u e => h u ((hb u).mpr (.inr e))⟩,
    fun h u e => ((hb u).mp e).elim (h.1 u) (h.2 u)⟩

/-- This covers every destination, including the numeric branch,
truth records, fresh tests and labels which fail their cell checks. -/
theorem classify (ρ : Fin 8 → M) (z : M) :
    ∃ b r : M, (TagCut.prior f o ρ z → anchored f o ρ b) ∧
      ∀ y, sat (ext y (ext z ρ)) (result f o T).edge ↔
      All (base f o T).edge ρ y b ∧ All (base f o T).range ρ y r := by
  let d := base f o T
  by_cases h : active f o ρ z
  · obtain ⟨held,p,tail,b,r,rfl,valid⟩ := h
    obtain ⟨u,one⟩ := LabelCollect.single d.range ρ (code p tail b r)
    obtain ⟨v,merge⟩ := LabelCollect.both d.range ρ r u
    refine ⟨b,v,fun _ => valid,fun y => ?_⟩
    have atRange := (merge y).trans (and_congr Iff.rfl (one y))
    refine (composite f o T ρ y p tail b r held valid).trans ?_
    constructor
    · exact fun h => ⟨h.2.1,(atRange.mpr ⟨h.2.2,h.1⟩)⟩
    · intro h
      obtain ⟨inside,ok⟩ := atRange.mp h.2
      exact ⟨ok,h.1,inside⟩
  · obtain ⟨b,hit,one⟩ := oneBit d.edge ρ z
    refine ⟨b,num 0,fun h => ⟨z,hit,h⟩,fun y => ?_⟩
    exact (primitive f o T ρ y z h).trans
      ((one y).symm.trans (and_iff_left (LabelCollect.empty d.range ρ y)).symm)

/-- Every old destination after adding composites sits inside an
old primitive row, even on inputs outside the old component. The
external extension disappears on both old destinations. -/
theorem subrow (ρ : Fin 8 → M) (z : M) (hz : TagCut.prior f o ρ z) :
    ∃ a, TagCut.prior f o ρ a ∧ ∀ x,
      GuardCut.edge f (combine f o T) ρ x z → GuardCut.edge f o ρ x a := by
  obtain ⟨b,_,valid,row⟩ := classify f o T ρ z
  obtain ⟨a,hit,ha⟩ := valid hz
  refine ⟨a,ha,fun x e => ?_⟩
  have read := (GuardCut.old f (combine f o T) T ρ x z hz).mpr e
  exact (GuardCut.old f o T ρ x a ha).mp (((row x).mp read).1 a hit)

/-- One marker suffices for all members of any given row. A
nonpositive destination either has a numeric member or is empty. -/
private theorem bounded (ρ : Fin 8 → M) (a : M) :
    ∃ m, ∀ x, sat (ext x (ext a ρ)) (result f o T).edge →
      sat (ext x (ext m ρ)) (base f o T).below := by
  let d := result f o T
  have range (x : M) (e : sat (ext x (ext a ρ)) d.edge)
      (no : ¬ sat (ext x (ext a ρ)) numeric) :
      ∃ m, sat (ext m (ext a ρ)) positive ∧ sat (ext x (ext m ρ)) d.below := by
    exact (d.range_spec ρ x a).mp
      (((Extension.edgeAt f (Extension.extend f (combine f o T) T) ρ x a).mp
        ((Guard.edgeAt f (Extension.extend f (combine f o T) T) ρ x a).mp e).1 no).1)
  by_cases pos : ∃ m, sat (ext m (ext a ρ)) positive
  · obtain ⟨m,hm⟩ := pos
    refine ⟨m,?_⟩
    intro x e
    obtain ⟨i,hi,hx⟩ := range x e (not_numeric ρ m x a hm)
    obtain rfl := positive_unique ρ m i a hm hi
    exact hx
  · refine ⟨num 0,?_⟩
    intro x e
    have numericHit : sat (ext x (ext a ρ)) numeric := by
      apply Classical.byContradiction
      intro no
      obtain ⟨i,hi,_⟩ := range x e no
      exact pos ⟨i,hi⟩
    obtain ⟨u,_,hx,_⟩ := (numeric_spec ρ x a).mp numericHit
    exact number_below (ext x (ext (num 0) ρ)) (.var 0) (.var 1) u hx

private theorem mergeAt (ρ : Fin 8 → M) (p : M) (hp : sat (ext p ρ) (first path))
    (pos : lt (num 0) p) (a s b₁ r₁ u : M) (hu : TagCut.prior f o ρ u) (hit : bit b₁ u)
    (A : ∀ x, sat (ext x (ext a ρ)) (result f o T).edge ↔
      All (base f o T).edge ρ x b₁ ∧ All (base f o T).range ρ x r₁) :
    ∃ m b r,
      let z := code m (TagFresh.tail (num 0 : M)) b r
      TagCut.prior f o ρ z ∧ bit b u ∧
      ∀ x, sat (ext x (ext z ρ)) (result f o T).edge ↔
        sat (ext x (ext a ρ)) (result f o T).edge ∧
        sat (ext x (ext s ρ)) (result f o T).edge := by
  let d := base f o T
  obtain ⟨m,bound⟩ := bounded f o T ρ a
  obtain ⟨b₂,r₂,_,S⟩ := classify f o T ρ s
  obtain ⟨b,kept,B⟩ := combineBits d.edge ρ b₁ b₂
  obtain ⟨r,W⟩ := LabelCollect.both d.range ρ r₁ r₂
  let c : Fin 7 → M := Fin.cases m (fun _ => num 0)
  let tail := TagFresh.tail (num 0 : M)
  let z := code m tail b r
  have held : sat (ext z ρ) (data f o).old :=
    (TagFresh.oldAt f o ρ p hp c (pair (num 1) (pair b r))).mpr pos
  have mark : sat (ext m (ext z ρ)) positive :=
    (positive_spec ρ m z).mpr ⟨tail,pair (num 1) (pair b r),rfl⟩
  have good : anchored f o ρ b := ⟨u,kept u hit,hu⟩
  refine ⟨m,b,r,held,kept u hit,fun x => ?_⟩
  refine (composite f o T ρ x m tail b r held good).trans ?_
  constructor
  · rintro ⟨_,hb,hr⟩
    obtain ⟨a₁,s₁⟩ := (B x).mp hb
    obtain ⟨a₂,s₂⟩ := (W x).mp hr
    exact ⟨(A x).mpr ⟨a₁,a₂⟩,(S x).mpr ⟨s₁,s₂⟩⟩
  · rintro ⟨ha,hs⟩
    obtain ⟨a₁,a₂⟩ := (A x).mp ha
    obtain ⟨s₁,s₂⟩ := (S x).mp hs
    exact ⟨(d.range_spec ρ x z).mpr ⟨m,mark,bound x ha⟩,
      (B x).mpr ⟨a₁,s₁⟩,(W x).mpr ⟨a₂,s₂⟩⟩

/-- The representative uses the marker bound for a itself. It may
exceed p. A final coordinate of zero puts the label in the copy.
Thus the intersection retains inputs outside the copy as well.
The old bit u comes from the left row before the union. -/
theorem intersection (ρ : Fin 8 → M) (p : M) (hp : sat (ext p ρ) (first path))
    (pos : lt (num 0) p) (a s : M) (ha : TagCut.prior f o ρ a) :
    ∃ m b r u,
      let z := code m (TagFresh.tail (num 0 : M)) b r
      TagCut.prior f o ρ z ∧ TagCut.prior f o ρ u ∧ bit b u ∧
      (∀ x, sat (ext x (ext a ρ)) (result f o T).edge → GuardCut.edge f o ρ x u) ∧
      ∀ x, sat (ext x (ext z ρ)) (result f o T).edge ↔
        sat (ext x (ext a ρ)) (result f o T).edge ∧
        sat (ext x (ext s ρ)) (result f o T).edge := by
  obtain ⟨b₁,r₁,valid,A⟩ := classify f o T ρ a
  obtain ⟨u,hit,hu⟩ := valid ha
  obtain ⟨m,b,r,held,kept,H⟩ := mergeAt f o T ρ p hp pos a s b₁ r₁ u hu hit A
  refine ⟨m,b,r,u,held,hu,kept,?_,H⟩
  intro x h
  exact (GuardCut.old f o T ρ x u hu).mp (((A x).mp h).1 u hit)

/-- When the left parent has no composite tag, the new mask stores
that very label. Its membership in a specified arithmetic level
therefore bounds the result without enumerating the other bits. -/
theorem below (ρ : Fin 8 → M) (p : M) (hp : sat (ext p ρ) (first path))
    (pos : lt (num 0) p) (a s : M) (ha : TagCut.prior f o ρ a)
    (off : ∀ m tail b r, a ≠ code m tail b r) :
    ∃ m b r,
      let z := code m (TagFresh.tail (num 0 : M)) b r
      TagCut.prior f o ρ z ∧ bit b a ∧
      ∀ x, sat (ext x (ext z ρ)) (result f o T).edge ↔
        sat (ext x (ext a ρ)) (result f o T).edge ∧
        sat (ext x (ext s ρ)) (result f o T).edge := by
  let d := base f o T
  have no : ¬ active f o ρ a := by
    rintro ⟨_,m,tail,b,r,h,_⟩
    exact off m tail b r h
  obtain ⟨b,hit,one⟩ := oneBit d.edge ρ a
  apply mergeAt f o T ρ p hp pos a s b (num 0) a ha hit
  intro x
  exact (primitive f o T ρ x a no).trans
    ((one x).symm.trans (and_iff_left (LabelCollect.empty d.range ρ x)).symm)

open LTF.L1
open LTF.L1.Rows (pop)
variable (lower upper : Form 9) (sim : Form 10)

/-- Literal R04 on the extended levels with the composite reader. -/
theorem cut (ρ : Fin 8 → M) (p : M) (hp : sat (ext p ρ) (first path))
    (pos : lt (num 0) p) :
    sat ρ (Rows.cut (GuardCut.extended f (combine f o T) T lower upper sim)) := by
  simp only [Rows.cut,sat,sat_ex,sat_and,sat_iff,atUn 1,atUn 3,atRel 4,
    pop 0,pop 1,pop 2,pop 3]
  intro a ha s
  have held := (TagCut.namedOld f (combine f o T) T lower upper sim ρ a).mp ha
  obtain ⟨m,b,r,_,hz,_,_,_,H⟩ := intersection f o T ρ p hp pos a s held
  let z := code m (TagFresh.tail (num 0 : M)) b r
  exact ⟨z,(TagCut.namedOld f (combine f o T) T lower upper sim ρ z).mpr hz,H⟩

/-- The actual PA sequent has only a positive first marker as its
additional geometric input. -/
theorem cutPA {Γ : Context 8}
    (marker : Proof Γ (.ex (.and (first path) (.lt (.num 0) (.var 0))))) :
    Proof Γ (Rows.cut (GuardCut.extended f (combine f o T) T lower upper sim)) := by
  apply I.consequence
  intro N _ _ ρ ctx
  obtain ⟨p,h⟩ := (sat_ex ..).mp (soundCtx marker ρ ctx)
  obtain ⟨hp,pos⟩ := (sat_and ..).mp h
  exact cut f o T lower upper sim ρ p hp pos

/-- For a fixed T, the returned row is computed on the old
component of the composite reader. No cut proof is an input. -/
theorem rows (ρ : Fin 8 → M)
    (tr : sat ρ D.Internal.Supply.trial5.lift.lift.lift)
    (p : M) (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p) :
    TagTest.Rows (TagCut.prior f (combine f o T) ρ) (GuardCut.edge f (combine f o T) ρ)
      (TagCut.guarded f (combine f o T) T ρ) := by
  let yes : Form 9 := .eq (.var 0) (.var 0)
  let eqv : Form 10 := .eq (.var 0) (.var 1)
  exact GuardCut.fromCut f (combine f o T) T yes yes eqv ρ tr
    (cut f o T yes yes eqv ρ p hp pos)

#print axioms originalOfNotActive
#print axioms original
#print axioms composite
#print axioms classify
#print axioms subrow
#print axioms below
#print axioms intersection
#print axioms cut
#print axioms cutPA
#print axioms rows
end LTF.TOP2.Intersections
