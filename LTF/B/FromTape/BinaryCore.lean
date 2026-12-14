import LTF.B.FromTape.NaturalValue
import LTF.B.FromTape.WalkScope
import LTF.B.FromTape.QuantifiedViews
import LTF.B.FromTape.Slots

/-! The comparison needed for each arithmetic graph has two natural
arguments and no variables from the surrounding arithmetic formula.
The common result name is chosen before the argument names. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal member impS negS allS andS exS)
open Translate (loc high opAt)
open Translate.Graph (binaryValue)
open Natural (localized)
open MatrixEnv (Bi)
open Change (Result diff)
open Fresh (Shift)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M]

namespace Binary

def NatBinary (src : M → M → M → M → M) (dst : B.ArithGraph.Ternary) :=
  ∀ d z j y f g p q, Paired.Room d z j y →
    NaturalValue d (S z) j f p → NaturalValue d (S (S z)) (S j) g q →
    NaturalValue d z y (binaryValue src z f g) (opAt dst j (high y) p q)

def Output (C z a b : M) := Bi C a b ∧ Under C a (localized z)
def placed (dst : B.ArithGraph.Ternary) (x y z : M) :=
  loc 0 x (loc 1 y (loc 2 z (Slots.code dst)))

structure Law (src : M → M → M → M → M) (dst : B.ArithGraph.Ternary) : Prop where
  formed : ∀ x y z a, Formed (src x y z a)
  move : ∀ {i t x y z u v w a}, lt i a → Source.Change i t x u →
    Source.Change i t y v → Source.Change i t z w →
    Result i t (src x y z a) (src u v w a)
  quiet : ∀ {i x y z a}, x ≠ i → y ≠ i → z ≠ i → Stable i (src x y z a)
  compare : ∀ old z x y b c d, lt (src (S old) (S (S old)) old (S (S (S old)))) z →
    lt (Slots.code dst) z → lt (num 7) z → lt z x → lt x y →
    Shift (num 2) z (Slots.code dst) b → Shift (num 0) x b c → Shift (num 1) y c d →
    Output (andS (localized x) (localized y)) z (src x y z (S (S (S old)))) (placed dst x y z)

variable [IsPA M] {C a b c d f g p q i j t x y z : M}

private theorem applyProof {Γ : List M} (h : Implies a b) (p : Local Γ a) : Local Γ b :=
  .mp (.leaf (Syntax.imp h.1 h.2.1) h.2.2) p

private theorem splitPair {Γ : List M} (p : Local Γ (andS a b)) :
    Local Γ a ∧ Local Γ b := by
  have ⟨wa,wn⟩ := children (Bottom.inner p.form)
  have wb := Bottom.inner wn
  constructor
  · have k : Local (negS a :: Γ) (impS a (negS b)) :=
      Local.discharge wa (Local.explode wa wn (.weak _ (.hyp (Syntax.neg wa))) (.hyp wa))
    exact Local.indirect wa k (.weak _ p)
  · have k : Local (negS b :: Γ) (impS a (negS b)) :=
      Local.discharge wa (.weak _ (.hyp wn))
    exact Local.indirect wb k (.weak _ p)

private theorem together (h : Under C f p) (k : Under C g q)
    (hx : Under C f i) (hy : Under C g j) (w : Under (andS i j) a b) :
    Under C (andS f (andS g a)) (andS p (andS q b)) := by
  have ⟨wf,wp⟩ := children h.2.1
  have ⟨wg,wq⟩ := children k.2.1
  have ⟨wa,wb⟩ := children w.2.1
  have s := Syntax.conj wf (Syntax.conj wg wa)
  have t := Syntax.conj wp (Syntax.conj wq wb)
  have r : Local [andS f (andS g a),C] C := .weak _ (.hyp h.1)
  have ⟨u,v⟩ := splitPair (show Local [andS f (andS g a),C] (andS f (andS g a)) from .hyp s)
  have ⟨l,m⟩ := splitPair v
  have e := (Local.mp (applyProof hx r) u).combine (Local.mp (applyProof hy r) l)
  have out := (Local.mp (applyProof h r) u).combine
    ((Local.mp (applyProof k r) l).combine (Local.mp (applyProof w e) m))
  exact ⟨h.1,Syntax.imp s t,(Local.discharge h.1 (Local.discharge s out)).closed⟩

private theorem via (h : Under C a b) (k : Under C b c) : Under C a c := by
  have wa := (children h.2.1).1
  have wc := (children k.2.1).2
  have r : Local [a,C] C := .weak _ (.hyp h.1)
  have p := Local.mp (applyProof k r) (Local.mp (applyProof h r) (.hyp wa))
  exact ⟨h.1,Syntax.imp wa wc,(Local.discharge h.1 (Local.discharge wa p)).closed⟩

private theorem consequence (hx : Under C f i) (hy : Under C g j)
    (w : Under (andS i j) a b) : Under C (andS f (andS g a)) b := by
  have wf := (children hx.2.1).1
  have wg := (children hy.2.1).1
  have ⟨wa,wb⟩ := children w.2.1
  have s := Syntax.conj wf (Syntax.conj wg wa)
  have r : Local [andS f (andS g a),C] C := .weak _ (.hyp hx.1)
  have ⟨u,v⟩ := splitPair (show Local [andS f (andS g a),C] (andS f (andS g a)) from .hyp s)
  have ⟨l,m⟩ := splitPair v
  have e := (Local.mp (applyProof hx r) u).combine (Local.mp (applyProof hy r) l)
  exact ⟨hx.1,Syntax.imp s wb,
    (Local.discharge hx.1 (Local.discharge s (.mp (applyProof w e) m))).closed⟩

theorem operands (h : Output C x f p) (k : Output C y g q)
    (w : Output (andS (localized x) (localized y)) z a b) :
    Output C z (andS f (andS g a)) (andS p (andS q b)) :=
  ⟨⟨together h.1.1 k.1.1 h.2 k.2 w.1.1,
    together h.1.2 k.1.2 (via h.1.2 h.2) (via k.1.2 k.2) w.1.2⟩,
    consequence h.2 k.2 w.2⟩

private theorem exParts (h : lt (exS x a) t) : x ≠ t ∧ lt (negS a) t ∧ lt a t := by
  have t₁ : lt (allS x (negS a)) t := lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h
  have t₂ : lt (negS a) t :=
    lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) t₁
  exact ⟨diff (lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) t₁),t₂,
    lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) t₂⟩

/-- The same witness discharges both the equivalence and the proof
that the result is natural. The name may exceed an arbitrary bound. -/
theorem close (limit : M) (wa : Formed a) (wb : Formed b)
    (go : ∀ t r w, lt C t → lt limit t → Shift x t a r → Shift y t b w → Output C z r w) :
    Output C z (exS x a) (exS y b) := by
  let t := pair (pair C limit) (pair (negS (localized z)) (pair (exS x a) (exS y b)))
  have fc : lt C t := lt_trans (fst_lt_pair _ _) (fst_lt_pair _ _)
  have low : lt limit t := lt_trans (snd_lt_pair _ _) (fst_lt_pair _ _)
  have fresh : lt (negS (localized z)) t := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
  have both : lt (pair (exS x a) (exS y b)) t := lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _)
  have sa := lt_trans (fst_lt_pair _ _) both
  have sb := lt_trans (snd_lt_pair _ _) both
  obtain ⟨ne,sn,si⟩ := exParts sa
  obtain ⟨r,p⟩ := Fresh.openAt x wa si
  obtain ⟨w,q⟩ := Fresh.openAt y wb (exParts sb).2.2
  obtain ⟨bi,natural⟩ := go t r w fc low p q
  exact ⟨bi.exAt p q fc sa sb,eliminateOpened natural (p.neg sn) ne fc fresh⟩

#check close
#print axioms close
end Binary
end LTF.B.FromTape.Witness.Walk
