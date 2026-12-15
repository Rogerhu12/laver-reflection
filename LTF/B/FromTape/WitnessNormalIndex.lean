import LTF.B.FromTape.WitnessNormal
import LTF.B.FromTape.WitnessIndex

/-! Read the small normal builders into explicit Formula constructors.
Index comparisons then reuse the constituent proofs and do not select
subtrees from a previously indexed whole formula. -/
namespace LTF.B.FromTape.Body.Normal.Indexed
open LaverReflection (T N inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

def empty (a n : Nat) := all n (neg (mem n a))

def successor (a b n : Nat) :=
  all n (iff (mem n b) (imp (neg (mem n a)) (eq n a)))

def inductiveSet (a n : Nat) :=
  conj (ex n (conj (mem n a) (empty n (n+1))))
    (all n (imp (mem n a)
      (ex (n+1) (conj (mem (n+1) a) (successor n (n+1) (n+2))))))

def natural (a n : Nat) :=
  all n (imp (inductiveSet n (n+1)) (mem a n))

def omega (a n : Nat) :=
  all n (iff (mem n a) (natural n (n+1)))

theorem emptyRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.fin 0 A i I).val = empty A.val I.val := rfl

theorem successorRead {a b : T} (A : Name a) (B : Name b)
    (i : T) (I : Name i) :
    (kit.succ A B i I).val = successor A.val B.val I.val := rfl

theorem inductiveRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.ind A i I).val = inductiveSet A.val I.val := by
  change conj (ex I.val (conj (mem I.val A.val) (empty I.val (I.val+1))))
    (all I.val (imp (mem I.val A.val)
      (ex (I.val+1) (conj (mem (I.val+1) A.val)
        (kit.succ I (next I) (inc (inc i)) (next (next I))).val)))) = _
  rw [successorRead]
  rfl

theorem naturalRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.natural A i I).val = natural A.val I.val := by
  change all I.val (imp (kit.ind I (inc i) (next I)).val
    (mem A.val I.val)) = _
  rw [inductiveRead]
  rfl

theorem omegaRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.omegaSet A i I).val = omega A.val I.val := by
  change all I.val (iff (mem I.val A.val)
    (kit.natural I (inc i) (next I)).val) = _
  rw [naturalRead]
  rfl

private theorem binaryCongr {a b c d : Formula}
    (f : Formula → Formula → Formula) (left : a = b) (right : c = d) :
    f a c = f b d := by
  cases left
  cases right
  rfl

theorem eqIndices {σ τ : Nat → Nat} {a b c d : Nat}
    (first : σ a = τ c) (second : σ b = τ d) :
    indices σ (eq a b) = indices τ (eq c d) := by
  change eq (σ a) (σ b) = eq (τ c) (τ d)
  rw [first,second]

theorem memIndices {σ τ : Nat → Nat} {a b c d : Nat}
    (first : σ a = τ c) (second : σ b = τ d) :
    indices σ (mem a b) = indices τ (mem c d) := by
  change mem (σ a) (σ b) = mem (τ c) (τ d)
  rw [first,second]

theorem negIndices {σ τ : Nat → Nat} {p q : Formula}
    (h : indices σ p = indices τ q) :
    indices σ (neg p) = indices τ (neg q) := congrArg neg h

theorem impIndices {σ τ : Nat → Nat} {p q r s : Formula}
    (first : indices σ p = indices τ q) (second : indices σ r = indices τ s) :
    indices σ (imp p r) = indices τ (imp q s) := binaryCongr imp first second

theorem conjIndices {σ τ : Nat → Nat} {p q r s : Formula}
    (first : indices σ p = indices τ q) (second : indices σ r = indices τ s) :
    indices σ (conj p r) = indices τ (conj q s) :=
  negIndices (impIndices first (negIndices second))

theorem iffIndices {σ τ : Nat → Nat} {p q r s : Formula}
    (first : indices σ p = indices τ q) (second : indices σ r = indices τ s) :
    indices σ (iff p r) = indices τ (iff q s) :=
  conjIndices (impIndices first second) (impIndices second first)

theorem allIndices {σ τ : Nat → Nat} {n m : Nat} {p q : Formula}
    (h : indices (atBinder n σ) p = indices (atBinder m τ) q) :
    indices σ (all n p) = indices τ (all m q) := congrArg (all 0) h

theorem exIndices {σ τ : Nat → Nat} {n m : Nat} {p q : Formula}
    (h : indices (atBinder n σ) p = indices (atBinder m τ) q) :
    indices σ (ex n p) = indices τ (ex m q) :=
  negIndices (allIndices (negIndices h))

theorem oldName {σ τ : Nat → Nat} {a b n m : Nat}
    (ha : a < n) (hb : b < m) (same : σ a = τ b) :
    atBinder n σ a = atBinder m τ b := by
  simp only [atBinder,if_neg (Nat.ne_of_lt ha),if_neg (Nat.ne_of_lt hb)]
  exact congrArg (fun v : Nat => v+1) same

theorem newName (n m : Nat) (σ τ : Nat → Nat) :
    atBinder n σ n = atBinder m τ m := by
  simp [atBinder]

theorem emptyIndices {σ τ : Nat → Nat} {a b n m : Nat}
    (ha : a < n) (hb : b < m) (same : σ a = τ b) :
    indices σ (empty a n) = indices τ (empty b m) := by
  unfold empty
  apply allIndices
  apply negIndices
  exact memIndices (newName n m σ τ) (oldName ha hb same)

theorem successorIndices {σ τ : Nat → Nat} {a b c d n m : Nat}
    (ha : a < n) (hb : b < n) (hc : c < m) (hd : d < m)
    (first : σ a = τ c) (second : σ b = τ d) :
    indices σ (successor a b n) = indices τ (successor c d m) := by
  unfold successor
  apply allIndices
  apply iffIndices
  · exact memIndices (newName n m σ τ) (oldName hb hd second)
  · apply impIndices
    · exact negIndices (memIndices (newName n m σ τ) (oldName ha hc first))
    · exact eqIndices (newName n m σ τ) (oldName ha hc first)

theorem inductiveIndices {σ τ : Nat → Nat} {a b n m : Nat}
    (ha : a < n) (hb : b < m) (same : σ a = τ b) :
    indices σ (inductiveSet a n) = indices τ (inductiveSet b m) := by
  have fresh := newName n m σ τ
  have old := oldName ha hb same
  unfold inductiveSet
  apply conjIndices
  · apply exIndices
    apply conjIndices
    · exact memIndices fresh old
    · exact emptyIndices (Nat.lt_succ_self n) (Nat.lt_succ_self m) fresh
  · apply allIndices
    apply impIndices
    · exact memIndices fresh old
    · apply exIndices
      apply conjIndices
      · exact memIndices
          (newName (n+1) (m+1) (atBinder n σ) (atBinder m τ))
          (oldName (by omega : a < n+1) (by omega : b < m+1) old)
      · exact successorIndices
          (a := n) (b := n+1) (c := m) (d := m+1) (n := n+2) (m := m+2)
          (by omega) (by omega) (by omega) (by omega)
          (oldName (Nat.lt_succ_self n) (Nat.lt_succ_self m) fresh)
          (newName (n+1) (m+1) (atBinder n σ) (atBinder m τ))

theorem naturalIndices {σ τ : Nat → Nat} {a b n m : Nat}
    (ha : a < n) (hb : b < m) (same : σ a = τ b) :
    indices σ (natural a n) = indices τ (natural b m) := by
  unfold natural
  apply allIndices
  apply impIndices
  · exact inductiveIndices (Nat.lt_succ_self n) (Nat.lt_succ_self m)
      (newName n m σ τ)
  · exact memIndices (oldName ha hb same) (newName n m σ τ)

theorem omegaIndices {σ τ : Nat → Nat} {a b n m : Nat}
    (ha : a < n) (hb : b < m) (same : σ a = τ b) :
    indices σ (omega a n) = indices τ (omega b m) := by
  unfold omega
  apply allIndices
  apply iffIndices
  · exact memIndices (newName n m σ τ) (oldName ha hb same)
  · exact naturalIndices (Nat.lt_succ_self n) (Nat.lt_succ_self m)
      (newName n m σ τ)

#print axioms omegaRead
#print axioms omegaIndices
end LTF.B.FromTape.Body.Normal.Indexed
