import LTF.B.FromTape.WitnessNormalScopeIndex
import LTF.B.FromTape.OperationIndex

/-! Small named syntax for the independent function builders.
Every read lemma stops at a previously proved child constructor.
The comparison retains the independent uniqueness equality Y = U. -/
namespace LTF.B.FromTape.Body.Normal.Indexed
open LaverReflection (T N inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

def pair (p x y n : Nat) := LTF.UD1.GraphForm.db n p x y
def ordered (p x y n : Nat) := LTF.UD1.GraphForm.op n p x y
def entry (f x y n : Nat) := LTF.UD1.GraphForm.entry n f x y

def functionGraph (f d n : Nat) :=
  all n (imp (mem n f)
    (ex (n+1) (conj (mem (n+1) d)
      (ex (n+2) (ordered n (n+1) (n+2) (n+3))))))

def functionSingle (f d n : Nat) :=
  all n (imp (mem n d)
    (ex (n+1) (conj (entry f n (n+1) (n+2))
      (all (n+2) (imp (entry f n (n+2) (n+3)) (eq (n+1) (n+2)))))))

def function (f d n : Nat) :=
  conj (functionGraph f d n) (functionSingle f d n)

def mappingRange (f r n : Nat) :=
  all n (all (n+1) (imp (entry f n (n+1) (n+2)) (mem (n+1) r)))

def mapping (f d r n : Nat) :=
  conj (function f d n) (mappingRange f r n)

theorem pairRead {p x y : T} (P : Name p) (X : Name x) (Y : Name y)
    (i : T) (I : Name i) :
    (kit.pr P X Y i I).val = pair P.val X.val Y.val I.val := rfl

theorem orderedRead {p x y : T} (P : Name p) (X : Name x) (Y : Name y)
    (i : T) (I : Name i) :
    (kit.op P X Y i I).val = ordered P.val X.val Y.val I.val := by
  change ex I.val (ex (I.val+1)
    (conj (kit.pr I X X (inc (inc i)) (next (next I))).val
      (conj (kit.pr (next I) X Y (inc (inc i)) (next (next I))).val
        (kit.pr P I (next I) (inc (inc i)) (next (next I))).val))) = _
  simp only [pairRead]
  rfl

theorem entryRead {f x y : T} (F : Name f) (X : Name x) (Y : Name y)
    (i : T) (I : Name i) :
    (kit.entry F X Y i I).val = entry F.val X.val Y.val I.val := by
  change ex I.val (conj (mem I.val F.val)
    (kit.op I X Y (inc i) (next I)).val) = _
  rw [orderedRead]
  rfl

theorem functionRead {f d : T} (F : Name f) (D : Name d)
    (i : T) (I : Name i) :
    (kit.func F D i I).val = function F.val D.val I.val := by
  change conj
    (all I.val (imp (mem I.val F.val)
      (ex (I.val+1) (conj (mem (I.val+1) D.val)
        (ex (I.val+2)
          (kit.op I (next I) (next (next I))
            (inc (inc (inc i))) (next (next (next I)))).val)))))
    (all I.val (imp (mem I.val D.val)
      (ex (I.val+1) (conj
        (kit.entry F I (next I) (inc (inc i)) (next (next I))).val
        (all (I.val+2) (imp
          (kit.entry F I (next (next I))
            (inc (inc (inc i))) (next (next (next I)))).val
          (eq (I.val+1) (I.val+2)))))))) = _
  simp only [orderedRead,entryRead]
  rfl

theorem mappingRead {f d r : T} (F : Name f) (D : Name d) (R : Name r)
    (i : T) (I : Name i) :
    (kit.map F D R i I).val = mapping F.val D.val R.val I.val := by
  change conj (kit.func F D i I).val
    (all I.val (all (I.val+1) (imp
      (kit.entry F I (next I) (inc (inc i)) (next (next I))).val
      (mem (I.val+1) R.val)))) = _
  rw [functionRead,entryRead]
  rfl

theorem pairIndices {σ τ : Nat → Nat} {p x y p' x' y' n m : Nat}
    (hp : p < n) (hx : x < n) (hy : y < n)
    (hp' : p' < m) (hx' : x' < m) (hy' : y' < m)
    (sameP : σ p = τ p') (sameX : σ x = τ x') (sameY : σ y = τ y') :
    indices σ (pair p x y n) = indices τ (pair p' x' y' m) :=
  LTF.B.FromTape.OperationIndex.doubletonForm
    (⟨p,hp⟩ : Fin n) ⟨x,hx⟩ ⟨y,hy⟩
    (⟨p',hp'⟩ : Fin m) ⟨x',hx'⟩ ⟨y',hy'⟩ σ τ sameP sameX sameY

theorem orderedIndices {σ τ : Nat → Nat} {p x y p' x' y' n m : Nat}
    (hp : p < n) (hx : x < n) (hy : y < n)
    (hp' : p' < m) (hx' : x' < m) (hy' : y' < m)
    (sameP : σ p = τ p') (sameX : σ x = τ x') (sameY : σ y = τ y') :
    indices σ (ordered p x y n) = indices τ (ordered p' x' y' m) :=
  LTF.B.FromTape.OperationIndex.orderedPairForm
    (⟨p,hp⟩ : Fin n) ⟨x,hx⟩ ⟨y,hy⟩
    (⟨p',hp'⟩ : Fin m) ⟨x',hx'⟩ ⟨y',hy'⟩ σ τ sameP sameX sameY

theorem entryIndices {σ τ : Nat → Nat} {f x y f' x' y' n m : Nat}
    (hf : f < n) (hx : x < n) (hy : y < n)
    (hf' : f' < m) (hx' : x' < m) (hy' : y' < m)
    (sameF : σ f = τ f') (sameX : σ x = τ x') (sameY : σ y = τ y') :
    indices σ (entry f x y n) = indices τ (entry f' x' y' m) :=
  LTF.B.FromTape.OperationIndex.entryForm
    (⟨f,hf⟩ : Fin n) ⟨x,hx⟩ ⟨y,hy⟩
    (⟨f',hf'⟩ : Fin m) ⟨x',hx'⟩ ⟨y',hy'⟩ σ τ sameF sameX sameY

theorem functionGraphIndices {σ τ : Nat → Nat} {f d f' d' n m : Nat}
    (hf : f < n) (hd : d < n) (hf' : f' < m) (hd' : d' < m)
    (sameF : σ f = τ f') (sameD : σ d = τ d') :
    indices σ (functionGraph f d n) = indices τ (functionGraph f' d' m) := by
  unfold functionGraph
  apply allIndices
  apply impIndices
  · exact memIndices (freshAt n m σ τ 1 0 (by decide)) (oldAt hf hf' sameF 1)
  · apply exIndices
    apply conjIndices
    · exact memIndices (freshAt n m σ τ 2 1 (by decide)) (oldAt hd hd' sameD 2)
    · apply exIndices
      exact orderedIndices
        (p := n) (x := n+1) (y := n+2) (p' := m) (x' := m+1) (y' := m+2)
        (n := n+3) (m := m+3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (freshAt n m σ τ 3 0 (by decide))
        (freshAt n m σ τ 3 1 (by decide))
        (freshAt n m σ τ 3 2 (by decide))

theorem functionSingleIndices {σ τ : Nat → Nat} {f d f' d' n m : Nat}
    (hf : f < n) (hd : d < n) (hf' : f' < m) (hd' : d' < m)
    (sameF : σ f = τ f') (sameD : σ d = τ d') :
    indices σ (functionSingle f d n) = indices τ (functionSingle f' d' m) := by
  unfold functionSingle
  apply allIndices
  apply impIndices
  · exact memIndices (freshAt n m σ τ 1 0 (by decide)) (oldAt hd hd' sameD 1)
  · apply exIndices
    apply conjIndices
    · exact entryIndices
        (f := f) (x := n) (y := n+1) (f' := f') (x' := m) (y' := m+1)
        (n := n+2) (m := m+2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (oldAt hf hf' sameF 2)
        (freshAt n m σ τ 2 0 (by decide))
        (freshAt n m σ τ 2 1 (by decide))
    · apply allIndices
      apply impIndices
      · exact entryIndices
          (f := f) (x := n) (y := n+2) (f' := f') (x' := m) (y' := m+2)
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt hf hf' sameF 3)
          (freshAt n m σ τ 3 0 (by decide))
          (freshAt n m σ τ 3 2 (by decide))
      · exact eqIndices (freshAt n m σ τ 3 1 (by decide))
          (freshAt n m σ τ 3 2 (by decide))

theorem functionIndices {σ τ : Nat → Nat} {f d f' d' n m : Nat}
    (hf : f < n) (hd : d < n) (hf' : f' < m) (hd' : d' < m)
    (sameF : σ f = τ f') (sameD : σ d = τ d') :
    indices σ (function f d n) = indices τ (function f' d' m) :=
  conjIndices (functionGraphIndices hf hd hf' hd' sameF sameD)
    (functionSingleIndices hf hd hf' hd' sameF sameD)

theorem mappingRangeIndices {σ τ : Nat → Nat} {f r f' r' n m : Nat}
    (hf : f < n) (hr : r < n) (hf' : f' < m) (hr' : r' < m)
    (sameF : σ f = τ f') (sameR : σ r = τ r') :
    indices σ (mappingRange f r n) = indices τ (mappingRange f' r' m) := by
  unfold mappingRange
  apply allIndices
  apply allIndices
  apply impIndices
  · exact entryIndices
      (f := f) (x := n) (y := n+1) (f' := f') (x' := m) (y' := m+1)
      (n := n+2) (m := m+2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (oldAt hf hf' sameF 2)
      (freshAt n m σ τ 2 0 (by decide))
      (freshAt n m σ τ 2 1 (by decide))
  · exact memIndices (freshAt n m σ τ 2 1 (by decide)) (oldAt hr hr' sameR 2)

theorem mappingIndices {σ τ : Nat → Nat} {f d r f' d' r' n m : Nat}
    (hf : f < n) (hd : d < n) (hr : r < n)
    (hf' : f' < m) (hd' : d' < m) (hr' : r' < m)
    (sameF : σ f = τ f') (sameD : σ d = τ d') (sameR : σ r = τ r') :
    indices σ (mapping f d r n) = indices τ (mapping f' d' r' m) :=
  conjIndices (functionIndices hf hd hf' hd' sameF sameD)
    (mappingRangeIndices hf hr hf' hr' sameF sameR)

#print axioms entryRead
#print axioms functionRead
#print axioms mappingRead
#print axioms entryIndices
#print axioms functionIndices
#print axioms mappingIndices
end LTF.B.FromTape.Body.Normal.Indexed
