import LTF.B.FromTape.WitnessNormalScopeIndex

/-! The order and limit builders share their constructor comparisons. -/
namespace LTF.B.FromTape.Body.Normal.Indexed
open LaverReflection (T inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

def subset (a b n : Nat) :=
  all n (imp (mem n a) (mem n b))

def transitive (a n : Nat) :=
  all n (imp (mem n a) (subset n a (n+1)))

def ordinal (a n : Nat) :=
  conj (transitive a n)
    (conj (all n (imp (mem n a) (transitive n (n+1))))
      (all n (imp (mem n a)
        (all (n+1) (imp (mem (n+1) a)
          (imp (neg (mem n (n+1)))
            (imp (neg (eq n (n+1))) (mem (n+1) n))))))))

def limit (a n : Nat) :=
  conj (ordinal a n) (conj (neg (empty a n))
    (all n (imp (mem n a)
      (ex (n+1) (conj (mem (n+1) a) (mem n (n+1)))))))

theorem subsetRead {a b : T} (A : Name a) (B : Name b)
    (i : T) (I : Name i) :
    (kit.onS A (fun _ X => kit.mem X B) i I).val =
      subset A.val B.val I.val := rfl

theorem transitiveRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.onS A (fun _ X => kit.onS X (fun _ Y => kit.mem Y A)) i I).val =
      transitive A.val I.val := rfl

theorem ordinalRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.ord A i I).val = ordinal A.val I.val := by
  change conj
    (kit.onS A (fun _ X => kit.onS X (fun _ Y => kit.mem Y A)) i I).val
    (conj (all I.val (imp (mem I.val A.val)
      (kit.onS I (fun _ X => kit.onS X (fun _ Y => kit.mem Y I))
        (inc i) (next I)).val))
      (all I.val (imp (mem I.val A.val)
        (all (I.val+1) (imp (mem (I.val+1) A.val)
          (imp (neg (mem I.val (I.val+1)))
            (imp (neg (eq I.val (I.val+1))) (mem (I.val+1) I.val)))))))) = _
  rw [transitiveRead,transitiveRead]
  rfl

theorem limitRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.lim A i I).val = limit A.val I.val := by
  change conj (kit.ord A i I).val (conj (neg (kit.fin 0 A i I).val)
    (all I.val (imp (mem I.val A.val)
      (ex (I.val+1) (conj (mem (I.val+1) A.val) (mem I.val (I.val+1))))))) = _
  rw [ordinalRead,emptyRead]
  rfl

theorem subsetIndices {σ τ : Nat → Nat} {a b c d n m : Nat}
    (ha : a < n) (hb : b < n) (hc : c < m) (hd : d < m)
    (first : σ a = τ c) (second : σ b = τ d) :
    indices σ (subset a b n) = indices τ (subset c d m) := by
  unfold subset
  apply allIndices
  apply impIndices
  · exact memIndices (newName n m σ τ) (oldName ha hc first)
  · exact memIndices (newName n m σ τ) (oldName hb hd second)

theorem transitiveIndices {σ τ : Nat → Nat} {a b n m : Nat}
    (ha : a < n) (hb : b < m) (same : σ a = τ b) :
    indices σ (transitive a n) = indices τ (transitive b m) := by
  unfold transitive
  apply allIndices
  apply impIndices
  · exact memIndices (newName n m σ τ) (oldName ha hb same)
  · exact subsetIndices
      (by omega) (by omega) (by omega) (by omega)
      (newName n m σ τ) (oldName ha hb same)

theorem ordinalIndices {σ τ : Nat → Nat} {a b n m : Nat}
    (ha : a < n) (hb : b < m) (same : σ a = τ b) :
    indices σ (ordinal a n) = indices τ (ordinal b m) := by
  unfold ordinal
  apply conjIndices
  · exact transitiveIndices ha hb same
  · apply conjIndices
    · apply allIndices
      apply impIndices
      · exact memIndices (newName n m σ τ) (oldName ha hb same)
      · exact transitiveIndices (Nat.lt_succ_self n) (Nat.lt_succ_self m)
          (newName n m σ τ)
    · apply allIndices
      apply impIndices
      · exact memIndices (freshAt n m σ τ 1 0 (by decide)) (oldAt ha hb same 1)
      · apply allIndices
        apply impIndices
        · exact memIndices (freshAt n m σ τ 2 1 (by decide)) (oldAt ha hb same 2)
        · apply impIndices
          · exact negIndices (memIndices (freshAt n m σ τ 2 0 (by decide))
              (freshAt n m σ τ 2 1 (by decide)))
          · apply impIndices
            · exact negIndices (eqIndices (freshAt n m σ τ 2 0 (by decide))
                (freshAt n m σ τ 2 1 (by decide)))
            · exact memIndices (freshAt n m σ τ 2 1 (by decide))
                (freshAt n m σ τ 2 0 (by decide))

theorem limitIndices {σ τ : Nat → Nat} {a b n m : Nat}
    (ha : a < n) (hb : b < m) (same : σ a = τ b) :
    indices σ (limit a n) = indices τ (limit b m) := by
  unfold limit
  apply conjIndices
  · exact ordinalIndices ha hb same
  · apply conjIndices
    · exact negIndices (emptyIndices ha hb same)
    · apply allIndices
      apply impIndices
      · exact memIndices (freshAt n m σ τ 1 0 (by decide)) (oldAt ha hb same 1)
      · apply exIndices
        apply conjIndices
        · exact memIndices (freshAt n m σ τ 2 1 (by decide)) (oldAt ha hb same 2)
        · exact memIndices (freshAt n m σ τ 2 0 (by decide))
            (freshAt n m σ τ 2 1 (by decide))

#print axioms ordinalRead
#print axioms limitRead
#print axioms ordinalIndices
#print axioms limitIndices
end LTF.B.FromTape.Body.Normal.Indexed
