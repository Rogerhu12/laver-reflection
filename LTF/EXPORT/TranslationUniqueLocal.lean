import LTF.EXPORT.TranslationFunctional
import LTF.EXPORT.TranslationUniqueAtoms

/-! The zero and successor cases of functionality are proofs over
arbitrary internal output names. Both predecessor witnesses are moved
above the two outputs before the shared numeral hypothesis is used. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode
open LTF.B.FromTape.Translate
open LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M]

private theorem apart {x y : M} (h : lt x y) : x ≠ y := by
  intro e
  rw [e] at h
  exact lt_irrefl y h

theorem uniqueZero (x : Nat) (hx : x = 0 ∨ x = 1) :
    UniqueName (num x) (emptyCode (num x) : M) := by
  intro r z hr hz
  let i := S (add r z)
  have ri : lt r i := lt_of_le_of_lt (le_add_right r z) (lt_succ_self _)
  have zi : lt z i := lt_of_le_of_lt (le_add_left r z) (lt_succ_self _)
  have first := (zeroForward x r hx hr).trans
    (emptyAlpha r (S r) i (Ne.symm (apart (lt_succ_self r))) (Ne.symm (apart ri)))
  have second := (zeroForward x z hx hz).trans
    (emptyAlpha z (S z) i (Ne.symm (apart (lt_succ_self z))) (Ne.symm (apart zi)))
  exact (first.conj second).trans (emptyUnique r z i (Ne.symm (apart ri)) (Ne.symm (apart zi)))

theorem uniqueZero0 : UniqueName (num 0) (emptyCode (num 0) : M) :=
  uniqueZero 0 (.inl rfl)

theorem uniqueZero1 : UniqueName (num 1) (emptyCode (num 1) : M) :=
  uniqueZero 1 (.inr rfl)

/-- Expose one predecessor at any suitably fresh internal name. The
numeral body p is kept literally below its original y binder. -/
private theorem exposeNext {x y r u i p : M}
    (smallX : lt x (num 2)) (smallY : lt y (num 2)) (xy : x ≠ y)
    (hr : ¬ lt r (num 2)) (yu : y ≠ u) (ru : r ≠ u)
    (ix : i ≠ x) (iy : i ≠ y) (ir : i ≠ r) (iu : i ≠ u)
    (np : Named y p) :
    Implies (localize x r (nextCode y x p))
      (exAnd u (localize y u p) (Graph.succZ u r i)) := by
  have xr : x ≠ r := apart (lt_of_lt_of_le smallX (le_of_not_lt hr))
  have yr : y ≠ r := apart (lt_of_lt_of_le smallY (le_of_not_lt hr))
  have twoX : num 2 ≠ x := Ne.symm (apart smallX)
  have twoY : num 2 ≠ y := Ne.symm (apart smallY)
  have normal : Formed (exAnd y p (Graph.succZ y x i)) :=
    Formed.exAnd y np.1 (successorFormed y x i)
  have middle : Formed (exAnd y p (Graph.succZ y r i)) :=
    Formed.exAnd y np.1 (successorFormed y r i)
  have replaceOutput : Replaced (Graph.succZ y x i) x r (Graph.succZ y r i) :=
    successorReplace ix ir (.inr ⟨Ne.symm xy,rfl⟩) (.inl ⟨rfl,rfl⟩)
  have replaceBody : Replaced (exAnd y p (Graph.succZ y x i)) x r
      (exAnd y p (Graph.succZ y r i)) :=
    replaceExAnd (Ne.symm xy) yr
      (Replaced.absent (np.2.2 x xy) r) replaceOutput
  have freeBody : Absent (exAnd y p (Graph.succZ y r i)) x :=
    Absent.exAnd y (np.2.2 x xy)
      (successorAbsent y r i x (Ne.symm xy) (Ne.symm xr))
  have output := localizeOut normal middle replaceBody freeBody
  have changeWitness : Replaced (Graph.succZ u r i) u y (Graph.succZ y r i) :=
    successorReplace iu iy (.inl ⟨rfl,rfl⟩) (.inr ⟨ru,rfl⟩)
  have witness := exchangeForward yu np (successorFormed y r i)
    (successorFormed u r i) (successorSelf u r i)
    (successorAbsent u r i y (Ne.symm yu) (Ne.symm yr)) changeWitness
  have changeBound := Implies.exAnd y (Implies.refl np.1)
    (succAlpha y x (num 2) i twoY twoX iy ix)
    np.2.1 (successorSelf y x i)
  have normalize := Implies.exAnd x (Implies.refl (Formed.equal x r)) changeBound
    (Self.equal x r) (Self.exAnd y np.2.1 (successorSelf y x i))
  exact normalize.trans (output.trans witness)

/-- Existential elimination under an independent second premise. -/
private theorem eliminateLeft {a b c : M} (x : M)
    (wa : Formed a) (wb : Formed b) (wc : Formed c)
    (h : Implies (andCode a b) c) (sc : Self c)
    (fb : Absent b x) (fc : Absent c x) :
    Implies (andCode (notCode (universal x (notCode a))) b) c := by
  have body : Under b a c := (Under.ofConj wa wb h).exchange
  have lifted := body.«exists» x sc fb
  have collapse := Under.ofImplies wb (Implies.exElim x (Implies.refl wc) fc)
  exact (lifted.trans collapse).exchange.toConj

private theorem predecessorComparison {y p r z u v i : M}
    (np : Named y p) (unique : UniqueName y p)
    (hu : ¬ lt u (num 2)) (hv : ¬ lt v (num 2))
    (ru : r ≠ u) (iu : i ≠ u) (iv : i ≠ v)
    (ir : i ≠ r) (iz : i ≠ z) :
    Implies (andCode
      (andCode (localize y u p) (Graph.succZ u r i))
      (andCode (localize y v p) (Graph.succZ v z i))) (eqCode r z) := by
  have wu : Formed (localize y u p) := (localizeNamed np).1
  have wv : Formed (localize y v p) := (localizeNamed np).1
  have wl := successorFormed u r i
  have wr := successorFormed v z i
  have left := Implies.left (wu.conj wl) (wv.conj wr)
  have right := Implies.right (wu.conj wl) (wv.conj wr)
  have eq := ((left.trans (Implies.left wu wl)).pair
    (right.trans (Implies.left wv wr))).trans (unique u v hu hv)
  have successor := left.trans (Implies.right wu wl)
  have replacement : Replaced (Graph.succZ u r i) u v (Graph.succZ v r i) :=
    successorReplace iu iv (.inl ⟨rfl,rfl⟩) (.inr ⟨ru,rfl⟩)
  have common := (eq.pair successor).trans
    (Implies.replace wl (successorFormed v r i) replacement)
  exact (common.pair (right.trans (Implies.right wv wr))).trans
    (succUnique v r z i iv ir iz)

private theorem witnessComparison {y p r z u v i : M}
    (np : Named y p) (unique : UniqueName y p)
    (hu : ¬ lt u (num 2)) (hv : ¬ lt v (num 2))
    (ru : r ≠ u) (zu : z ≠ u) (rv : r ≠ v) (zv : z ≠ v) (uv : u ≠ v)
    (iu : i ≠ u) (iv : i ≠ v) (ir : i ≠ r) (iz : i ≠ z) :
    Implies (andCode
      (exAnd u (localize y u p) (Graph.succZ u r i))
      (exAnd v (localize y v p) (Graph.succZ v z i))) (eqCode r z) := by
  have nu : Named u (localize y u p) := localizeNamed np
  have nv : Named v (localize y v p) := localizeNamed np
  have wa := nu.1.conj (successorFormed u r i)
  have wb := nv.1.conj (successorFormed v z i)
  have wc := Formed.equal r z
  have body := predecessorComparison np unique hu hv ru iu iv ir iz
  have swapBody := (Implies.conjSwap wb wa).trans body
  have freeA : Absent (andCode (localize y u p) (Graph.succZ u r i)) v :=
    (nu.2.2 v (Ne.symm uv)).conj (successorAbsent u r i v uv rv)
  have freeCAtV : Absent (eqCode r z) v := Absent.equal rv zv
  have first := eliminateLeft v wb wa wc swapBody (Self.equal r z) freeA freeCAtV
  have opened := (Implies.conjSwap wa (Formed.exAnd v nv.1 (successorFormed v z i))).trans first
  have freeB : Absent (exAnd v (localize y v p) (Graph.succZ v z i)) u :=
    Absent.exAnd v (nv.2.2 u uv) (successorAbsent v z i u (Ne.symm uv) zu)
  exact eliminateLeft u wa (Formed.exAnd v nv.1 (successorFormed v z i)) wc
    opened (Self.equal r z) freeB (Absent.equal ru zu)

theorem uniqueNext (x y : Nat) (hxy : x + y = 1) {p : M}
    (np : Named (num y) p) (unique : UniqueName (num y) p) :
    UniqueName (num x) (nextCode (num y) (num x) p) := by
  intro r z hr hz
  have smallX : lt (num x : M) (num 2) := num_lt.mpr (by omega)
  have smallY : lt (num y : M) (num 2) := num_lt.mpr (by omega)
  have xy : (num x : M) ≠ num y := by
    intro e
    have h := num_inj.mp e
    omega
  let t := add (add r z) (num 2)
  let u := S t
  let v := S u
  let i := S v
  have uv : lt u v := lt_succ_self _
  have vi : lt v i := lt_succ_self _
  have ui : lt u i := lt_trans uv vi
  have ru : lt r u := lt_of_le_of_lt
    (le_trans (le_add_right r z) (le_add_right (add r z) (num 2))) (lt_succ_self t)
  have zu : lt z u := lt_of_le_of_lt
    (le_trans (le_add_left r z) (le_add_right (add r z) (num 2))) (lt_succ_self t)
  have twoU : lt (num 2 : M) u := lt_of_le_of_lt
    (le_add_left (add r z) (num 2)) (lt_succ_self t)
  have yu : lt (num y : M) u := lt_trans smallY twoU
  have xi : lt (num x : M) i := lt_trans smallX (lt_trans twoU ui)
  have yi : lt (num y : M) i := lt_trans yu ui
  have ri : lt r i := lt_trans ru ui
  have zi : lt z i := lt_trans zu ui
  have first := exposeNext smallX smallY xy hr (apart yu) (apart ru)
    (Ne.symm (apart xi)) (Ne.symm (apart yi)) (Ne.symm (apart ri))
    (Ne.symm (apart ui)) np
  have second := exposeNext smallX smallY xy hz (apart (lt_trans yu uv))
    (apart (lt_trans zu uv)) (Ne.symm (apart xi)) (Ne.symm (apart yi))
    (Ne.symm (apart zi)) (Ne.symm (apart vi)) np
  have comparison := witnessComparison np unique
    (fun h => lt_asymm twoU h) (fun h => lt_asymm (lt_trans twoU uv) h)
    (apart ru) (apart zu) (apart (lt_trans ru uv)) (apart (lt_trans zu uv)) (apart uv)
    (Ne.symm (apart ui)) (Ne.symm (apart vi)) (Ne.symm (apart ri)) (Ne.symm (apart zi))
  exact (first.conj second).trans comparison

#print axioms uniqueZero
#print axioms uniqueNext
end LTF.EXPORT.Translation
