import LTF.DESCENT.ReadBound

namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.TOPQUOT LTF.RULES.LongTrial.Number
open LTF.I.Translate.Internal (high)
variable {M X : Type} [Ops M] [IsPA M] {D : Table M} {L : Kit D.raw} {A : D.Arithmetic}
open LTF.I.Translate.Internal
open LTF.B.ArithGraph (InOmega)

variable (w : World M X) {R : M → M → Prop}

def Test (R : M → M → Prop) (v : M) :=
  ∀ x, (InOmega w.mem x ∧ w.mem x (w.read v)) ↔ ∃ i, R i v ∧ x = w.read i

theorem readBoundGuard {v : M} (test : Test w R v) (d e : M) (x : X)
    (hb : w.value e (high (S d)) = w.read v) :
    w.reads (guardAt d) (w.put e (high d) x) ↔
      ∃ i, R i v ∧ x = w.read i := by
  have ne : high (S d) ≠ high d := by
    intro eq
    have id : S d = d := add_right_cancel eq
    have h := lt_succ_self d
    rw [id] at h
    exact lt_irrefl _ h
  change w.reads (LTF.H6.Binders.conj (LTF.H6.Binders.natGuard (add d (num 3)))
    (LTF.H6.Binders.bin 1 (high d) (high (S d)))) (w.put e (high d) x) ↔ _
  rw [w.readAnd,w.readNat]
  change (InOmega w.mem (w.value (w.put e (high d) x) (high d)) ∧
    w.reads (bin 1 (high d) (high (S d))) (w.put e (high d) x)) ↔ _
  rw [w.readMembership,w.here,w.other _ _ ne,hb]
  exact test x

theorem claimBoundAll (d p q a v : M) (P : M → Prop)
    (test : Test w R v)
    (ha : Drops a d (num 0))
    (hp : Graph w p a d (high (S d)) v)
    (hq : ∀ i, R i v → Claim w q (pair i a) (S d) (P i)) :
    Claim w (LTF.I.Translate.Internal.allAt d p q) a d (∀ i, R i v → P i) := by
  intro e he
  have main (x : X) : w.reads p (w.put e (high (S d)) x) ↔ x = w.read v := by
    rw [hp _ (up w he (le_of_lt (lt_succ_self d)) x),w.here]
  let u := w.put e (high (S d)) (w.read v)
  have base : Layout w a d u := up w he (le_of_lt (lt_succ_self d)) _
  have bound : w.value u (high (S d)) = w.read v := w.here _ _ _
  simp only [LTF.I.Translate.Internal.allAt,w.readInternalSome,w.readInternalBoth,
    w.readInternalAll,w.readInternalImp,main]
  constructor
  · rintro ⟨_,rfl,h⟩ i hi
    have g := (readBoundGuard w test d u (w.read i) bound).mpr ⟨i,hi,rfl⟩
    exact (hq i hi _ (layoutExtend w base ha)).mp (h _ g)
  · intro h
    refine ⟨_,rfl,?_⟩
    intro x g
    obtain ⟨i,hi,rfl⟩ := (readBoundGuard w test d u x bound).mp g
    exact (hq i hi _ (layoutExtend w base ha)).mpr (h i hi)

theorem claimBoundEx (d p q a v : M) (P : M → Prop)
    (test : Test w R v)
    (ha : Drops a d (num 0))
    (hp : Graph w p a d (high (S d)) v)
    (hq : ∀ i, R i v → Claim w q (pair i a) (S d) (P i)) :
    Claim w (exAt d p q) a d (∃ i, R i v ∧ P i) := by
  intro e he
  have main (x : X) : w.reads p (w.put e (high (S d)) x) ↔ x = w.read v := by
    rw [hp _ (up w he (le_of_lt (lt_succ_self d)) x),w.here]
  let u := w.put e (high (S d)) (w.read v)
  have base : Layout w a d u := up w he (le_of_lt (lt_succ_self d)) _
  have bound : w.value u (high (S d)) = w.read v := w.here _ _ _
  simp only [exAt,w.readInternalSome,w.readInternalBoth,main]
  constructor
  · rintro ⟨_,rfl,x,g,h⟩
    obtain ⟨i,hi,rfl⟩ := (readBoundGuard w test d u x bound).mp g
    exact ⟨i,hi,(hq i hi _ (layoutExtend w base ha)).mp h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_,rfl,w.read i,
      (readBoundGuard w test d u (w.read i) bound).mpr ⟨i,hi,rfl⟩,
      (hq i hi _ (layoutExtend w base ha)).mpr h⟩


theorem guardTest (C : L.Calculation A) {x : M} (hx : L.Digit A x) :
    Test L.world D.R x := by
  intro z
  constructor
  · rintro ⟨hz,h⟩
    obtain ⟨i,hi,rfl⟩ := C.cover z hz
    exact ⟨i,(C.less i x hi hx).mp h,rfl⟩
  · rintro ⟨i,h,rfl⟩
    have hi := C.down x i hx h
    exact ⟨hi.2.2,(C.less i x hi hx).mpr h⟩

namespace Bridge
variable (T : Bridge L A)
variable {a b d p q : M}

theorem allRule
    (l : T.TermAt a d (S (S d)) (high (S d)) p) (r : T.Matrix b (S d) q) :
    T.Matrix (node 11 a b) d (allAt d p q) := by
  refine ⟨BoundedReading.allRule blankLaws l.1 r.1,?_⟩
  intro e he g hg
  obtain ⟨x,hx,fx,s⟩ := l.2 e he (right (le_refl _))
  have read := claimBoundAll L.world d p q e x (fun y => T.F b (pair y e))
    (guardTest T.arith hx) he.1 s
    (fun y hy => r.2 _ (he.extend (T.arith.down x y hx hy))) g hg
  exact read.trans (T.boundedAll he hx fx r).symm

theorem exRule
    (l : T.TermAt a d (S (S d)) (high (S d)) p) (r : T.Matrix b (S d) q) :
    T.Matrix (node 12 a b) d (exAt d p q) := by
  refine ⟨BoundedReading.exRule blankLaws l.1 r.1,?_⟩
  intro e he g hg
  obtain ⟨x,hx,fx,s⟩ := l.2 e he (right (le_refl _))
  have read := claimBoundEx L.world d p q e x (fun y => T.F b (pair y e))
    (guardTest T.arith hx) he.1 s
    (fun y hy => r.2 _ (he.extend (T.arith.down x y hx hy))) g hg
  exact read.trans (T.boundedEx he hx fx r).symm

#print axioms allRule
#print axioms exRule
end Bridge
end LTF.DESCENT.Readout
