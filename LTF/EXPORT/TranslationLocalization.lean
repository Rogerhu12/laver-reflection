import LTF.EXPORT.TranslationAtoms

/-! Localize an independently checked numeral at an arbitrary internal
name. Every move uses an actual replacement certificate and the
independent Hilbert rows. The successor binder is first changed from
2 to S (S z), including when the output name z itself is 2. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
open LTF.B.FromTape.Translate
variable {M : Type} [Ops M] [IsPA M]

def localize (x z p : M) := exAnd x (eqCode x z) p

theorem localizeNamed {x z p : M} (np : Named x p) :
    Named z (localize x z p) := by
  refine ⟨Formed.exAnd x (Formed.equal x z) np.1,
    Self.exAnd x (Self.equal x z) np.2.1,?_⟩
  intro v hv
  classical
  by_cases h : x = v
  · subst v
    exact (Absent.bound _ _).not
  · exact Absent.exAnd x (Absent.equal h (Ne.symm hv))
      (np.2.2 v (Ne.symm h))

private theorem replaceExAnd {i a b c d x y : M}
    (ix : i ≠ x) (iy : i ≠ y)
    (ha : Replaced a x y c) (hb : Replaced b x y d) :
    Replaced (exAnd i a b) x y (exAnd i c d) := by
  have joined : Replaced (andCode a b) x y (andCode c d) :=
    (ha.arrow hb.not).not
  exact (Replaced.all ix iy joined.not).not

private theorem successorReplace {a b c d x y i : M}
    (ix : i ≠ x) (iy : i ≠ y)
    (ha : NameChange x y a c) (hb : NameChange x y b d) :
    Replaced (Graph.succZ a b i) x y (Graph.succZ c d i) := by
  have hi : NameChange x y i i := .inr ⟨ix,rfl⟩
  have p : Replaced (memCode i b) x y (memCode i d) :=
    Replaced.atom 1 (.inr rfl) hi hb
  have q : Replaced (memCode i a) x y (memCode i c) :=
    Replaced.atom 1 (.inr rfl) hi ha
  have e : Replaced (eqCode i a) x y (eqCode i c) :=
    Replaced.atom 0 (.inl rfl) hi ha
  have disjunction := q.not.arrow e
  have body := ((p.arrow disjunction).arrow (disjunction.arrow p).not).not
  exact Replaced.all ix iy body

private theorem constantImp {a b : M} (wa : Formed a) (wb : Formed b)
    (h : Built b) : Implies a b :=
  ⟨wa,wb,builtMP (builtK wb wa) h⟩

private theorem curryPair {a b c : M}
    (wa : Formed a) (wb : Formed b) (wc : Formed c)
    (h : Implies (andCode a b) c) : Implies a (arrow b c) := by
  have left : Local [b,a] a := .weak b (.hyp wa)
  have right : Local [b,a] b := .hyp wb
  have joined : Local [b,a] (andCode a b) := left.combine right
  have rule : Local [b,a] (arrow (andCode a b) c) :=
    .leaf ((wa.conj wb).arrow wc) h.2.2
  have out : Local [b,a] c := rule.app joined wc
  have proof : Local [] (arrow a (arrow b c)) :=
    Local.discharge wa (Local.discharge wb out)
  exact ⟨wa,wb.arrow wc,proof.closed⟩

private theorem applyPair {a b c : M}
    (wa : Formed a) (wb : Formed b) (wc : Formed c)
    (h : Implies a (arrow b c)) : Implies (andCode a b) c := by
  have premise : Local [andCode a b] (andCode a b) := .hyp (wa.conj wb)
  have left : Local [andCode a b] a := Local.first wa wb premise
  have right : Local [andCode a b] b := Local.second wa wb premise
  have rule : Local [andCode a b] (arrow a (arrow b c)) :=
    .leaf (wa.arrow (wb.arrow wc)) h.2.2
  have step : Local [andCode a b] (arrow b c) := rule.app left (wb.arrow wc)
  have out : Local [andCode a b] c := step.app right wc
  have proof : Local [] (arrow (andCode a b) c) :=
    Local.discharge (wa.conj wb) out
  exact ⟨wa.conj wb,wc,proof.closed⟩

/-- Negated substitution and the C row provide the reverse transport
under the same object-language equality premise. -/
private theorem replaceBackward {a b x y : M}
    (wa : Formed a) (wb : Formed b) (r : Replaced a x y b) :
    Implies (andCode (eqCode x y) b) a := by
  have we : Formed (eqCode x y) := Formed.equal x y
  have w : Formed (andCode (eqCode x y) b) := we.conj wb
  have premise : Local [andCode (eqCode x y) b] (andCode (eqCode x y) b) :=
    .hyp w
  have equal : Local [andCode (eqCode x y) b] (eqCode x y) :=
    Local.first we wb premise
  have value : Local [andCode (eqCode x y) b] b := Local.second we wb premise
  have substitute : Local [andCode (eqCode x y) b]
      (arrow (eqCode x y) (arrow (notCode a) (notCode b))) :=
    .leaf (we.arrow (wa.not.arrow wb.not)) (builtSubst wa.not wb.not r.not)
  have negatives : Local [andCode (eqCode x y) b]
      (arrow (notCode a) (notCode b)) :=
    substitute.app equal (wa.not.arrow wb.not)
  have backward : Local [andCode (eqCode x y) b] (arrow b a) :=
    (Local.contra (Γ := [andCode (eqCode x y) b]) wb wa).app negatives
      (wb.arrow wa)
  have out : Local [andCode (eqCode x y) b] a := backward.app value wa
  have proof : Local [] (arrow (andCode (eqCode x y) b) a) :=
    Local.discharge w out
  exact ⟨w,wa,proof.closed⟩

private theorem localizeOut {x z p q : M}
    (wp : Formed p) (wq : Formed q)
    (r : Replaced p x z q) (fresh : Absent q x) :
    Implies (localize x z p) q :=
  Implies.exAndElim x (Implies.replace wp wq r) fresh

private theorem localizeIn {x z p q : M} (xz : x ≠ z)
    (wp : Formed p) (wq : Formed q) (r : Replaced p x z q) :
    Implies q (localize x z p) := by
  have we : Formed (eqCode x z) := Formed.equal x z
  have wr : Formed (eqCode z z) := Formed.equal z z
  have eqReplace : Replaced (eqCode x z) x z (eqCode z z) :=
    Replaced.atom 0 (.inl rfl) (.inl ⟨rfl,rfl⟩) (.inr ⟨Ne.symm xz,rfl⟩)
  have joined : Replaced (andCode (eqCode x z) p) x z
      (andCode (eqCode z z) q) := (eqReplace.arrow r.not).not
  have witness := Implies.exIntro (we.conj wp) (wr.conj wq) joined
  have equal : Implies q (eqCode z z) := constantImp wq wr (builtRefl z)
  exact (equal.pair (Implies.refl wq)).trans witness

/-- The witness is introduced before y is bound, so the arbitrary
formula p is never renamed or captured. -/
private theorem exchangeForward {y w p s t : M} (different : y ≠ w)
    (np : Named y p) (ws : Formed s) (wt : Formed t) (st : Self t)
    (ty : Absent t y) (r : Replaced t w y s) :
    Implies (exAnd y p s) (exAnd w (localize y w p) t) := by
  have we : Formed (eqCode y w) := Formed.equal y w
  have wr : Formed (eqCode y y) := Formed.equal y y
  have wa : Formed (andCode (eqCode y w) p) := we.conj np.1
  have sa : Self (andCode (eqCode y w) p) := (Self.equal y w).conj np.2.1
  have wl : Formed (localize y w p) := Formed.exAnd y we np.1
  have sl : Self (localize y w p) := Self.exAnd y (Self.equal y w) np.2.1
  have source : Formed (andCode p s) := np.1.conj ws
  have eqReplace : Replaced (eqCode y w) w y (eqCode y y) :=
    Replaced.atom 0 (.inl rfl) (.inr ⟨different,rfl⟩) (.inl ⟨rfl,rfl⟩)
  have keep : Replaced p w y p := Replaced.absent (np.2.2 w (Ne.symm different)) y
  have joined : Replaced (andCode (andCode (eqCode y w) p) t) w y
      (andCode (andCode (eqCode y y) p) s) :=
    ((eqReplace.arrow keep.not).not.arrow r.not).not
  have witness := Implies.exIntro (wa.conj wt) ((wr.conj np.1).conj ws) joined
  have equal : Implies (andCode p s) (eqCode y y) :=
    constantImp source wr (builtRefl y)
  have seed := (equal.pair (Implies.left np.1 ws)).pair (Implies.right np.1 ws)
  have introduceY : Implies (andCode (eqCode y w) p) (localize y w p) :=
    Implies.exIntro wa wa (sa y)
  have introduceW : Implies (andCode (localize y w p) t)
      (exAnd w (localize y w p) t) :=
    Implies.exIntro (wl.conj wt) (wl.conj wt) ((sl.conj st) w)
  have finish : Implies (andCode (andCode (eqCode y w) p) t)
      (exAnd w (localize y w p) t) :=
    (introduceY.conj (Implies.refl wt)).trans introduceW
  have discardW := Implies.exElim w finish ((Absent.bound w _).not)
  have body := seed.trans (witness.trans discardW)
  have fresh : Absent (exAnd w (localize y w p) t) y :=
    Absent.exAnd w ((Absent.bound y _).not) ty
  exact Implies.exAndElim y body fresh

private theorem exchangeBackward {y w p s t : M} (different : y ≠ w)
    (np : Named y p) (ws : Formed s) (ss : Self s) (wt : Formed t)
    (ty : Absent t y) (sw : Absent s w) (r : Replaced s y w t) :
    Implies (exAnd w (localize y w p) t) (exAnd y p s) := by
  have we : Formed (eqCode y w) := Formed.equal y w
  have wa : Formed (andCode (eqCode y w) p) := we.conj np.1
  have wl : Formed (localize y w p) := Formed.exAnd y we np.1
  have wc : Formed (exAnd y p s) := Formed.exAnd y np.1 ws
  have first := Implies.left wa wt
  have equal := first.trans (Implies.left we np.1)
  have numeral := first.trans (Implies.right we np.1)
  have step := Implies.right wa wt
  have recovered := (equal.pair step).trans (replaceBackward ws wt r)
  have introduce : Implies (andCode p s) (exAnd y p s) :=
    Implies.exIntro (np.1.conj ws) (np.1.conj ws) ((np.2.1.conj ss) y)
  have body : Implies (andCode (andCode (eqCode y w) p) t) (exAnd y p s) :=
    (numeral.pair recovered).trans introduce
  have curried := curryPair wa wt wc body
  have fromY : Implies (localize y w p) (arrow t (exAnd y p s)) :=
    Implies.exElim y curried (ty.arrow ((Absent.bound y _).not))
  have out := applyPair wl wt wc fromY
  have fresh : Absent (exAnd y p s) w :=
    Absent.exAnd y (np.2.2 w (Ne.symm different)) sw
  exact Implies.exAndElim w out fresh

private theorem differentOfLt {x y : M} (h : lt x y) : x ≠ y := by
  intro e
  rw [e] at h
  exact lt_irrefl y h

private theorem localizedStep {x y z p : M}
    (smallX : lt x (num 2)) (smallY : lt y (num 2)) (xy : x ≠ y)
    (bound : ¬ lt z (num 2)) (np : Named y p) :
    Implies (localize x z (exAnd y p (Graph.succZ y x (num 2))))
      (Graph.nextValue z (localize y (S z) p)) ∧
    Implies (Graph.nextValue z (localize y (S z) p))
      (localize x z (exAnd y p (Graph.succZ y x (num 2)))) := by
  have belowX : lt x z := lt_of_lt_of_le smallX (le_of_not_lt bound)
  have belowY : lt y z := lt_of_lt_of_le smallY (le_of_not_lt bound)
  have xz : x ≠ z := differentOfLt belowX
  have yz : y ≠ z := differentOfLt belowY
  have wy : S z ≠ y := Ne.symm (differentOfLt (lt_trans belowY (lt_succ_self z)))
  have wz : S z ≠ z := Ne.symm (differentOfLt (lt_succ_self z))
  have jx : S (S z) ≠ x := Ne.symm
    (differentOfLt (lt_trans belowX (lt_trans (lt_succ_self z) (lt_succ_self (S z)))))
  have jy : S (S z) ≠ y := Ne.symm
    (differentOfLt (lt_trans belowY (lt_trans (lt_succ_self z) (lt_succ_self (S z)))))
  have jz : S (S z) ≠ z := Ne.symm
    (differentOfLt (lt_trans (lt_succ_self z) (lt_succ_self (S z))))
  have jw : S (S z) ≠ S z := Ne.symm (differentOfLt (lt_succ_self (S z)))
  have twoX : num 2 ≠ x := Ne.symm (differentOfLt smallX)
  have twoY : num 2 ≠ y := Ne.symm (differentOfLt smallY)
  have we := Formed.equal x z
  have se := Self.equal x z
  have middleForm := Formed.exAnd y np.1 (successorFormed y z (S (S z)))
  have normalForm := Formed.exAnd y np.1 (successorFormed y x (S (S z)))
  have changeOutput : Replaced (Graph.succZ y x (S (S z))) x z
      (Graph.succZ y z (S (S z))) :=
    successorReplace jx jz (.inr ⟨Ne.symm xy,rfl⟩) (.inl ⟨rfl,rfl⟩)
  have normalReplace := replaceExAnd (Ne.symm xy) yz
    (Replaced.absent (np.2.2 x xy) z) changeOutput
  have normalFresh : Absent (exAnd y p (Graph.succZ y z (S (S z)))) x :=
    Absent.exAnd y (np.2.2 x xy)
      (successorAbsent y z (S (S z)) x (Ne.symm xy) (Ne.symm xz))
  have toMiddle := localizeOut normalForm middleForm normalReplace normalFresh
  have fromMiddle := localizeIn xz normalForm middleForm normalReplace
  have changeToY : Replaced (Graph.succZ (S z) z (S (S z))) (S z) y
      (Graph.succZ y z (S (S z))) :=
    successorReplace jw jy (.inl ⟨rfl,rfl⟩) (.inr ⟨Ne.symm wz,rfl⟩)
  have changeToW : Replaced (Graph.succZ y z (S (S z))) y (S z)
      (Graph.succZ (S z) z (S (S z))) :=
    successorReplace jy jw (.inl ⟨rfl,rfl⟩) (.inr ⟨Ne.symm yz,rfl⟩)
  have targetFresh := successorAbsent (S z) z (S (S z)) y wy (Ne.symm yz)
  have sourceFresh := successorAbsent y z (S (S z)) (S z) (Ne.symm wy) (Ne.symm wz)
  have toTarget := exchangeForward (Ne.symm wy) np
    (successorFormed y z (S (S z))) (successorFormed (S z) z (S (S z)))
    (successorSelf (S z) z (S (S z))) targetFresh changeToY
  have fromTarget := exchangeBackward (Ne.symm wy) np
    (successorFormed y z (S (S z))) (successorSelf y z (S (S z)))
    (successorFormed (S z) z (S (S z))) targetFresh sourceFresh changeToW
  have innerForward := Implies.exAnd y (Implies.refl np.1)
    (succAlpha y x (num 2) (S (S z)) twoY twoX jy jx)
    np.2.1 (successorSelf y x (S (S z)))
  have innerBackward := Implies.exAnd y (Implies.refl np.1)
    (succAlpha y x (S (S z)) (num 2) jy jx twoY twoX)
    np.2.1 (successorSelf y x (num 2))
  have forward := Implies.exAnd x (Implies.refl we) innerForward se
    (Self.exAnd y np.2.1 (successorSelf y x (S (S z))))
  have backward := Implies.exAnd x (Implies.refl we) innerBackward se
    (Self.exAnd y np.2.1 (successorSelf y x (num 2)))
  exact ⟨forward.trans (toMiddle.trans toTarget),
    fromTarget.trans (fromMiddle.trans backward)⟩

private theorem smallPair (x y : Nat) (hxy : x + y = 1) :
    x < 2 ∧ y < 2 ∧ x ≠ y := by
  cases x with
  | zero =>
    have hy : y = 1 := by simpa only [Nat.zero_add] using hxy
    subst y
    exact ⟨by decide,by decide,by decide⟩
  | succ x =>
    cases y with
    | zero =>
      have hx : Nat.succ x = 1 := by simpa only [Nat.add_zero] using hxy
      have hx0 : x = 0 := Nat.succ.inj hx
      subst x
      exact ⟨by decide,by decide,by decide⟩
    | succ y =>
      have impossible : Nat.succ (Nat.succ (x + y)) = Nat.succ 0 := by
        simpa only [Nat.succ_add,Nat.add_succ] using hxy
      have impossibleZero : Nat.succ (x + y) = 0 := Nat.succ.inj impossible
      cases impossibleZero

theorem localizedSucc (x y : Nat) (hxy : x + y = 1)
    (z : M) (hz : ¬ lt z (num 2)) {p : M} (np : Named (num y) p) :
    Implies (localize (num x) z
      (exAnd (num y) p (Graph.succZ (num y) (num x) (num 2))))
      (Graph.nextValue z (localize (num y) (S z) p)) ∧
    Implies (Graph.nextValue z (localize (num y) (S z) p))
      (localize (num x) z
        (exAnd (num y) p (Graph.succZ (num y) (num x) (num 2)))) := by
  obtain ⟨hx,hy,ne⟩ := smallPair x y hxy
  have distinct : (num x : M) ≠ num y := fun h => ne (num_inj.mp h)
  exact localizedStep (num_lt.mpr hx) (num_lt.mpr hy) distinct hz np

#check localizeNamed
#check localizedSucc
#print axioms localizeNamed
#print axioms localizedSucc
end LTF.EXPORT.Translation
