import LTF.EXPORT.TranslationAtoms
import LTF.EXPORT.LogicalFixed

/-! Extensionality and the two value uniqueness clauses at arbitrary
internal names. The fixed ZF row is renamed and instantiated by actual
independent logical certificates before it is consumed. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
open LTF.B.FromTape.Translate
variable {M : Type} [Ops M] [IsPA M]

private def biimp (p q : M) := andCode (arrow p q) (arrow q p)
private def comparison (x y i : M) := universal i (biimp (memCode i x) (memCode i y))
private def extCore (x y i : M) := arrow (comparison x y i) (eqCode x y)
private def extSentence (x y i : M) := universal x (universal y (extCore x y i))

private theorem biimpFormed {p q : M} (hp : Formed p) (hq : Formed q) : Formed (biimp p q) :=
  (hp.arrow hq).conj (hq.arrow hp)

private theorem biimpSelf {p q : M} (hp : Self p) (hq : Self q) : Self (biimp p q) :=
  (hp.arrow hq).conj (hq.arrow hp)

private theorem biimpAbsent {p q v : M} (hp : Absent p v) (hq : Absent q v) :
    Absent (biimp p q) v :=
  ((hp.arrow hq).arrow (hq.arrow hp).not).not

private theorem biimpReplaced {p q r s x y : M}
    (hp : Replaced p x y r) (hq : Replaced q x y s) :
    Replaced (biimp p q) x y (biimp r s) :=
  ((hp.arrow hq).arrow (hq.arrow hp).not).not

private theorem comparisonFormed (x y i : M) : Formed (comparison x y i) :=
  Formed.all i (biimpFormed (Formed.member i x) (Formed.member i y))

private theorem comparisonSelf (x y i : M) : Self (comparison x y i) :=
  Self.all i (biimpSelf (Self.member i x) (Self.member i y))

private theorem comparisonAbsent (x y i v : M) (hx : x ≠ v) (hy : y ≠ v) :
    Absent (comparison x y i) v := by
  classical
  by_cases h : i = v
  · subst v
    exact Absent.bound _ _
  · exact Absent.all i (biimpAbsent (Absent.member h hx) (Absent.member h hy))

private theorem comparisonAlpha (x y i j : M)
    (ix : i ≠ x) (iy : i ≠ y) (jx : j ≠ x) (jy : j ≠ y) :
    Implies (comparison x y i) (comparison x y j) := by
  have px : Replaced (memCode i x) i j (memCode j x) :=
    Replaced.atom 1 (Or.inr rfl) (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨Ne.symm ix,rfl⟩)
  have py : Replaced (memCode i y) i j (memCode j y) :=
    Replaced.atom 1 (Or.inr rfl) (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨Ne.symm iy,rfl⟩)
  exact Implies.alphaAll
    (biimpFormed (Formed.member i x) (Formed.member i y))
    (biimpFormed (Formed.member j x) (Formed.member j y))
    (biimpReplaced px py) (comparisonAbsent x y i j (Ne.symm jx) (Ne.symm jy))

private theorem coreFormed (x y i : M) : Formed (extCore x y i) :=
  (comparisonFormed x y i).arrow (Formed.equal x y)

private theorem coreSelf (x y i : M) : Self (extCore x y i) :=
  (comparisonSelf x y i).arrow (Self.equal x y)

private theorem coreAbsent (x y i v : M) (hx : x ≠ v) (hy : y ≠ v) :
    Absent (extCore x y i) v :=
  (comparisonAbsent x y i v hx hy).arrow (Absent.equal hx hy)

private theorem innerAbsent (x y i v : M) (hx : x ≠ v) :
    Absent (universal y (extCore x y i)) v := by
  classical
  by_cases hy : y = v
  · subst v
    exact Absent.bound _ _
  · exact Absent.all y (coreAbsent x y i v hx hy)

private theorem sentenceAbsent (x y i v : M) : Absent (extSentence x y i) v := by
  classical
  by_cases hx : x = v
  · subst v
    exact Absent.bound _ _
  · exact Absent.all x (innerAbsent x y i v hx)

private theorem firstReplaced (x y i z : M)
    (yx : y ≠ x) (yz : y ≠ z) (ix : i ≠ x) (iz : i ≠ z) :
    Replaced (universal y (extCore x y i)) x z (universal y (extCore z y i)) := by
  have px : Replaced (memCode i x) x z (memCode i z) :=
    Replaced.atom 1 (Or.inr rfl) (Or.inr ⟨ix,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
  have py : Replaced (memCode i y) x z (memCode i y) :=
    Replaced.atom 1 (Or.inr rfl) (Or.inr ⟨ix,rfl⟩) (Or.inr ⟨yx,rfl⟩)
  have eq : Replaced (eqCode x y) x z (eqCode z y) :=
    Replaced.atom 0 (Or.inl rfl) (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨yx,rfl⟩)
  exact Replaced.all yx yz ((Replaced.all ix iz (biimpReplaced px py)).arrow eq)

private theorem secondReplaced (x y i z : M)
    (xy : x ≠ y) (iy : i ≠ y) (iz : i ≠ z) :
    Replaced (extCore x y i) y z (extCore x z i) := by
  have px : Replaced (memCode i x) y z (memCode i x) :=
    Replaced.atom 1 (Or.inr rfl) (Or.inr ⟨iy,rfl⟩) (Or.inr ⟨xy,rfl⟩)
  have py : Replaced (memCode i y) y z (memCode i z) :=
    Replaced.atom 1 (Or.inr rfl) (Or.inr ⟨iy,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
  have eq : Replaced (eqCode x y) y z (eqCode x z) :=
    Replaced.atom 0 (Or.inl rfl) (Or.inr ⟨xy,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
  exact (Replaced.all iy iz (biimpReplaced px py)).arrow eq

private theorem firstAlpha (x y i z : M)
    (yx : y ≠ x) (yz : y ≠ z) (ix : i ≠ x) (iz : i ≠ z) :
    Implies (extSentence x y i) (extSentence z y i) :=
  Implies.alphaAll (Formed.all y (coreFormed x y i)) (Formed.all y (coreFormed z y i))
    (firstReplaced x y i z yx yz ix iz) (sentenceAbsent x y i z)

private theorem secondAlpha (x y i z : M)
    (xy : x ≠ y) (xz : x ≠ z) (iy : i ≠ y) (iz : i ≠ z) :
    Implies (extSentence x y i) (extSentence x z i) :=
  Implies.all x
    (Implies.alphaAll (coreFormed x y i) (coreFormed x z i)
      (secondReplaced x y i z xy iy iz) (innerAbsent x y i z xz))
    (Self.all y (coreSelf x y i))

private theorem thirdAlpha (x y i j : M)
    (ix : i ≠ x) (iy : i ≠ y) (jx : j ≠ x) (jy : j ≠ y) :
    Implies (extSentence x y i) (extSentence x y j) := by
  have body := (comparisonAlpha x y j i jx jy ix iy).imp (Implies.refl (Formed.equal x y))
  exact Implies.all x (Implies.all y body (coreSelf x y i)) (Self.all y (coreSelf x y i))

private theorem unequal {x y : M} (h : lt x y) : x ≠ y := by
  intro e
  rw [e] at h
  exact lt_irrefl y h

private theorem initialExtensionality :
    Built (extSentence (num 0) (num 1) (num 2) : M) := by
  have h := extensionalityBuilt (M := M)
  simp only [B.ZAx.form,B.ZFHelpers.iffF,B.ZFHelpers.andF,
    codeAll,codeNot,codeArrow,codeMember,codeEqual] at h
  exact h

/-- The standard extensionality row is first moved to three names above
x and y, then genuinely instantiated at x and y. The final binder i
only needs the stated freshness conditions. -/
theorem extensionalityAt (x y i : M) (ix : i ≠ x) (iy : i ≠ y) :
    Implies (universal i (andCode
      (arrow (memCode i x) (memCode i y))
      (arrow (memCode i y) (memCode i x)))) (eqCode x y) := by
  let t := add (add x y) (num 3)
  let u := S t
  let v := S u
  let w := S v
  have uv : lt u v := lt_succ_self u
  have vw : lt v w := lt_succ_self v
  have uw : lt u w := lt_trans uv vw
  have xu : lt x u := lt_of_le_of_lt
    (le_trans (le_add_right x y) (le_add_right (add x y) (num 3))) (lt_succ_self t)
  have yu : lt y u := lt_of_le_of_lt
    (le_trans (le_add_left x y) (le_add_right (add x y) (num 3))) (lt_succ_self t)
  have below (n : Nat) (hn : n < 3) : lt (num n : M) u :=
    lt_trans (lt_of_lt_of_le (num_lt.mpr hn) (le_add_left (add x y) (num 3)))
      (lt_succ_self t)
  have e01 : (num 0 : M) ≠ num 1 := by intro e; have h := num_inj.mp e; omega
  have e02 : (num 0 : M) ≠ num 2 := by intro e; have h := num_inj.mp e; omega
  have e12 : (num 1 : M) ≠ num 2 := by intro e; have h := num_inj.mp e; omega
  have a := firstAlpha (num 0) (num 1) (num 2) u (Ne.symm e01)
    (unequal (below 1 (by decide))) (Ne.symm e02) (unequal (below 2 (by decide)))
  have b := secondAlpha u (num 1) (num 2) v
    (Ne.symm (unequal (below 1 (by decide)))) (unequal uv)
    (Ne.symm e12) (unequal (lt_trans (below 2 (by decide)) uv))
  have c := thirdAlpha u v (num 2) w
    (unequal (below 2 (by decide))) (unequal (lt_trans (below 2 (by decide)) uv))
    (Ne.symm (unequal uw)) (Ne.symm (unequal vw))
  have shifted : Built (extSentence u v w) :=
    builtMP c.2.2 (builtMP b.2.2 (builtMP a.2.2 initialExtensionality))
  have first := builtInst (Formed.all v (coreFormed u v w))
    (Formed.all v (coreFormed x v w))
    (firstReplaced u v w x (Ne.symm (unequal uv))
      (Ne.symm (unequal (lt_trans xu uv))) (Ne.symm (unequal uw))
      (Ne.symm (unequal (lt_trans xu uw))))
  have one : Built (universal v (extCore x v w)) := builtMP first shifted
  have second := builtInst (coreFormed x v w) (coreFormed x y w)
    (secondReplaced x v w y (unequal (lt_trans xu uv))
      (Ne.symm (unequal vw)) (Ne.symm (unequal (lt_trans yu uw))))
  have two : Implies (comparison x y w) (eqCode x y) :=
    ⟨comparisonFormed x y w,Formed.equal x y,builtMP second one⟩
  exact (comparisonAlpha x y i w ix iy
    (Ne.symm (unequal (lt_trans xu uw))) (Ne.symm (unequal (lt_trans yu uw)))).trans two

private theorem emptyComparison (x y i : M) :
    Implies (andCode (universal i (notCode (memCode i x)))
      (universal i (notCode (memCode i y)))) (comparison x y i) := by
  let p := memCode i x
  let q := memCode i y
  let a := universal i (notCode p)
  let b := universal i (notCode q)
  let h := andCode a b
  have wp : Formed p := Formed.member i x
  have wq : Formed q := Formed.member i y
  have wa : Formed a := Formed.all i wp.not
  have wb : Formed b := Formed.all i wq.not
  have wh : Formed h := wa.conj wb
  have premise : Local [h] h := .hyp wh
  have left : Local [h] a := Local.first wa wb premise
  have right : Local [h] b := Local.second wa wb premise
  have leftAx : Local [h] (arrow a (notCode p)) :=
    .leaf (wa.arrow wp.not) (builtSelfInst i wp.not (Self.member i x).not)
  have rightAx : Local [h] (arrow b (notCode q)) :=
    .leaf (wb.arrow wq.not) (builtSelfInst i wq.not (Self.member i y).not)
  have np : Local [h] (notCode p) := leftAx.app left wp.not
  have nq : Local [h] (notCode q) := rightAx.app right wq.not
  have fromP : Local [p,h] q := Local.explode wp wq (.weak p np) (.hyp wp)
  have fromQ : Local [q,h] p := Local.explode wq wp (.weak q nq) (.hyp wq)
  have pq : Local [h] (arrow p q) := Local.discharge wp fromP
  have qp : Local [h] (arrow q p) := Local.discharge wq fromQ
  have joined : Local [h] (biimp p q) := pq.combine qp
  have toBody : Implies h (biimp p q) :=
    ⟨wh,biimpFormed wp wq,(Local.discharge wh joined).closed⟩
  have absentA : Absent a i := Absent.bound _ _
  have absentB : Absent b i := Absent.bound _ _
  exact generalizeRight i toBody (absentA.arrow absentB.not).not

theorem emptyUnique (x y i : M) (ix : i ≠ x) (iy : i ≠ y) :
    Implies (andCode (universal i (notCode (memCode i x)))
      (universal i (notCode (memCode i y)))) (eqCode x y) :=
  (emptyComparison x y i).trans (extensionalityAt x y i ix iy)

private theorem successorComparison (a x y i : M) :
    Implies (andCode (Graph.succZ a x i) (Graph.succZ a y i)) (comparison x y i) := by
  let p := memCode i x
  let q := memCode i y
  let r := arrow (notCode (memCode i a)) (eqCode i a)
  let left := Graph.succZ a x i
  let right := Graph.succZ a y i
  let h := andCode left right
  have wp : Formed p := Formed.member i x
  have wq : Formed q := Formed.member i y
  have wr : Formed r := (Formed.member i a).not.arrow (Formed.equal i a)
  have sr : Self r := (Self.member i a).not.arrow (Self.equal i a)
  have wl : Formed left := successorFormed a x i
  have wt : Formed right := successorFormed a y i
  have wh : Formed h := wl.conj wt
  have premise : Local [h] h := .hyp wh
  have lp : Local [h] left := Local.first wl wt premise
  have rp : Local [h] right := Local.second wl wt premise
  have la : Local [h] (arrow left (biimp p r)) :=
    .leaf (wl.arrow (biimpFormed wp wr))
      (builtSelfInst i (biimpFormed wp wr) (biimpSelf (Self.member i x) sr))
  have ra : Local [h] (arrow right (biimp q r)) :=
    .leaf (wt.arrow (biimpFormed wq wr))
      (builtSelfInst i (biimpFormed wq wr) (biimpSelf (Self.member i y) sr))
  have l : Local [h] (biimp p r) := la.app lp (biimpFormed wp wr)
  have t : Local [h] (biimp q r) := ra.app rp (biimpFormed wq wr)
  have pr : Local [h] (arrow p r) := Local.first (wp.arrow wr) (wr.arrow wp) l
  have rq : Local [h] (arrow r q) := Local.second (wq.arrow wr) (wr.arrow wq) t
  have qr : Local [h] (arrow q r) := Local.first (wq.arrow wr) (wr.arrow wq) t
  have rp' : Local [h] (arrow r p) := Local.second (wp.arrow wr) (wr.arrow wp) l
  have pToR : Local [p,h] r := (Local.weak p pr).app (.hyp wp) wr
  have pToQ : Local [p,h] q := (Local.weak p rq).app pToR wq
  have qToR : Local [q,h] r := (Local.weak q qr).app (.hyp wq) wr
  have qToP : Local [q,h] p := (Local.weak q rp').app qToR wp
  have pq : Local [h] (arrow p q) := Local.discharge wp pToQ
  have qp : Local [h] (arrow q p) := Local.discharge wq qToP
  have joined : Local [h] (biimp p q) := pq.combine qp
  have toBody : Implies h (biimp p q) :=
    ⟨wh,biimpFormed wp wq,(Local.discharge wh joined).closed⟩
  have absentLeft : Absent left i := Absent.bound _ _
  have absentRight : Absent right i := Absent.bound _ _
  exact generalizeRight i toBody (absentLeft.arrow absentRight.not).not

theorem succUnique (a x y i : M) (_ia : i ≠ a) (ix : i ≠ x) (iy : i ≠ y) :
    Implies (andCode (Graph.succZ a x i) (Graph.succZ a y i)) (eqCode x y) :=
  (successorComparison a x y i).trans (extensionalityAt x y i ix iy)

#check extensionalityAt
#check emptyUnique
#check succUnique
#print axioms extensionalityAt
#print axioms emptyUnique
#print axioms succUnique

end LTF.EXPORT.Translation
