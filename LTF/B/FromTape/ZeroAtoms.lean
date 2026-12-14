import LTF.B.FromTape.PropositionalRows

/-! At depth zero the two atom rows with zero operands use different
output names. The implementation also localizes the empty-set predicate
at a third name. The comparison below compiles in both polarities, then
consumes the actual digits of an arbitrary independent translation. -/
namespace LTF.B.FromTape.ZeroAtoms
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula

private def rel (r : Bool) (x y : Nat) := if r then eq x y else mem x y
private def original (r : Bool) := ex 0 (ex 1 (conj (all 1 (neg (mem 1 0)))
  (conj (all 2 (neg (mem 2 1))) (rel r 0 1))))
private def localized (i : Nat) := ex 0 (conj (eq 0 i) (vacuous 0))
private def content (G : Nat → Formula) (r : Bool) := conj (G 3) (conj (G 4) (rel r 3 4))
private def atNames (G : Nat → Formula) (r : Bool) := ex 3 (ex 4 (content G r))

private theorem clear {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def enter {Γ : List Formula} {i : Nat} (h : Seq Γ (vacuous i))
    (safe : (neg (conj (eq 0 i) (vacuous 0))).allowed 0 i = true)
    (chg : (neg (conj (eq 0 i) (vacuous 0))).change 0 i = neg (conj (eq i i) (vacuous i))) :
    Seq Γ (localized i) := by
  let a := all 0 (neg (conj (eq 0 i) (vacuous 0)))
  have s := (show Seq (a :: Γ) a from Seq.top).inst i safe
  rw [chg] at s
  exact Seq.deny ((Seq.ax (.refl i)).pair h.weak) s

private def leave {Γ : List Formula} {i : Nat} (h : Seq Γ (localized i)) (fr : Fresh 0 Γ)
    (abs : (vacuous i).occurs 0 = false) (safe : (vacuous 0).allowed 0 i = true)
    (chg : (vacuous 0).change 0 i = vacuous i) : Seq Γ (vacuous i) := by
  have s : Seq (conj (eq 0 i) (vacuous 0) :: Γ) (conj (eq 0 i) (vacuous 0)) := Seq.top
  have t := eqMove s.first s.second safe
  rw [chg] at t
  exact h.obtainEx t fr abs

private def forward (r : Bool) : Tree (imp (original r) (atNames localized r)) := by
  have u : Seq [original r] (atNames vacuous r) :=
    Alpha.convert (show Seq [original r] (original r) from Seq.top) (by cases r <;> decide)
  have v : Seq [ex 4 (content vacuous r),original r] (ex 4 (content vacuous r)) := Seq.top
  have w : Seq [content vacuous r,ex 4 (content vacuous r),original r] (content vacuous r) := Seq.top
  have a := enter w.first (by decide) (by decide)
  have b := enter w.second.first (by decide) (by decide)
  have t := Seq.witness 3 (Seq.witness 4 (a.pair (b.pair w.second.second)))
  have s := v.obtainEx t (clear (by cases r <;> decide)) (by cases r <;> decide)
  exact (u.obtainEx s (clear (by cases r <;> decide)) (by cases r <;> decide)).intro.proof

private def backward (r : Bool) : Tree (imp (atNames localized r) (original r)) := by
  have u : Seq [atNames localized r] (atNames localized r) := Seq.top
  have v : Seq [ex 4 (content localized r),atNames localized r] (ex 4 (content localized r)) := Seq.top
  have w : Seq [content localized r,ex 4 (content localized r),atNames localized r]
      (content localized r) := Seq.top
  have a := leave w.first (clear (by cases r <;> decide)) (by decide) (by decide) (by decide)
  have b := leave w.second.first (clear (by cases r <;> decide)) (by decide) (by decide) (by decide)
  have t := Seq.witness 3 (Seq.witness 4 (a.pair (b.pair w.second.second)))
  have s := v.obtainEx t (clear (by cases r <;> decide)) (by cases r <;> decide)
  have h : Seq [atNames localized r] (atNames vacuous r) :=
    u.obtainEx s (clear (by cases r <;> decide)) (by cases r <;> decide)
  have g : Seq [atNames localized r] (original r) := Alpha.convert h (by cases r <;> decide)
  exact g.intro.proof

open LTF.A.Model
open PropositionalRows (Matched)
variable {M : Type} [Ops M]

def zero : M := A.Model.node 1 (num 0) (num 0)
def input (r : Bool) : M := A.Model.node (if r then 6 else 7) zero zero

def src (r : Bool) : M :=
  let d : M := num 0
  Translate.atom d (Translate.emptyAt d) (Translate.emptyAt (S d))
    (if r then Source.equal else Source.member)

def dst (r : Bool) : M :=
  let d : M := num 0
  Translate.atomAt d (Translate.localZero (add d (num 3)))
    (Translate.localZero (add (S d) (num 3))) (if r then Source.equal else Source.member)

variable [IsPA M]

private theorem src_code (r : Bool) : (num (toB (original r)).code : M) = src r := by
  rw [← ZFAx.structural_num]
  cases r <;> rfl

private theorem dst_code (r : Bool) : (num (toB (atNames localized r)).code : M) = dst r := by
  have x : add (num 0 : M) (num 3) = S (S (S (num 0))) := by
    rw [zero_add,numeral 2,numeral 1,numeral 0]
  have y : add (S (num 0 : M)) (num 3) = S (S (S (S (num 0)))) := by
    rw [← numeral 0,← num_add]
    change (num 4 : M) = _
    rw [numeral 3,numeral 2,numeral 1,numeral 0]
  simp only [dst,Translate.atomAt,Translate.localZero,← ZFAx.structural_num,x,y]
  cases r <;> rfl

theorem matched (r : Bool) : Matched (input r : M) (src r) := by
  have u := Natural.fromTree (M := M) (forward r)
  have v := Natural.fromTree (M := M) (backward r)
  rw [src_code,dst_code] at u v
  refine ⟨dst r,?_,u,v⟩
  let d : M := num 0
  have left := Translate.zero_row d (S (S d)) (add d (num 3))
  have right := Translate.zero_row d (S (S d)) (add (S d) (num 3))
  cases r
  · exact Translate.member_row left right
  · exact Translate.equal_row left right

variable {B c l d z f : M}

private theorem pairEq {i j k n : M} : pair i j = pair k n ↔ i = k ∧ j = n :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

private theorem emptySeen (ok : Translate.Checked B c l) (e : H.Seen B c l 0 [d,zero,z,f]) :
    f = Translate.emptyAt z := by
  obtain ⟨i,hi,di⟩ := e
  obtain ⟨q,hq,st⟩ := ok i hi
  rw [H.digit_unique hq di] at st
  simpa [Translate.ValRow,zero,A.Model.node,pairEq,num_inj] using st.term

theorem actual (r : Bool) (ok : Translate.Checked B c l)
    (e : H.Seen B c l 1 [num 0,input r,f]) : Matched (input r) f := by
  obtain ⟨i,hi,di⟩ := e
  obtain ⟨q,hq,st⟩ := ok i hi
  rw [H.digit_unique hq di] at st
  rcases st.matrix with ⟨bad,_⟩|⟨a,b,g,k,row⟩
  · cases r <;> simp [input,A.Model.node,pairEq,num_inj] at bad
  rcases row with ⟨ha,hb,atRel⟩|⟨_,_,bad⟩|⟨_,_,bad⟩
  · rcases atRel with ⟨eq,ef⟩|⟨eq,ef⟩
    · cases r
      · simp [input,A.Model.node,pairEq,num_inj] at eq
      · obtain ⟨rfl,rfl⟩ := pair_inj (pair_inj eq).2
        rw [ef,emptySeen ok (Source.earlier hi ha),emptySeen ok (Source.earlier hi hb)]
        exact matched true
    · cases r
      · obtain ⟨rfl,rfl⟩ := pair_inj (pair_inj eq).2
        rw [ef,emptySeen ok (Source.earlier hi ha),emptySeen ok (Source.earlier hi hb)]
        exact matched false
      · simp [input,A.Model.node,pairEq,num_inj] at eq
  · cases r <;> simp [input,A.Model.node,pairEq,num_inj] at bad
  · cases r <;> simp [input,A.Model.node,pairEq,num_inj] at bad

def Other (B c l : M) := ∀ p f, H.Seen B c l 1 [num 0,p,f] →
  PropositionalRows.Boundary p → Syntax.Formed f → (∀ r, p ≠ input r) → Matched p f

theorem leaves (ok : Translate.Checked B c l) (other : Other B c l) :
    PropositionalRows.Leaves B c l := by
  intro p f e b w
  by_cases h : ∃ r, p = input r
  · obtain ⟨r,rfl⟩ := h
    exact actual r ok e
  · exact other p f e b w (fun r eq => h ⟨r,eq⟩)

#check actual
#print axioms actual
#print axioms leaves

end LTF.B.FromTape.ZeroAtoms
