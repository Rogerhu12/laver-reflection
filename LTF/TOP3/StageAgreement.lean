import LTF.TOP3.Stage

/-!
# Comparing restrictions of rank histories

Agreement uses one separated set of disagreements below the
comparison index. Truncation filters the given graph by first
coordinate. The recursion still quantifies over all ambient subsets.
-/
namespace LTF.TOP3.Stage
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (Rule)
open LTF.TOP2 (separate)
variable {α : Type} {r : α → α → Prop} {f g i k l X Y V : α} {θ : Nat → α}

def rules (r : α → α → Prop) (f : α) :=
  ∀ i A, Entry r f i A → Rule r f i A

def totalBelow (r : α → α → Prop) (f i : α) :=
  ∀ j, r j i → ∃ B, Entry r f j B

def differs (r : α → α → Prop) (f g i : α) :=
  ∃ x y, Entry r f i x ∧ Entry r g i y ∧ x ≠ y

private theorem holdsNo {m : Nat} (p : Scoped m) :
    Holds r θ (neg p).body ↔ ¬ Holds r θ p.body := Iff.rfl

theorem readConflict : Holds r θ conflict.body ↔ differs r (θ 1) (θ 2) (θ 0) := by
  simp only [conflict,holds_ex,holds_conj,holds_entry,holdsNo,holds_eq,
    u₂,read_old,read_new,differs,ne_eq]
  <;> rfl

variable (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) (cuts : Cuts r)
  (reg : Minimal r) (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
  (put : Critical.Adjoin r)

include extn in
private theorem agreeStep (a : rules r f) (b : rules r g)
    (l : totalBelow r f i) (u : totalBelow r g i)
    (left : Entry r f i X) (right : Entry r g i Y)
    (known : ∀ j, r j i → ¬ differs r f g j) : X = Y := by
  apply extn
  intro z
  refine (a _ _ left z).trans (Iff.trans ?_ (b _ _ right z).symm)
  constructor
  · rintro ⟨j,B,hj,e,s⟩
    obtain ⟨C,d⟩ := u j hj
    have eq : B = C := Classical.byContradiction (fun no => known j hj ⟨B,C,e,d,no⟩)
    exact ⟨j,B,hj,eq.symm ▸ d,s⟩
  · rintro ⟨j,C,hj,d,s⟩
    obtain ⟨B,e⟩ := l j hj
    have eq : B = C := Classical.byContradiction (fun no => known j hj ⟨B,C,e,d,no⟩)
    exact ⟨j,C,hj,eq ▸ e,s⟩

include cuts reg extn in
theorem agreementAt (cl : G.Closed r i) (a : rules r f) (b : rules r g)
    (l : totalBelow r f i) (u : totalBelow r g i)
    (left : Entry r f i X) (right : Entry r g i Y) : X = Y := by
  let σ := fun j : Nat => if j = 1 then f else g
  obtain ⟨D,h⟩ := separate (p := conflict.body) (cuts .disagreement) σ i
  have row (x) : r x D ↔ r x i ∧ differs r f g x :=
    (h x).trans (and_congr Iff.rfl (readConflict (r := r) (θ := setAt σ 0 x)))
  apply agreeStep extn a b l u left right
  intro j ji d
  obtain ⟨k,hit,least⟩ := reg D ⟨j,(row j).mpr ⟨ji,d⟩⟩
  obtain ⟨ki,B,C,e,v,no⟩ := (row k).mp hit
  exact no (agreeStep extn a b (fun z h => l z (cl k ki z h))
    (fun z h => u z (cl k ki z h)) e v
    (fun z h out => least z h ((row z).mpr ⟨cl k ki z h,out⟩)))

include sep reg extn in
theorem agreement (cl : G.Closed r i) (a : rules r f) (b : rules r g)
    (l : totalBelow r f i) (u : totalBelow r g i)
    (left : Entry r f i X) (right : Entry r g i Y) : X = Y :=
  agreementAt (Cuts.ofAll sep) reg extn cl a b l u left right

include cuts reg extn in
theorem uniqueValueAt (ord : G.Ordinal r i)
    (left : H6.Rank.Stage r i X) (right : H6.Rank.Stage r i Y) : X = Y := by
  obtain ⟨D,f,s,h,e,a⟩ := left
  obtain ⟨E,g,t,k,v,b⟩ := right
  refine agreementAt cuts reg extn ord.1 a b ?_ ?_ e v
  · intro z hz
    obtain ⟨B,hB,_⟩ := h.2 z ((s z).mpr (.inl hz))
    exact ⟨B,hB⟩
  · intro z hz
    obtain ⟨B,hB,_⟩ := k.2 z ((t z).mpr (.inl hz))
    exact ⟨B,hB⟩

include sep reg extn in
theorem uniqueValue (ord : G.Ordinal r i)
    (left : H6.Rank.Stage r i X) (right : H6.Rank.Stage r i Y) : X = Y :=
  uniqueValueAt (Cuts.ofAll sep) reg extn ord left right

theorem readKeep : Holds r θ keep.body ↔ ∃ i A, r i (θ 1) ∧ Pair r (θ 0) i A := by
  simp only [keep,holds_ex,holds_conj,holds_mem,holds_pair,u₂,read_old,read_new]
  <;> rfl

include cuts in
theorem filterEntriesAt (f D : α) :
    ∃ g, (∀ z, r z g → ∃ i A, r i D ∧ Pair r z i A) ∧
      (∀ i A, Entry r g i A ↔ r i D ∧ Entry r f i A) := by
  obtain ⟨g,h⟩ := separate (p := keep.body) (cuts .restrict) (fun _ => D) f
  have row (z) : r z g ↔ r z f ∧ ∃ i A, r i D ∧ Pair r z i A :=
    (h z).trans (and_congr Iff.rfl (readKeep (r := r) (θ := setAt (fun _ => D) 0 z)))
  refine ⟨g,fun z hz => ((row z).mp hz).2,?_⟩
  intro i A
  constructor
  · rintro ⟨z,m,p⟩
    obtain ⟨n,j,B,jd,q⟩ := (row z).mp m
    have eq := (G.op_unique (r := r) (p := z) (x := i) (y := A)
      (a := j) (b := B) p q).1
    exact ⟨eq.symm ▸ jd,z,n,p⟩
  · rintro ⟨id,z,n,p⟩
    exact ⟨z,(row z).mpr ⟨n,i,A,id,p⟩,p⟩

include sep in
theorem filterEntries (f D : α) :
    ∃ g, (∀ z, r z g → ∃ i A, r i D ∧ Pair r z i A) ∧
      (∀ i A, Entry r g i A ↔ r i D ∧ Entry r f i A) :=
  filterEntriesAt (Cuts.ofAll sep) f D


include cuts put in
theorem lowerAt (ord : G.Ordinal r l) (high : H6.Rank.Stage r l V) (il : r i l) :
    ∃ X, H6.Rank.Stage r i X ∧ r X V := by
  obtain ⟨Δ,f,hs,total,last,rule⟩ := high
  obtain ⟨D,q⟩ := put i i
  have succ : B.IsSucc r i D := q
  have sub (z) (zd : r z D) : r z Δ := by
    apply (hs z).mpr
    apply Or.inl
    rcases (q z).mp zd with h|h
    · exact ord.1 i il z h
    · exact h.symm ▸ il
  have cl : G.Closed r D := by
    intro x xd z zx
    apply (q z).mpr
    apply Or.inl
    rcases (q x).mp xd with h|h
    · exact (ord.down il).1 x h z zx
    · exact h ▸ zx
  obtain ⟨g,row,filter⟩ := filterEntriesAt cuts f D
  have idom : r i D := (q i).mpr (.inr rfl)
  obtain ⟨A,a,_⟩ := total.2 i (sub i idom)
  refine ⟨A,⟨D,g,succ,⟨row,?_⟩,(filter _ _).mpr ⟨idom,a⟩,?_⟩,
    (rule _ _ last A).mpr ⟨i,A,il,a,fun _ e => e⟩⟩
  · intro z h
    obtain ⟨B,b,u⟩ := total.2 z (sub z h)
    exact ⟨B,(filter z B).mpr ⟨h,b⟩,fun C c => u C ((filter z C).mp c).2⟩
  · intro j B e x
    obtain ⟨jd,d⟩ := (filter j B).mp e
    refine (rule j B d x).trans ?_
    constructor
    · rintro ⟨k,C,kj,c,s⟩
      exact ⟨k,C,kj,(filter k C).mpr ⟨cl _ jd _ kj,c⟩,s⟩
    · rintro ⟨k,C,kj,c,s⟩
      exact ⟨k,C,kj,((filter k C).mp c).2,s⟩

include sep put in
theorem lower (ord : G.Ordinal r l) (high : H6.Rank.Stage r l V) (il : r i l) :
    ∃ X, H6.Rank.Stage r i X ∧ r X V :=
  lowerAt (Cuts.ofAll sep) put ord high il

include cuts reg extn put in
theorem growAt (ord : G.Ordinal r l) (high : H6.Rank.Stage r l V)
    (il : r i l) (small : H6.Rank.Stage r i X) : r X V := by
  obtain ⟨Y,p,m⟩ := lowerAt cuts put ord high il
  exact (uniqueValueAt cuts reg extn (ord.down il) p small) ▸ m

include sep reg extn put in
theorem grow (ord : G.Ordinal r l) (high : H6.Rank.Stage r l V)
    (il : r i l) (small : H6.Rank.Stage r i X) : r X V :=
  growAt (Cuts.ofAll sep) reg extn put ord high il small

#print axioms uniqueValue
#print axioms lower
#print axioms grow
end LTF.TOP3.Stage
