import LTF.H6.Propositional

/-! Equality replacement at arbitrary internal Boolean formulas.
The simultaneous traversal certificate stores pairs of syntax codes.
It contains neither assignments nor truth bits. -/
namespace LTF.H6.Replacement
open Laver.Arith
open LTF.A.Model
open BoolSigns
open Diagonal (Lookup atom)
open Choice (Choices Mask negCode)

variable {M : Type} [Ops M]

def changeIndex (x y i j : M) := (i = x ∧ j = y) ∨ (i ≠ x ∧ j = i)

def step (t x y a d : M) :=
  ∃ i j u v, (changeIndex x y i u ∧ changeIndex x y j v ∧
      ((a = atom 0 i j ∧ d = atom 0 u v) ∨ (a = atom 1 i j ∧ d = atom 1 u v))) ∨
    (a = negCode i ∧ d = negCode u ∧ mark t i u) ∨
    (a = atom 3 i j ∧ d = atom 3 u v ∧ mark t i u ∧ mark t j v)

def Traversal (x y a d : M) :=
  ∃ t, mark t a d ∧ ∀ c q, mark t c q → step t x y c q

variable [IsPA M] {x y a d t e p s r u : M} {D : M → Prop} {W : Choices M}

theorem renamed {i j z : M} (same : ∀ v w, Lookup e x v → Lookup e y w → v = w)
    (f : changeIndex x y i j) (g : Lookup e i z) : Lookup e j z := by
  rcases f with ⟨eqx,eqy⟩ | ⟨_,rfl⟩
  · rw [eqx] at g
    rw [eqy]
    obtain ⟨w,k⟩ := Diagonal.existsLookup e y
    rw [same z w g k]
    exact k
  · exact g

/-- Comparison needs only the actual visits to both roots. The
induction predicate ranges over internal formula codes. -/
theorem matchMasks {b k : M} (tr : Traversal x y a d)
    (same : ∀ v w, Lookup e x v → Lookup e y w → v = w)
    (f : Mask D W b p s) (g : Mask D W k r u)
    (l : mark p a e) (m : mark r d e) : mark s a e ↔ mark u d e := by
  obtain ⟨t,root,check⟩ := tr
  let R := fun c => ∀ q, mark t c q → mark p c e → mark r q e → (mark s c e ↔ mark u q e)
  have dp : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_imp
    · apply dp_mark <;> definable
    apply dp_imp
    · apply dp_mark <;> definable
    apply dp_imp
    · apply dp_mark <;> definable
    apply dp_iff <;> apply dp_mark <;> definable
  suffices R a from this d root l m
  apply strong_induction_on a dp
  intro c ih q h hc hq
  obtain ⟨i,j,v,w,⟨ri,rj,⟨ca,qa⟩|⟨ca,qa⟩⟩|⟨ca,qa,hv⟩|⟨ca,qa,hv,hw⟩⟩ := check c q h
  · obtain ⟨z,hz⟩ := Diagonal.existsLookup e i
    obtain ⟨o,ho⟩ := Diagonal.existsLookup e j
    have left := ((f _ _ hc).2.1 i j z o hz ho).1 ca
    have right := ((g _ _ hq).2.1 v w z o (renamed same ri hz) (renamed same rj ho)).1 qa
    exact left.trans right.symm
  · obtain ⟨z,hz⟩ := Diagonal.existsLookup e i
    obtain ⟨o,ho⟩ := Diagonal.existsLookup e j
    have left := ((f _ _ hc).2.1 i j z o hz ho).2 ca
    have right := ((g _ _ hq).2.1 v w z o (renamed same ri hz) (renamed same rj ho)).2 qa
    exact left.trans right.symm
  · obtain ⟨a₁,k₁⟩ := ((f _ _ hc).2.2.1 i).1 ca
    obtain ⟨a₂,k₂⟩ := ((g _ _ hq).2.2.1 v).1 qa
    have step := ih i (by rw [ca]; exact Choice.negSmall i) v hv a₁ a₂
    exact k₁.trans ((not_congr step).trans k₂.symm)
  · obtain ⟨a₁,b₁,k₁⟩ := ((f _ _ hc).2.2.1 i).2 j ca
    obtain ⟨a₂,b₂,k₂⟩ := ((g _ _ hq).2.2.1 v).2 w qa
    have left := ih i (by rw [ca]; exact Choice.leftSmall _ _ _) v hv a₁ a₂
    have right := ih j (by rw [ca]; exact Choice.rightSmall _ _ _) w hw b₁ b₂
    exact k₁.trans ((imp_congr left right).trans k₂.symm)

theorem replaceAt (tr : Traversal x y a d) (fa : Decided D W e a) (fd : Decided D W e d) :
    Choice.Positive D W (atom 3 (atom 0 x y) (atom 3 a d)) e := by
  obtain ⟨z,hz⟩ := Diagonal.existsLookup e x
  obtain ⟨o,ho⟩ := Diagonal.existsLookup e y
  obtain ⟨P,h⟩ := fa.realized
  obtain ⟨Q,k⟩ := fd.realized
  apply ((eqRealized hz ho).imp (h.imp k)).yes
  intro eq pos
  have same (v w : M) (a : Lookup e x v) (b : Lookup e y w) : v = w :=
    (Diagonal.unique a hz).trans (eq.trans (Diagonal.unique ho b))
  obtain ⟨_,_,l,s,f⟩ := h (num 0)
  obtain ⟨_,_,m,t,g⟩ := k (num 0)
  exact t.mp ((matchMasks tr same f g l m).mp (s.mpr pos))

/-- Each half of the paired syntax certificate is a formation
certificate. Projection uses bounded comprehension in the model. -/
theorem formed (tr : Traversal x y a d) : Boolean a ∧ Boolean d := by
  obtain ⟨t,root,check⟩ := tr
  have left : Definable (fun c => ∃ q, mark t c q) := by
    unfold Definable
    apply dp_ex
    apply dp_mark <;> definable
  have right : Definable (fun q => ∃ c, mark t c q) := by
    unfold Definable
    apply dp_ex
    apply dp_mark <;> definable
  obtain ⟨p,hp,_⟩ := Names.code_of left t (by
    rintro c ⟨q,h⟩
    exact lt_trans (fst_lt_pair c q) (Names.bit_lt h))
  obtain ⟨s,hs,_⟩ := Names.code_of right t (by
    rintro q ⟨c,h⟩
    exact lt_trans (snd_lt_pair c q) (Names.bit_lt h))
  constructor
  · refine ⟨p,(hp a).mpr ⟨d,root⟩,?_⟩
    intro c hc
    obtain ⟨q,h⟩ := (hp c).mp hc
    obtain ⟨i,j,v,w,⟨_,_,⟨l,_⟩|⟨l,_⟩⟩|⟨l,_,u⟩|⟨l,_,u,k⟩⟩ := check c q h
    · exact ⟨i,j,.inl l⟩
    · exact ⟨i,j,.inr (.inl l)⟩
    · exact ⟨i,j,.inr (.inr (.inl ⟨l,(hp i).mpr ⟨v,u⟩⟩))⟩
    · exact ⟨i,j,.inr (.inr (.inr ⟨l,(hp i).mpr ⟨v,u⟩,(hp j).mpr ⟨w,k⟩⟩))⟩
  · refine ⟨s,(hs d).mpr ⟨a,root⟩,?_⟩
    intro q hq
    obtain ⟨c,h⟩ := (hs q).mp hq
    obtain ⟨i,j,v,w,⟨_,_,⟨_,l⟩|⟨_,l⟩⟩|⟨_,l,u⟩|⟨_,l,u,k⟩⟩ := check c q h
    · exact ⟨v,w,.inl l⟩
    · exact ⟨v,w,.inr (.inl l)⟩
    · exact ⟨v,w,.inr (.inr (.inl ⟨l,(hs v).mpr ⟨i,u⟩⟩))⟩
    · exact ⟨v,w,.inr (.inr (.inr ⟨l,(hs v).mpr ⟨i,u⟩,(hs w).mpr ⟨j,k⟩⟩))⟩

theorem replaceCode (w : Form 4) (h : M) (tr : Traversal x y a d) :
    Choice.Valid (Tower.names h) (Choice.chart w) (atom 3 (atom 0 x y) (atom 3 a d)) :=
  fun e _ => replaceAt tr (decideBoolean w h e a (formed tr).1)
    (decideBoolean w h e d (formed tr).2)

open Choice (atomT negativeT bitF validF)
open Names.Code (alt sat_alt)
variable {n : Nat}

def changeF (x y i j : Term n) : Form n :=
  alt (.and (.eq i x) (.eq j y)) (.and (.neg (.eq i x)) (.eq j i))

def rowF (t x y a d i j u v : Term n) : Form n :=
  let atoms := alt (.and (.eq a (atomT 0 i j)) (.eq d (atomT 0 u v)))
                   (.and (.eq a (atomT 1 i j)) (.eq d (atomT 1 u v)))
  let neg := Form.and (.eq a (negativeT i)) (.and (.eq d (negativeT u)) (bitF t i u))
  let impl := Form.and (.eq a (atomT 3 i j))
    (.and (.eq d (atomT 3 u v)) (.and (bitF t i u) (bitF t j v)))
  alt (.and (changeF x y i u) (.and (changeF x y j v) atoms)) (alt neg impl)

def stepF (t x y a d : Term n) : Form n :=
  .ex (.ex (.ex (.ex (rowF t.lift.lift.lift.lift x.lift.lift.lift.lift
    y.lift.lift.lift.lift a.lift.lift.lift.lift d.lift.lift.lift.lift
    (.var 3) (.var 2) (.var 1) (.var 0)))))

def traversalF (x y a d : Term n) : Form n :=
  .ex (.and (bitF (.var 0) a.lift d.lift)
    (.all (.all (.imp (bitF (.var 2) (.var 1) (.var 0))
      (stepF (.var 2) x.lift.lift.lift y.lift.lift.lift (.var 1) (.var 0))))))

theorem sat_step (ρ : Fin n → M) (t x y a d : Term n) :
    sat ρ (stepF t x y a d) ↔ step (val ρ t) (val ρ x) (val ρ y) (val ρ a) (val ρ d) := by
  simp only [stepF,rowF,changeF,sat_ex,sat_alt,sat_and,sat,Choice.sat_bitF,
    Choice.val_atom,Choice.val_negative,val_lift]
  <;> rfl

theorem sat_traversal (ρ : Fin n → M) (x y a d : Term n) :
    sat ρ (traversalF x y a d) ↔ Traversal (val ρ x) (val ρ y) (val ρ a) (val ρ d) := by
  simp only [traversalF,sat_ex,sat_and,sat,Choice.sat_bitF,sat_step,val_lift]
  <;> rfl

theorem replacementPA (w : Form 4) (h x y a d : Term n) :
    Proof [] (.imp (traversalF x y a d)
      (validF w h (atomT 3 (atomT 0 x y) (atomT 3 a d)))) := by
  apply I.consequence
  intro A o pa ρ _
  rw [sat,sat_traversal,Choice.sat_valid]
  exact replaceCode w (val ρ h)

/-- The familiar substitution of equals in the left argument of
membership, with no syntactic assumptions or index restrictions. -/
theorem memberPA (w : Form 4) (h x y z : Term n) :
    Proof [] (validF w h (atomT 3 (atomT 0 x y)
      (atomT 3 (atomT 1 x z) (atomT 1 y z)))) := by
  apply I.consequence
  intro A o pa ρ _
  rw [Choice.sat_valid]
  intro e _
  obtain ⟨r,hr⟩ := Diagonal.existsLookup e (val ρ x)
  obtain ⟨s,hs⟩ := Diagonal.existsLookup e (val ρ y)
  obtain ⟨t,ht⟩ := Diagonal.existsLookup e (val ρ z)
  apply ((eqRealized hr hs).imp ((memRealized hr ht).imp (memRealized hs ht))).yes
  rintro rfl p
  exact p

#print axioms matchMasks
#print axioms formed
#print axioms replacementPA
#print axioms memberPA
end LTF.H6.Replacement
