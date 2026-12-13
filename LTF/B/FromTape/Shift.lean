import LTF.B.FromTape.OpenWitness
import LTF.A.DefTerm

/-! Opening a formula at an internal name. A certificate is a bounded
set of pairs closed under child obligations. The bound may grow when
two subcertificates are joined. No external induction on internal
formula codes is used. -/
namespace LTF.B.FromTape.Fresh
open LTF.A.Model
open Source (equal member impS negS allS Change)
open LTF.B.FromTape.Syntax (Formed)
open Replacement (Next)
variable {M : Type} [Ops M] {x t a b u v i j k l s r : M}

private def Table (k s a b : M) := lt (pair a b) k ∧ bit s (pair a b)
private def Rule (x t : M) (P : M → M → Prop) (a b : M) :=
  lt a t ∧ Formed a ∧ Formed b ∧ Next x t P a b
private def Closed (x t k s : M) :=
  ∀ a b, Table k s a b → Rule x t (Table k s) a b

def Shift (x t a b : M) := ∃ k s, Closed x t k s ∧ Table k s a b

theorem definableShift (x t : M) : Definable₂ (Shift x t) := by
  have dw := Syntax.formed_def (M := M)
  unfold Definable₂ Shift Closed Rule Next Change equal member negS impS allS H.pack Table
  simp only [List.foldr]
  unfold bit pair S
  definable

theorem shiftFour : Definable₄ (Shift (M := M)) := by
  have dw := Syntax.formed_def (M := M)
  unfold Definable₄ Shift Closed Rule Next Change equal member negS impS allS H.pack Table
  simp only [List.foldr]
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dp_bit
    | apply app₁ dw
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

private theorem mono {P Q : M → M → Prop} (h : Rule x t P a b)
    (f : ∀ i j, P i j → Q i j) : Rule x t Q a b := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rcases h.2.2.2 with e|⟨i,j,p,q,m⟩|⟨i,j,k,l,p,q,m,n⟩|⟨i,j,k,p,q,m⟩
  · exact .inl e
  · exact .inr (.inl ⟨i,j,p,q,f _ _ m⟩)
  · exact .inr (.inr (.inl ⟨i,j,k,l,p,q,f _ _ m,f _ _ n⟩))
  · exact .inr (.inr (.inr ⟨i,j,k,p,q,m.imp id (fun h => ⟨h.1,f _ _ h.2⟩)⟩))

theorem Shift.view (h : Shift x t a b) :
    lt a t ∧ Formed a ∧ Formed b ∧ Next x t (Shift x t) a b := by
  obtain ⟨k,s,c,r⟩ := h
  exact mono (c _ _ r) (fun _ _ h => ⟨k,s,c,h⟩)

variable [IsPA M]

private theorem union (hk : Closed x t k s) (hl : Closed x t l r)
    (h : Rule x t (fun i j => Table k s i j ∨ Table l r i j) a b) :
    Shift x t a b := by
  let w := pair (pair k l) (pair a b)
  let P := fun z => (lt z k ∧ bit s z) ∨ (lt z l ∧ bit r z) ∨ z = pair a b
  have dp : Definable P := by
    unfold P bit pair S
    definable
  obtain ⟨m,_,hm⟩ := comprehension dp w
  have left (i j : M) (e : Table k s i j) : Table w m i j := by
    have hw : lt (pair i j) w := lt_trans e.1 (lt_trans (fst_lt_pair _ _) (fst_lt_pair _ _))
    exact ⟨hw,(hm _ hw).mpr (.inl e)⟩
  have right (i j : M) (e : Table l r i j) : Table w m i j := by
    have hw : lt (pair i j) w := lt_trans e.1 (lt_trans (snd_lt_pair _ _) (fst_lt_pair _ _))
    exact ⟨hw,(hm _ hw).mpr (.inr (.inl e))⟩
  have hw : lt (pair a b) w := snd_lt_pair _ _
  refine ⟨w,m,?_,hw,(hm _ hw).mpr (.inr (.inr rfl))⟩
  intro i j e
  rcases (hm _ e.1).mp e.2 with n|n|n
  · exact mono (hk i j n) left
  · exact mono (hl i j n) right
  · obtain ⟨rfl,rfl⟩ := pair_inj n
    exact mono h (fun i j e => e.elim (left i j) (right i j))

private theorem vacuous (x t : M) : Closed x t (num 0) (num 0) :=
  fun _ _ h => (not_lt_zero _ h.1).elim

private theorem leaf (ha : lt a t) (w : Formed a) (v : Formed b)
    (h : Next x t (fun _ _ => False) a b) : Shift x t a b :=
  union (vacuous x t) (vacuous x t)
    (mono (P := fun _ _ => False) (Q := fun i j => Table (num 0) (num 0) i j ∨ Table (num 0) (num 0) i j) ⟨ha,w,v,h⟩ (fun _ _ e => e.elim))

theorem Shift.neg (h : Shift x t a b) (small : lt (negS a) t) :
    Shift x t (negS a) (negS b) := by
  obtain ⟨_,wa,wb,_⟩ := h.view
  obtain ⟨k,s,c,e⟩ := h
  exact union c c ⟨small,Syntax.neg wa,Syntax.neg wb,.inr (.inl ⟨a,b,rfl,rfl,.inl e⟩)⟩

theorem Shift.imp (h : Shift x t a b) (g : Shift x t u v) (small : lt (impS a u) t) :
    Shift x t (impS a u) (impS b v) := by
  obtain ⟨_,wa,wb,_⟩ := h.view
  obtain ⟨_,wu,wv,_⟩ := g.view
  obtain ⟨k,s,c,e⟩ := h
  obtain ⟨l,r,d,f⟩ := g
  exact union c d ⟨small,Syntax.imp wa wu,Syntax.imp wb wv,
    .inr (.inr (.inl ⟨a,u,b,v,rfl,rfl,.inl e,.inr f⟩))⟩

theorem Shift.all (h : Shift x t a b) (hi : i ≠ x) (small : lt (allS i a) t) :
    Shift x t (allS i a) (allS i b) := by
  obtain ⟨_,wa,wb,_⟩ := h.view
  obtain ⟨k,s,c,e⟩ := h
  exact union c c ⟨small,Syntax.all i wa,Syntax.all i wb,
    .inr (.inr (.inr ⟨i,a,b,rfl,rfl,.inr ⟨hi,.inl e⟩⟩))⟩

private theorem choice (x t i : M) : ∃ u, Change x t i u := by
  by_cases e : i = x
  · exact ⟨t,.inl ⟨e,rfl⟩⟩
  · exact ⟨i,.inr ⟨e,rfl⟩⟩

theorem openAt (x : M) (wa : Formed a) (h : lt a t) : ∃ b, Shift x t a b := by
  let P := fun n => Formed n → lt n t → ∃ b, Shift x t n b
  have dp : Definable P := by
    have dw := Syntax.formed_def (M := M)
    have dr := definableShift x t
    unfold P
    definable
  suffices p : P a from p wa h
  apply strong_induction_on a dp
  intro n ih w small
  have sub := Syntax.map (Syntax.unfolded w)
    (Q := fun j => Formed j ∧ ∃ b, Shift x t j b)
    (fun j hj u => ⟨u,ih j hj u (lt_trans hj small)⟩)
  rcases sub with ⟨i,j,e⟩|⟨a,rfl,_,b,r⟩|⟨a,u,rfl,⟨_,b,r⟩,_,v,s⟩|⟨i,a,rfl,_,b,r⟩
  · obtain ⟨u,hu⟩ := choice x t i
    obtain ⟨v,hv⟩ := choice x t j
    rcases e with rfl|rfl
    · exact ⟨_,leaf small w (Syntax.eqF u v) (.inl ⟨i,j,u,v,hu,hv,.inl ⟨rfl,rfl⟩⟩)⟩
    · exact ⟨_,leaf small w (Syntax.memF u v) (.inl ⟨i,j,u,v,hu,hv,.inr ⟨rfl,rfl⟩⟩)⟩
  · exact ⟨_,r.neg small⟩
  · exact ⟨_,r.imp s small⟩
  · by_cases e : i = x
    · exact ⟨_,leaf small w w (.inr (.inr (.inr ⟨i,a,a,rfl,rfl,.inl ⟨e,rfl⟩⟩)))⟩
    · exact ⟨_,r.all e small⟩

theorem forward : Replacement.Graph x t (Shift x t) :=
  ⟨definableShift x t,fun h => h.view.2.2.2⟩

end LTF.B.FromTape.Fresh
