import LTF.A.ArithmeticNum
import LTF.A.DropModel
import LTF.A.Relations

/-!
# Inverting term graphs and comparing cutoffs

The final transition is recovered using comprehension for the definable
relation of one-step conclusions from the least graph. Uniqueness then
uses induction on syntax codes *inside* the model. The two computations
can have different cutoffs.
-/
namespace LTF.A.Model
variable {M : Type} [Ops M]

def TLast (B c a v : M) : Prop :=
  ∃ x, lt x B ∧ ∃ y, lt y B ∧ ∃ u, lt u B ∧ ∃ w, lt w B ∧
    TStep (fun d z => TB B d a z) a c v x y u w

set_option maxHeartbeats 1000000 in
theorem tb_def (B a : M) : Definable₂ (fun c v => TB B c a v) := by
  have dg := gets_def a
  unfold Definable₂ TB TClosed TStep node mark bit pair S
  definable

set_option maxHeartbeats 600000 in
theorem tlast_def (B a : M) : Definable₂ (fun c v => TLast B c a v) := by
  have d := tb_def B a
  have dg := gets_def a
  unfold Definable₂ TLast TStep node pair S
  definable

variable {B C c a v w x y u : M}

theorem TStep.map {R Q : M → M → Prop} (h : TStep R a c v x y u w)
    (left : R x u → Q x u) (right : R y w → Q y w) : TStep Q a c v x y u w := by
  rcases h with h|h|⟨e,h|⟨f,h⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨left e,.inl h⟩)
  · exact .inr (.inr ⟨left e,.inr ⟨right f,h⟩⟩)

theorem tb_step (hc : lt c B) (hv : lt v B) (hx : lt x B) (hy : lt y B)
    (hu : lt u B) (hw : lt w B)
    (st : TStep (fun d z => TB B d a z) a c v x y u w) : TB B c a v := by
  refine ⟨hc,hv,?_⟩
  intro s hs cl
  exact cl _ hc _ hv _ hx _ hy _ hu _ hw
    (st.map (fun l => l.2.2 s hs cl) (fun r => r.2.2 s hs cl))

theorem TLast.tb (st : TLast B c a v) (hc : lt c B) (hv : lt v B) : TB B c a v := by
  obtain ⟨_,hx,_,hy,_,hu,_,hw,f⟩ := st
  exact tb_step hc hv hx hy hu hw f

variable [IsPA M]

theorem tb_last (h : TB B c a v) : TLast B c a v := by
  obtain ⟨s,hs,mem⟩ := square (tlast_def B a) B
  have cl : TClosed B s a := by
    intro d hd z hz i hi j hj l hl r hr e
    apply (mem _ _ hd hz).mpr
    refine ⟨i,hi,j,hj,l,hl,r,hr,?_⟩
    exact e.map (fun m => ((mem _ _ hi hl).mp m).tb hi hl)
                (fun m => ((mem _ _ hj hr).mp m).tb hj hr)
  exact (mem _ _ h.1 h.2.1).mp (h.2.2 s hs cl)

theorem strong_induction_on {P : M → Prop} (t : M) (hp : Definable P)
    (step : ∀ i, (∀ j, lt j i → P j) → P i) : P t := by
  apply step
  apply induction_on (P := fun i => ∀ j, lt j i → P j) t (by definable)
  · exact fun j h => False.elim (not_lt_zero j h)
  · intro i ih j h
    rcases lt_succ.mp h with e|rfl
    · exact ih j e
    · exact step _ ih

theorem node_left (i : Nat) (x y : M) : lt x (node i x y) :=
  lt_trans (fst_lt_pair x y) (snd_lt_pair _ _)

theorem node_right (i : Nat) (x y : M) : lt y (node i x y) :=
  lt_trans (snd_lt_pair x y) (snd_lt_pair _ _)

theorem node_eq {i j : Nat} {r t : M} :
    node i x y = node j r t ↔ i = j ∧ x = r ∧ y = t := by
  refine ⟨node_inj,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

private theorem compare_steps (h : TLast B c a v) (k : TLast C c a w)
    (ih : ∀ d, lt d c → ∀ r t, TB B d a r → TB C d a t → r = t) : v = w := by
  obtain ⟨i,_,j,_,p,_,q,_,g⟩ := h
  obtain ⟨i',_,j',_,p',_,q',_,f⟩ := k
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,e⟩ |
    ⟨l,⟨rfl,rfl⟩ | ⟨r,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩⟩ <;>
      simp [TStep,node_eq] at f
  · exact f.symm
  · obtain ⟨rfl,e'⟩ := f
    exact gets_unique e e'
  · obtain ⟨l',rfl,rfl⟩ := f
    exact congrArg S (ih _ (node_left ..) _ _ l l')
  · obtain ⟨l',r',⟨rfl,rfl⟩,rfl⟩ := f
    rw [ih _ (node_left ..) _ _ l l',ih _ (node_right ..) _ _ r r']
  · obtain ⟨l',r',⟨rfl,rfl⟩,rfl⟩ := f
    rw [ih _ (node_left ..) _ _ l l',ih _ (node_right ..) _ _ r r']
  · obtain ⟨l',r',⟨rfl,rfl⟩,rfl⟩ := f
    rw [ih _ (node_left ..) _ _ l l',ih _ (node_right ..) _ _ r r']

theorem tb_unique_cross (h : TB B c a v) (g : TB C c a w) : v = w := by
  let P := fun d => ∀ r t, TB B d a r → TB C d a t → r = t
  have d := tb_def B a
  have d' := tb_def C a
  have hp : Definable P := by unfold P; definable
  suffices e : P c from e _ _ h g
  apply strong_induction_on c hp
  intro i ih r t hr ht
  exact compare_steps (tb_last hr) (tb_last ht) ih

theorem tb_unique (h : TB B c a v) (g : TB B c a w) : v = w :=
  tb_unique_cross h g

end LTF.A.Model
