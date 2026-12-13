import Std

/-! Nonextensional rows. All predicates here are on a single raw level. -/
namespace LTF.G

variable {α : Type} (r : α → α → Prop)

def Row (P : α → Prop) := ∃ a, ∀ x, r x a ↔ P x
def Closed (t : α) := ∀ x, r x t → ∀ y, r y x → r y t
def Double (a b c : α) := ∀ x, r x c ↔ x = a ∨ x = b
def OP (x y p : α) :=
  ∃ u v, Double r x x u ∧ Double r x y v ∧ Double r u v p
def Reads (q x y : α) := ∃ p, r p q ∧ OP r x y p

/-- Four elementary row constructions, to be reflected from the next level. -/
structure Rows : Prop where
  two : ∀ x y, ∃ p, Double r x y p
  join : ∀ a b, Row r (fun x => r x a ∨ r x b)
  cover : ∀ x, ∃ t, r x t ∧ Closed r t
  box : ∀ t, ∃ b, ∀ x y, r x t → r y t → ∃ p, r p b ∧ OP r x y p

variable {r}
theorem op_unique {x y p a b : α} (h : OP r x y p) (k : OP r a b p) :
    x = a ∧ y = b := by
  obtain ⟨u,v,hu,hv,hp⟩ := h
  obtain ⟨s,t,hs,ht,hq⟩ := k
  have xa : x = a := by
    have ax : r a u := by
      rcases (hq u).mp ((hp u).mpr (.inl rfl)) with e | e
      · exact e.symm ▸ (hs a).mpr (.inl rfl)
      · exact e.symm ▸ (ht a).mpr (.inl rfl)
    exact (Or.elim ((hu a).mp ax) id id).symm
  subst a
  have hy : y = x ∨ y = b := by
    have m := (hv y).mpr (.inr rfl)
    rcases (hq v).mp ((hp v).mpr (.inr rfl)) with e | e
    · exact .inl (Or.elim ((hs y).mp (e ▸ m)) id id)
    · exact (ht y).mp (e ▸ m)
  have hb : b = x ∨ b = y := by
    have m := (ht b).mpr (.inr rfl)
    rcases (hp t).mp ((hq t).mpr (.inr rfl)) with e | e
    · exact .inl (Or.elim ((hu b).mp (e ▸ m)) id id)
    · exact (hv b).mp (e ▸ m)
  exact ⟨rfl, hy.elim (fun e => hb.elim (fun d => e.trans d.symm) Eq.symm) id⟩

theorem Rows.op (H : Rows r) (x y : α) : ∃ p, OP r x y p := by
  obtain ⟨u, hu⟩ := H.two x x
  obtain ⟨v, hv⟩ := H.two x y
  obtain ⟨p, hp⟩ := H.two u v
  exact ⟨p,u,v,hu,hv,hp⟩

theorem Rows.common (H : Rows r) (x y : α) :
    ∃ t, r x t ∧ r y t ∧ Closed r t := by
  obtain ⟨p,hp⟩ := H.two x y
  obtain ⟨t,ht,hc⟩ := H.cover p
  exact ⟨t, hc p ht x ((hp x).mpr (.inl rfl)), hc p ht y ((hp y).mpr (.inr rfl)), hc⟩

def Scan (r : α → α → Prop) (R : α → α → Prop) (p : α) :=
  ∃ x y, R x y ∧ OP r x y p

def Slice (r : α → α → Prop) (P : α → Prop) :=
  ∀ b, Row r (fun p => r p b ∧ P p)

theorem Rows.encode (H : Rows r) {R : α → α → Prop} (t : α)
    (small : ∀ x y, R x y → r x t ∧ r y t) (cut : Slice r (Scan r R)) :
    ∃ q, ∀ x y, Reads r q x y ↔ R x y := by
  obtain ⟨b,hb⟩ := H.box t
  obtain ⟨q,hq⟩ := cut b
  refine ⟨q, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨p,hp,hxy⟩
    obtain ⟨a,c,hac,hpc⟩ := ((hq p).mp hp).2
    obtain ⟨rfl,rfl⟩ := op_unique hxy hpc
    exact hac
  · intro h
    obtain ⟨hx,hy⟩ := small x y h
    obtain ⟨p,hp,hop⟩ := hb x y hx hy
    exact ⟨p,(hq p).mpr ⟨hp,x,y,h,hop⟩,hop⟩

variable (r)
def Falling (s : α) := ∀ v, r v s → ∃ u, r u s ∧ r u v
def W (x : α) := ¬ ∃ s, r x s ∧ Falling r s

variable {r}
theorem W.down {x y : α} (h : W r x) (e : r y x) (H : Rows r) : W r y := by
  rintro ⟨s,ys,f⟩
  obtain ⟨p,hp⟩ := H.two x x
  obtain ⟨t,ht⟩ := H.join s p
  apply h
  refine ⟨t, (ht x).mpr (.inr ((hp x).mpr (.inl rfl))), ?_⟩
  intro v hv
  rcases (ht v).mp hv with vs | vp
  · obtain ⟨u,us,uv⟩ := f v vs
    exact ⟨u,(ht u).mpr (.inl us),uv⟩
  · have eq := Or.elim ((hp v).mp vp) id id
    exact ⟨y,(ht y).mpr (.inl ys),eq.symm ▸ e⟩

theorem W.up {x : α} (h : ∀ y, r y x → W r y) : W r x := by
  rintro ⟨s,xs,f⟩
  obtain ⟨u,us,ux⟩ := f x xs
  exact h u ux ⟨s,us,f⟩

theorem Rows.minimum (H : Rows r) {P : α → Prop} (cut : Slice r P)
    {x : α} (wx : W r x) (px : P x) : ∃ v, P v ∧ ∀ u, r u v → ¬ P u := by
  classical
  obtain ⟨t,xt,ct⟩ := H.cover x
  obtain ⟨s,hs⟩ := cut t
  apply Classical.byContradiction
  intro no
  apply wx
  refine ⟨s,(hs x).mpr ⟨xt,px⟩,?_⟩
  intro v vs
  obtain ⟨vt,pv⟩ := (hs v).mp vs
  apply Classical.byContradiction
  intro none
  exact no ⟨v,pv,fun u uv pu => none ⟨u,(hs u).mpr ⟨ct v vt u uv,pu⟩,uv⟩⟩

#check Rows.encode
#print axioms Rows.encode
#print axioms W.down
#print axioms Rows.minimum
end LTF.G
