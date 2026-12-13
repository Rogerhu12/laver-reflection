import LTF.A.TermUnique

/-!
# Equations for a partial satisfaction table

One bitset records availability and another records truth. Both use the
same transitions. A quantified formula needs the entire extended interval
through its bound for availability, even when the actual interval is empty.
-/
namespace LTF.A.Model
variable {M : Type} [Ops M]

def Ready (B s a y v : M) : Prop :=
  ∀ i, lt i (S v) → lt (pair i a) B ∧ mark s y (pair i a)

def Entry (W : Prop → Prop) (B s u c a : M) : Prop :=
  (c = node 10 (num 0) (num 0) ∧ W False) ∨
  (∃ x y, c = node 6 x y ∧ ∃ v w, TB B x a v ∧ TB B y a w ∧ W (v = w)) ∨
  (∃ x y, c = node 7 x y ∧ ∃ v w, TB B x a v ∧ TB B y a w ∧ W (lt v w)) ∨
  (∃ x y, c = node 8 x y ∧ mark s x a ∧ mark s y a ∧ W (mark u x a → mark u y a)) ∨
  (∃ x y, c = node 9 x y ∧ mark s x a ∧ mark s y a ∧ W (mark u x a ∧ mark u y a)) ∨
  (∃ x y, c = node 11 x y ∧ ∃ v, TB B x a v ∧ Ready B s a y v ∧ W (∀ i, lt i v → mark u y (pair i a))) ∨
  (∃ x y, c = node 12 x y ∧ ∃ v, TB B x a v ∧ Ready B s a y v ∧ W (∃ i, lt i v ∧ mark u y (pair i a)))

def Accurate (B n s u : M) :=
  ∀ c a, lt c n → lt c B → lt a B →
    (mark s c a ↔ Entry (fun _ => True) B s u c a) ∧
    (mark u c a ↔ Entry id B s u c a)

def HasTable (B n : M) :=
  ∃ s u, lt s (pow (num 2) (pair B B)) ∧ lt u (pow (num 2) (pair B B)) ∧ Accurate B n s u

variable [IsPA M] {B s u c a t r x y n v : M} {W : Prop → Prop}

theorem entry_bot : Entry W B s u (node 10 (num 0) (num 0)) a ↔
    W False := by
  simp [Entry,node_eq]

theorem entry_eq : Entry W B s u (node 6 x y) a ↔
    ∃ v w, TB B x a v ∧ TB B y a w ∧ W (v = w) := by
  simp [Entry,node_eq,and_assoc]

theorem entry_lt : Entry W B s u (node 7 x y) a ↔
    ∃ v w, TB B x a v ∧ TB B y a w ∧ W (lt v w) := by
  simp [Entry,node_eq,and_assoc]

theorem entry_imp : Entry W B s u (node 8 x y) a ↔
    mark s x a ∧ mark s y a ∧ W (mark u x a → mark u y a) := by
  simp [Entry,node_eq,and_assoc]

theorem entry_conj : Entry W B s u (node 9 x y) a ↔
    mark s x a ∧ mark s y a ∧ W (mark u x a ∧ mark u y a) := by
  simp [Entry,node_eq,and_assoc]

theorem entry_all : Entry W B s u (node 11 x y) a ↔
    ∃ v, TB B x a v ∧ Ready B s a y v ∧ W (∀ i, lt i v → mark u y (pair i a)) := by
  simp [Entry,node_eq,and_assoc]

theorem entry_ex : Entry W B s u (node 12 x y) a ↔
    ∃ v, TB B x a v ∧ Ready B s a y v ∧ W (∃ i, lt i v ∧ mark u y (pair i a)) := by
  simp [Entry,node_eq,and_assoc]

def Agree (B n s u t r : M) :=
  ∀ d a, lt d n → lt a B → (mark s d a ↔ mark t d a) ∧ (mark u d a ↔ mark r d a)

omit [IsPA M] in
theorem Agree.symm (h : Agree B n s u t r) : Agree B n t r s u := by
  intro d b hd hb
  exact ⟨(h d b hd hb).1.symm,(h d b hd hb).2.symm⟩

theorem Agree.binder (h : Agree B c s u t r) (hy : lt y c) (q : Ready B s a y v) :
    Ready B t a y v ∧ ∀ i, lt i v → (mark u y (pair i a) ↔ mark r y (pair i a)) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨hb,hm⟩ := q i hi
    exact ⟨hb,(h _ _ hy hb).1.mp hm⟩
  · exact (h _ _ hy (q i (lt_succ.mpr (.inl hi))).1).2

theorem entry_map (h : Agree B c s u t r) (ha : lt a B)
    (e : Entry W B s u c a) : Entry W B t r c a := by
  rcases e with f | f | f | ⟨x,y,rfl,hx,hy,f⟩ | ⟨x,y,rfl,hx,hy,f⟩ |
    ⟨x,y,rfl,v,hv,q,f⟩ | ⟨x,y,rfl,v,hv,q,f⟩
  · exact .inl f
  · exact .inr (.inl f)
  · exact .inr (.inr (.inl f))
  · obtain ⟨l,l'⟩ := h x a (node_left ..) ha
    obtain ⟨g,g'⟩ := h y a (node_right ..) ha
    rw [l',g'] at f
    exact entry_imp.mpr ⟨l.mp hx,g.mp hy,f⟩
  · obtain ⟨l,l'⟩ := h x a (node_left ..) ha
    obtain ⟨g,g'⟩ := h y a (node_right ..) ha
    rw [l',g'] at f
    exact entry_conj.mpr ⟨l.mp hx,g.mp hy,f⟩
  · obtain ⟨b,g⟩ := h.binder (node_right ..) q
    have eq := forall_congr' (fun i => imp_congr_ctx Iff.rfl (g i))
    exact entry_all.mpr ⟨v,hv,b,propext eq ▸ f⟩
  · obtain ⟨b,g⟩ := h.binder (node_right ..) q
    have eq := exists_congr (fun i => and_congr_right (g i))
    exact entry_ex.mpr ⟨v,hv,b,propext eq ▸ f⟩

theorem entry_congr (h : Agree B c s u t r) (ha : lt a B) :
    Entry W B s u c a ↔ Entry W B t r c a :=
  ⟨entry_map h ha,entry_map h.symm ha⟩

end LTF.A.Model
