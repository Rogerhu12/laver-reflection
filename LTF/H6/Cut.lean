import LTF.B.HeadModel
import LTF.Endpoint.Fixed

/-! Restrict a diagram in an arbitrary PA model. The support is cut
by the *assignment*, not by the sign of the formula. In particular
the very same implication and negation children survive the cut.
Only the visitation mask changes. -/
namespace LTF.H6.Descent
open LTF.A.Model

variable {M : Type} [Ops M]

def unary (k : Nat) (x : M) : M := pair (num k) (pair x (num 0))
def binary (k : Nat) (x y : M) : M := pair (num k) (pair x (pair y (num 0)))

/-- Same total default as Endpoint.Signs.value, including malformed tails. -/
def Value (e i x : M) :=
  (¬ Gets e i x) → (¬ ∃ y, Gets e i y) ∧ x = num 1

def Admits (L : M → Prop) (e : M) := ∀ i x, Value e i x → L x

def Change (e i x v : M) :=
  Value v i x ∧ ∀ j, j ≠ i → ∀ y, Value e j y → Value v j y

def Atom (R : M → M → Prop) (s c e : M) :=
  ∀ i j x y, Value e i x → Value e j y →
    (c = binary 0 i j → (mark s c e ↔ x = y)) ∧
    (c = binary 1 i j → (mark s c e ↔ R x y))

def PropStep (p s c e : M) :=
  ∀ x, (c = unary 2 x → mark p x e ∧ (mark s c e ↔ ¬ mark s x e)) ∧
    (∀ y, c = binary 3 x y →
      mark p x e ∧ mark p y e ∧ (mark s c e ↔ (mark s x e → mark s y e)))

def BindStep (U : M → Prop) (b p s c e : M) :=
  ∀ i y, c = binary 4 i y →
    (mark s c e → ∀ x, lt x b → U x →
      ∃ v, Change e i x v ∧ mark p y v ∧ mark s y v) ∧
    (¬ mark s c e → ∃ x, U x ∧
      ∃ v, Change e i x v ∧ mark p y v ∧ ¬ mark s y v)

def Diagram (U : M → Prop) (R : M → M → Prop) (b p s : M) :=
  ∀ c e, mark p c e → Atom R s c e ∧ PropStep p s c e ∧ BindStep U b p s c e

/-- Includes the double negation introduced by a bounded existential
written via negation, universal quantification and conjunction. -/
def Guard (i y : M) :=
  ∃ j t, j ≠ i ∧ (¬ y = binary 3 (binary 1 i j) t →
    y = unary 2 (unary 2 (binary 3 (binary 1 i j) t)))

def Guarded (p s : M) :=
  ∀ i y e, mark p (binary 4 i y) e → ¬ mark s (binary 4 i y) e → Guard i y

/-- The exact local demand at old assignments. No sign comparison
between two worlds occurs here. -/
def Return (L : M → Prop) (p s : M) :=
  ∀ i y e, Admits L e → mark p (binary 4 i y) e → ¬ mark s (binary 4 i y) e →
    ∃ x, L x ∧ ∃ v, Change e i x v ∧ mark p y v ∧ ¬ mark s y v

def Filter (L : M → Prop) (p u : M) :=
  ∀ c e, mark u c e ↔ mark p c e ∧ Admits L e

def Positive (U : M → Prop) (R : M → M → Prop) (q e : M) :=
  ∀ b, ∃ p s, mark p q e ∧ mark s q e ∧ Diagram U R b p s

def Marked (U : M → Prop) (R : M → M → Prop) (q e : M) :=
  ∀ b, ∃ p s, mark p q e ∧ mark s q e ∧ Diagram U R b p s ∧ Guarded p s

theorem total (e i : M) : ∃ x, Value e i x := by
  by_cases h : ∃ y, Gets e i y
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,fun g => (g hx).elim⟩
  · exact ⟨num 1,fun _ => ⟨h,rfl⟩⟩

variable [IsPA M] {L U : M → Prop} {R : M → M → Prop} {e i y v b p s u q : M}

theorem unique {x : M} (hx : Value e i x) (hy : Value e i y) : x = y := by
  by_cases a : Gets e i x
  · by_cases d : Gets e i y
    · exact gets_unique a d
    · exact ((hy d).1 ⟨x,a⟩).elim
  · by_cases d : Gets e i y
    · exact ((hx a).1 ⟨y,d⟩).elim
    · exact (hx a).2.trans (hy d).2.symm

theorem updated {x : M} (he : Admits L e) (hx : L x)
    (d : Change e i x v) : Admits L v := by
  intro j y hy
  by_cases h : j = i
  · subst j
    exact (unique d.1 hy) ▸ hx
  obtain ⟨z,hz⟩ := total e j
  exact (unique (d.2 j h z hz) hy) ▸ (he j z hz)

omit [IsPA M] in
theorem assignmentDef (dl : Definable L) : Definable (Admits L) := by
  unfold Admits Value Gets Drops DropClosed mark bit pair S
  definable

/-- Unlike square comprehension, this eliminates hits at *all*
pairs of addresses. The old mask itself bounds each of its bit indices. -/
theorem filterMask (dl : Definable L) (p : M) : ∃ u, Filter L p u := by
  have d := assignmentDef dl
  let P := fun z : M => bit p z ∧ ∃ c e, z = pair c e ∧ Admits L e
  have dp : Definable P := by
    unfold P bit pair S
    definable
  obtain ⟨u,hadd,hget⟩ := B.HeadCheck.table dp p
  refine ⟨u,fun c e => ?_⟩
  constructor
  · intro h
    obtain ⟨hp,x,y,eq,good⟩ := hget (pair c e) h
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨hp,good⟩
  · rintro ⟨hp,good⟩
    refine hadd (pair c e) ?_ ⟨hp,c,e,rfl,good⟩
    obtain ⟨z,_,r,_,eq⟩ := hp
    rw [eq]
    exact lt_of_lt_of_le (fst_lt_pair _ _) (le_add_right _ _)

omit [IsPA M] in
theorem forceGuard (a : Diagram U R b p s)
    (he : Admits L e) (cl : ∀ x z, R x z → L z → L x)
    (g : Guard i y) {x : M}
    (d : Change e i x v) (seen : mark p y v) (bad : ¬ mark s y v) : L x := by
  obtain ⟨j,t,hj,shape⟩ := g
  let m := binary 1 i j
  let w := binary 3 m t
  have core : mark p w v ∧ ¬ mark s w v := by
    by_cases h : y = w
    · rw [h] at seen bad
      exact ⟨seen,bad⟩
    have eq : y = unary 2 (unary 2 w) := shape h
    obtain ⟨visit,flip⟩ := ((a y v seen).2.1 (unary 2 w)).1 eq
    obtain ⟨hit,f⟩ := ((a _ v visit).2.1 w).1 rfl
    exact ⟨hit,f.mp (Classical.byContradiction (fun n => bad (flip.mpr n)))⟩
  obtain ⟨hm,_,sign⟩ := ((a w v core.1).2.1 m).2 t rfl
  have pos : mark s m v :=
    Classical.byContradiction (fun no => core.2 (sign.mpr (fun h => (no h).elim)))
  obtain ⟨z,hz⟩ := total e j
  have mem := ((a m v hm).1 i j x z d.1 (d.2 j hj z hz)).2 rfl
  exact cl x z (mem.mp pos) (he j z hz)

omit [IsPA M] in
theorem returnGuard (a : Diagram U R b p s) (g : Guarded p s)
    (cl : ∀ x z, R x z → L z → L x) : Return L p s := by
  intro i y e he h neg
  obtain ⟨x,_,v,d,k,no⟩ := ((a _ _ h).2.2 i y rfl).2 neg
  exact ⟨x,forceGuard a he cl (g i y e h neg) d k no,v,d,k,no⟩

theorem restrictMask (inc : ∀ x, L x → U x)
    (a : Diagram U R b p s) (back : Return L p s)
    (mask : Filter L p u) : Diagram L R b u s := by
  intro c e hit
  obtain ⟨h,he⟩ := (mask c e).mp hit
  obtain ⟨atom,prop,bind⟩ := a c e h
  refine ⟨atom,?_,?_⟩
  · intro x
    constructor
    · intro eq
      have k := (prop x).1 eq
      exact ⟨(mask x e).mpr ⟨k.1,he⟩,k.2⟩
    · intro y eq
      obtain ⟨hx,hy,k⟩ := (prop x).2 y eq
      exact ⟨(mask x e).mpr ⟨hx,he⟩,(mask y e).mpr ⟨hy,he⟩,k⟩
  · intro i y eq
    constructor
    · intro pos x hx low
      obtain ⟨v,d,k,f⟩ := (bind i y eq).1 pos x hx (inc x low)
      exact ⟨v,d,(mask y v).mpr ⟨k,updated he low d⟩,f⟩
    · intro neg
      subst c
      obtain ⟨x,low,v,d,k,f⟩ := back i y e he h neg
      exact ⟨x,low,v,d,(mask y v).mpr ⟨k,updated he low d⟩,f⟩

theorem transfer (dl : Definable L) (inc : ∀ x, L x → U x)
    (cl : ∀ x z, R x z → L z → L x)
    (he : Admits L e) (h : Marked U R q e) : Marked L R q e := by
  intro b
  obtain ⟨p,s,hp,hs,a,g⟩ := h b
  obtain ⟨u,mask⟩ := filterMask dl p
  refine ⟨u,s,(mask q e).mpr ⟨hp,he⟩,hs,
    restrictMask inc a (returnGuard a g cl) mask,?_⟩
  intro i y v hit bad
  exact g i y v ((mask _ _).mp hit).1 bad

omit [IsPA M] in
theorem unmark (h : Marked U R q e) : Positive U R q e := by
  intro b
  obtain ⟨p,s,hp,hs,a,_⟩ := h b
  exact ⟨p,s,hp,hs,a⟩

#print axioms filterMask
#print axioms transfer
end LTF.H6.Descent
