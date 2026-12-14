import LTF.H6.Maps
import LTF.G.Rows

/-!
# A critical graph through an internal last index

The seeds fix the same K, l and e as the map test.  No external
enumeration of the members of K is used.  An index-dependent invariant
on the values of the orbit records where the action stays below l.
-/
namespace LTF.TOP3.Critical
open LTF.B.ArithGraph (Pair Entry InOmega)
open LTF.H6.FiniteGraph (Maps)
variable {α : Type} {r : α → α → Prop}
  {K l e i j a x y f z : α} {band : α → α → Prop}

def Ordinal (r : α → α → Prop) (x : α) : Prop :=
  G.Closed r x ∧ (∀ y, r y x → G.Closed r y) ∧
    ∀ y z, r y x ∧ r z x → (r y z ∨ y = z) ∨ r z y

def First (r : α → α → Prop) (l e a : α) : Prop :=
  r a l ∧ Ordinal r a ∧ ¬ Entry r e a a ∧
    ∀ b, r b a → Entry r e b b

def Step (r : α → α → Prop) (f e i : α) : Prop :=
  ∃ j x y, B.IsSucc r i j ∧ Entry r f i x ∧ Entry r f j y ∧ Entry r e x y

structure Witness (r : α → α → Prop) (K l e D f z a : α) : Prop where
  succ : B.IsSucc r K D
  graph : Maps r f D l
  zero : B.IsNum r 0 z
  start : Entry r f z a
  first : First r l e a
  steps : ∀ i, r i K → Step r f e i

/-- All pairs, totality with uniqueness, and range, through index i. -/
structure Through (r : α → α → Prop) (i l f : α) : Prop where
  pairs : ∀ p, r p f → ∃ k b, (r k i ∨ k = i) ∧ Pair r p k b
  total : ∀ k, (r k i ∨ k = i) →
    ∃ b, Entry r f k b ∧ ∀ v, Entry r f k v → b = v
  range : ∀ k b, Entry r f k b → r b l

theorem Through.index (h : Through r i l f) (g : Entry r f j x) : r j i ∨ j = i := by
  obtain ⟨p,hp,pair⟩ := g
  obtain ⟨k,b,hk,q⟩ := h.pairs p hp
  have eq : j = k := (G.op_unique (r := r) (x := j) (y := x)
    (a := k) (b := b) (p := p) pair q).1
  exact eq.symm ▸ hk

theorem Through.maps {D : α} (h : Through r i l f) (s : B.IsSucc r i D) :
    Maps r f D l := by
  refine ⟨⟨?_,fun k hk => h.total k ((s k).mp hk)⟩,h.range⟩
  intro p hp
  obtain ⟨k,b,hk,pair⟩ := h.pairs p hp
  exact ⟨k,b,(s k).mpr hk,pair⟩

/-- Only adjunction is needed to form a successor index and to append
one ordered pair. -/
def Adjoin (r : α → α → Prop) : Prop :=
  ∀ a b, ∃ c, ∀ x, r x c ↔ r x a ∨ x = b

theorem adjoin (rows : G.Rows r) : Adjoin r := by
  intro a b
  obtain ⟨s,eq⟩ := rows.two b b
  obtain ⟨c,m⟩ := rows.join a s
  exact ⟨c,fun x => (m x).trans (or_congr Iff.rfl ((eq x).trans ⟨fun h => h.elim id id,Or.inl⟩))⟩

private theorem makePair (put : Adjoin r) (empty : ∀ b, ¬ r b z) (i x : α) :
    ∃ p, Pair r p i x := by
  have two (u v : α) : ∃ c, G.Double r u v c := by
    obtain ⟨t,ht⟩ := put z u
    obtain ⟨c,hc⟩ := put t v
    refine ⟨c,fun w => ?_⟩
    rw [hc,ht]
    exact or_congr ⟨fun h => h.resolve_left (empty w),Or.inr⟩ Iff.rfl
  obtain ⟨u,hu⟩ := two i i
  obtain ⟨v,hv⟩ := two i x
  obtain ⟨p,hp⟩ := two u v
  exact ⟨p,u,v,hu,hv,hp⟩

theorem singleton (put : Adjoin r) (empty : ∀ b, ¬ r b z) (ha : r a l) :
    ∃ g, Through r z l g ∧ Entry r g z a := by
  obtain ⟨p,hp⟩ := makePair put empty z a
  obtain ⟨g,hg⟩ := put z p
  have atp (w) (hw : r w g) : w = p := ((hg w).mp hw).resolve_left (empty w)
  have init : Entry r g z a := ⟨p,(hg p).mpr (Or.inr rfl),hp⟩
  have fixedValue (k b) (h : Entry r g k b) : b = a := by
    obtain ⟨w,hw,q⟩ := h
    rw [atp w hw] at q
    exact (G.op_unique (r := r) (x := k) (y := b) (p := p)
      (a := z) (b := a) q hp).2
  refine ⟨g,⟨?_,?_,?_⟩,init⟩
  · intro w hw
    rw [atp w hw]
    exact ⟨z,a,Or.inr rfl,hp⟩
  · intro k hk
    have eq := hk.resolve_left (empty k)
    subst k
    exact ⟨a,init,fun b hb => (fixedValue _ _ hb).symm⟩
  · intro k b hb
    rwa [fixedValue k b hb]

theorem append (put : Adjoin r) (empty : ∀ b, ¬ r b z) (h : Through r i l f)
    (s : B.IsSucc r i j) (fresh : ¬ r j j) (hy : r y l) :
    ∃ g, Through r j l g ∧ Entry r g j y ∧ ∀ k b, Entry r f k b → Entry r g k b := by
  obtain ⟨p,hp⟩ := makePair put empty j y
  obtain ⟨g,hg⟩ := put f p
  have add : Entry r g j y := ⟨p,(hg p).mpr (Or.inr rfl),hp⟩
  have old (k b) (e : Entry r f k b) : Entry r g k b := by
    obtain ⟨q,hq,pair⟩ := e
    exact ⟨q,(hg q).mpr (Or.inl hq),pair⟩
  have read (k b) (e : Entry r g k b) : Entry r f k b ∨ k = j ∧ b = y := by
    obtain ⟨q,hq,pair⟩ := e
    rcases (hg q).mp hq with a|eq
    · exact Or.inl ⟨q,a,pair⟩
    · rw [eq] at pair
      exact Or.inr (G.op_unique (r := r) (p := p) (x := k) (y := b)
        (a := j) (b := y) pair hp)
  refine ⟨g,⟨?_,?_,?_⟩,add,old⟩
  · intro q hq
    rcases (hg q).mp hq with a|eq
    · obtain ⟨k,b,hk,t⟩ := h.pairs q a
      exact ⟨k,b,Or.inl ((s k).mpr hk),t⟩
    · rw [eq]
      exact ⟨j,y,Or.inr rfl,hp⟩
  · intro k hk
    rcases hk with d|eq
    · obtain ⟨b,hb,uni⟩ := h.total k ((s k).mp d)
      refine ⟨b,old _ _ hb,fun v hv => ?_⟩
      rcases read k v hv with u|⟨eq,_⟩
      · exact uni v u
      · exact (fresh (eq ▸ d)).elim
    · subst k
      refine ⟨y,add,fun b hb => ?_⟩
      rcases read j b hb with u|v
      · exact (fresh ((s j).mpr (h.index u))).elim
      · exact v.2.symm
  · intro k b hb
    rcases read k b hb with u|v
    · exact h.range k b u
    · rwa [v.2]

def Advance (r : α → α → Prop) (K l e : α) (band : α → α → Prop) : Prop :=
  ∀ i, r i K → ∀ j, B.IsSucc r i j → ∀ x, band i x →
    ∃ y, r y l ∧ Entry r e x y ∧ band j y

/-- A graph already built through i. The fresh index need not be K.
For the conditional clause at i we ask just that i be a subset of K. -/
def Good (r : α → α → Prop) (K l e a : α) (band : α → α → Prop) (i : α) : Prop :=
  G.Closed r i ∧ ¬ r i i ∧ ((∀ b, r b i → r b K) →
    ∃ g z x, Through r i l g ∧ (∀ b, ¬ r b z) ∧ Entry r g z a ∧
      Entry r g i x ∧ band i x ∧ ∀ b, r b i → Step r g e b)

theorem base (put : Adjoin r) (ha : r a l) (empty : ∀ b, ¬ r b z)
    (start : band z a) : Good r K l e a band z := by
  obtain ⟨g,m,h⟩ := singleton put empty ha
  exact ⟨fun b hb => (empty b hb).elim,empty z,fun _ =>
    ⟨g,z,a,m,empty,h,h,start,fun b hb => (empty b hb).elim⟩⟩

theorem promote (put : Adjoin r) (next : Advance r K l e band)
    (h : Good r K l e a band i) (s : B.IsSucc r i j) : Good r K l e a band j := by
  have low := (s i).mpr (Or.inr rfl)
  have closed : G.Closed r j := by
    intro x hx y hy
    rcases (s x).mp hx with xi|eq
    · exact (s y).mpr (Or.inl (h.1 x xi y hy))
    · subst x
      exact (s y).mpr (Or.inl hy)
  have fresh : ¬ r j j := by
    intro bad
    rcases (s j).mp bad with u|eq
    · exact h.2.1 (h.1 _ u _ low)
    · exact h.2.1 (eq ▸ low)
  refine ⟨closed,fresh,fun sub => ?_⟩
  obtain ⟨f,z,x,fn,hz,init,hx,b,steps⟩ :=
    h.2.2 (fun v hv => sub v ((s v).mpr (Or.inl hv)))
  obtain ⟨y,hy,edge,targetBand⟩ := next i (sub i low) j s x b
  obtain ⟨g,out,last,inc⟩ := append put hz fn s fresh hy
  refine ⟨g,z,y,out,hz,inc _ _ init,last,targetBand,fun v hv => ?_⟩
  rcases (s v).mp hv with p|eq
  · obtain ⟨k,u,w,sk,h1,h2,h3⟩ := steps v p
    exact ⟨k,u,w,sk,inc _ _ h1,inc _ _ h2,h3⟩
  · subst v
    exact ⟨j,x,y,s,inc _ _ hx,last,edge⟩

theorem finish (put : Adjoin r) (first : First r l e a) (ok : Good r K l e a band K) :
    ∃ D g z, Witness r K l e D g z a := by
  obtain ⟨D,d⟩ := put K K
  obtain ⟨g,z,_,h,hz,init,_,_,steps⟩ := ok.2.2 (fun _ u => u)
  exact ⟨D,g,z,d,h.maps d,hz,init,first,steps⟩

/-- Expand the actual three bound names in the numerical test. -/
theorem natural (x : α) :
    InOmega r x ↔ ∀ s : α,
      (∀ z, (∀ u, ¬ r u z) → r z s) →
      (∀ z, r z s → ∀ v, B.IsSucc r z v → r v s) → r x s := by
  let f := fun (s z : α) => B.Fm.setAt (B.Fm.setAt (fun _ => x) 3 s) 4 z
  change (∀ s : α,
    (∀ z : α, B.Fm.Holds r (f s z) (B.emptyAt 4) → r z s) →
    (∀ z : α, r z s → ∀ v : α,
      B.Fm.Holds r (B.Fm.setAt (f s z) 5 v) (B.succAt 4 5) → r v s) →
    r x s) ↔ _
  simp only [B.holds_emptyAt,B.holds_succAt]
  <;> rfl

/-- One separation on the omega object suffices for this route.
The set used for induction is never used as the sequence graph. -/
theorem viaCut {w : α} (put : Adjoin r) (natK : InOmega r K)
    (omega : ∀ x, r x w ↔ InOmega r x) (first : First r l e a)
    (start : ∀ z, (∀ b, ¬ r b z) → band z a)
    (next : Advance r K l e band)
    (cut : G.Row r (fun i => r i w ∧ Good r K l e a band i)) :
    ∃ D g z, Witness r K l e D g z a := by
  obtain ⟨s,hs⟩ := cut
  have atK : r K s := by
    apply (natural K).mp natK s
    · intro z hz
      refine (hs z).mpr ⟨(omega z).mpr ?_,base put first.1 hz (start z hz)⟩
      exact (natural z).mpr (fun _ b _ => b z hz)
    · intro i hi j d
      obtain ⟨hw,h⟩ := (hs i).mp hi
      refine (hs j).mpr ⟨(omega j).mpr ?_,promote put next h d⟩
      exact (natural j).mpr (fun t b c =>
        c i ((natural i).mp ((omega i).mp hw) t b c) j d)
  exact finish put first ((hs K).mp atK).2

#print axioms promote
#print axioms viaCut
end LTF.TOP3.Critical
