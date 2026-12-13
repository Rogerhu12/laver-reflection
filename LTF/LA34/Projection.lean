import LTF.LA34.Agreement

/-! Project one actual premise diagram onto the reachable formula codes.
The new universal is added above that projection. The sign of an old
node can be taken from any of its visits, by internal agreement. -/
namespace LTF.LA34
open LTF.A.Model
variable {M : Type} [Ops M]

def Sheet (P S : M → Prop) : Prop :=
  ∀ c, P c →
    (∀ i j, (c = binaryCode 0 i j → ¬ S c) ∧ (c = binaryCode 1 i j → ¬ S c)) ∧
    (∀ x, c = negCode x → P x ∧ (S c ↔ ¬ S x)) ∧
    (∀ x y, c = binaryCode 3 x y → P x ∧ P y ∧ (S c ↔ (S x → S y))) ∧
    (∀ i y, c = binaryCode 4 i y → P y ∧ (S c ↔ S y))

def Seen (w a p c : M) : Prop := bit w c ∧ lt c (S a) ∧ ∃ v, mark p c v
def Hot (p s c : M) : Prop := ∃ v, mark p c v ∧ mark s c v
def Insert (r : M) (P : M → Prop) (c : M) := c = r ∨ P c

variable [IsPA M]

private theorem fields {k l : Nat} {i j x y : M} (e : binaryCode k i j = binaryCode l x y) :
    k = l ∧ i = x ∧ j = y := by
  have h := pair_inj e
  have g := pair_inj h.2
  exact ⟨num_inj.mp h.1,g.1,(pair_inj g.2).1⟩

private theorem tag {k : Nat} {x i j : M} (e : negCode x = binaryCode k i j) : 2 = k :=
  num_inj.mp (pair_inj e).1

private theorem tailNeg {P : M → Prop} {x : M} (h : Node P (negCode x)) : P x := by
  generalize e : negCode x = c at h
  cases h with
  | neg y hy =>
    have eq : x = y := (pair_inj (pair_inj e).2).1
    exact eq.symm ▸ hy
  | _ => have := tag e; contradiction

private theorem tailBinary {P : M → Prop} {k : Nat} {x y : M}
    (h : Node P (binaryCode k x y)) (hk : k = 3 ∨ k = 4) : (k = 3 → P x) ∧ P y := by
  generalize e : binaryCode k x y = c at h
  cases h with
  | neg =>
    have := tag e.symm
    rcases hk with rfl|rfl <;> contradiction
  | imp i j hi hj =>
    obtain ⟨_,rfl,rfl⟩ := fields e
    exact ⟨fun _ => hi,hj⟩
  | all i j hj =>
    obtain ⟨rfl,_,rfl⟩ := fields e
    exact ⟨fun h => by contradiction,hj⟩
  | _ =>
    have := (fields e).1
    rcases hk with rfl|rfl <;> contradiction

private theorem project {D : M → Prop} {b p s w : M}
    (one : D (num 1)) (big : lt (num 1) b)
    (d : Diagram D b p s) (tree : ∀ z, bit w z → Node (bit w) z) (a : M) :
    Sheet (Seen w a p) (Hot p s) := by
  have sign (z v : M) (hz : bit w z) (hv : mark p z v) : Hot p s z ↔ mark s z v := by
    constructor
    · rintro ⟨u,hu,g⟩
      exact (agree one big d d ⟨w,hz,tree⟩ u v hu hv).mp g
    · exact fun g => ⟨v,hv,g⟩
  rintro c ⟨hc,small,e,he⟩
  have root := sign c e hc he
  obtain ⟨atms,prop,bind⟩ := d c e he
  have node := tree c hc
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    exact ⟨fun eq g => (atms i j).1 eq (root.mp g),
      fun eq g => (atms i j).2 eq (root.mp g)⟩
  · rintro x rfl
    have hx := tailNeg node
    obtain ⟨mx,yes⟩ := (prop x).1 rfl
    exact ⟨⟨hx,lt_trans (negSmall x) small,e,mx⟩,
      root.trans (yes.trans (not_congr (sign x e hx mx).symm))⟩
  · rintro x y rfl
    obtain ⟨h,hy⟩ := tailBinary node (.inl rfl)
    have hx := h rfl
    obtain ⟨mx,my,yes⟩ := (prop x).2 y rfl
    exact ⟨⟨hx,lt_trans (leftSmall 3 x y) small,e,mx⟩,
      ⟨hy,lt_trans (rightSmall 3 x y) small,e,my⟩,
      root.trans (yes.trans (imp_congr (sign x e hx mx).symm (sign y e hy my).symm))⟩
  · rintro i y rfl
    have hy := (tailBinary node (.inr rfl)).2
    have h := bind i y rfl
    have sm := lt_trans (rightSmall 4 i y) small
    by_cases yes : mark s (binaryCode 4 i y) e
    · obtain ⟨v,_,mv,sv⟩ := h.1 yes (num 1) big one
      exact ⟨⟨hy,sm,v,mv⟩,iff_of_true (root.mpr yes) ⟨v,mv,sv⟩⟩
    · obtain ⟨_,_,v,_,mv,sv⟩ := h.2 yes
      exact ⟨⟨hy,sm,v,mv⟩,iff_of_false (fun g => yes (root.mp g))
        (fun g => sv ((sign y v hy mv).mp g))⟩

private theorem above {a c z : M} {P : M → Prop}
    (large : lt a c) (small : lt z (S a)) : Insert c P z ↔ P z := by
  have ne : z ≠ c := by
    intro h
    subst z
    exact not_lt_of_le (lt_succ.mp small) large
  exact ⟨fun h => Or.resolve_left h ne,Or.inr⟩

theorem extend {D : M → Prop} {b p s w a e : M}
    (one : D (num 1)) (big : lt (num 1) b) (d : Diagram D b p s)
    (tree : ∀ z, bit w z → Node (bit w) z) (ha : bit w a)
    (seen : mark p a e) (yes : mark s a e) (i : M) :
    Sheet (Insert (binaryCode 4 i a) (Seen w a p)) (Insert (binaryCode 4 i a) (Hot p s)) := by
  have large := rightSmall 4 i a
  intro c h
  rcases h with rfl|old
  · refine ⟨?_,?_,?_,?_⟩
    · intro u v
      constructor <;> intro eq <;> have := (fields eq).1 <;> contradiction
    · intro x eq
      have := tag eq.symm
      contradiction
    · intro x y eq
      have := (fields eq).1
      contradiction
    · intro j y eq
      have hya := (fields eq).2.2
      subst y
      exact ⟨Or.inr ⟨ha,lt_succ_self _,e,seen⟩,iff_of_true (.inl rfl) (.inr ⟨e,seen,yes⟩)⟩
  · obtain ⟨atms,neg,imp,all⟩ := project one big d tree a c old
    have small := old.2.1
    have atRoot := above (P := Hot p s) large small
    refine ⟨?_,?_,?_,?_⟩
    · intro j k
      exact ⟨fun eq g => (atms j k).1 eq (atRoot.mp g),
        fun eq g => (atms j k).2 eq (atRoot.mp g)⟩
    · intro x eq
      obtain ⟨hx,t⟩ := neg x eq
      exact ⟨.inr hx,atRoot.trans (t.trans (not_congr (above large hx.2.1).symm))⟩
    · intro x y eq
      obtain ⟨hx,hy,t⟩ := imp x y eq
      exact ⟨.inr hx,.inr hy,atRoot.trans (t.trans
        (imp_congr (above large hx.2.1).symm (above large hy.2.1).symm))⟩
    · intro j y eq
      obtain ⟨hy,t⟩ := all j y eq
      exact ⟨.inr hy,atRoot.trans (t.trans (above large hy.2.1).symm)⟩

end LTF.LA34
