import LTF.TOP3.OffsetSlice

/-!
# The initial part of the critical orbit on a bounded raw cut

At index i a row is stored in the next cut, but its membership test
uses well-foundedness relative to cut i. This makes one five-variable
test suffice even when the ambient edge has additional ill-founded
witnesses beyond the top cut. The action of the graph is used only
on inputs from the source.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.B.ArithGraph (Entry)
open LTF.G.TwoLevels (Aux holds)
open LTF.TOP3.Unit (Row Steps)
variable {M : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  (A : Family M) {m i t : M}

def stable (i x : M) :=
  ¬ ∃ s, A.cut i s ∧ A.edge x s ∧ ∀ v, A.cut i v → A.edge v s →
    ∃ u, A.cut i u ∧ A.edge u s ∧ A.edge u v

theorem stableTag (i : M) (w : A.Tag i) :
    A.stable i w.val ↔ G.W (A.rel i) w := by
  apply not_congr
  constructor
  · rintro ⟨s,l,e,d⟩
    refine ⟨⟨s,l⟩,e,?_⟩
    intro v m
    obtain ⟨u,g,f,h⟩ := d v.val v.property m
    exact ⟨⟨u,g⟩,f,h⟩
  · rintro ⟨s,e,d⟩
    refine ⟨s.val,s.property,e,?_⟩
    intro v l m
    obtain ⟨u,f,h⟩ := d ⟨v,l⟩ m
    exact ⟨u.val,u.property,f,h⟩

def relativeWell : Aux 5 :=
  .neg (.ex 2 (.both (.low 0 2) (.both (.mem 1 2)
    (.all 3 (.imp (.low 0 3) (.imp (.mem 3 2)
      (.ex 4 (.both (.low 0 4) (.both (.mem 4 2) (.mem 4 3))))))))))

def unitTest : Aux 5 := .all 1 (.bi (.mem 1 0) (.both (.low 0 1) relativeWell))

theorem unitRead (i p : M) (v : Fin 5 → M) :
    holds A.edge (A.window i) A.test 0 p v unitTest ↔
      ∀ w, A.edge w (v 0) ↔ A.cut i w ∧ A.stable i w := Iff.rfl

/-- The top may be larger than the target. For the endpoint application
the top is S (S (S m)), with source S m and target S (S m). -/
structure Orbit (m t : M) : Prop extends A.Filters t where
  bound : le (S (S m)) t
  unit : ∀ i, le i m → ∀ x, A.Moves i unitTest (num 0) (fun _ => x)
  next : ∀ i, le i m → ∀ x,
    A.Moves i ((.low 1 0 : Aux 1)) (num 0) (fun _ => x)

variable {A} {L : G.Level (A.rel t)} {R : Reading a ρ L.mem}
  {e : L.World} [IsPA M]

theorem Filters.readUnit (F : A.Filters t) (D : A.Presents L R)
    (it : le i t) (p : M) (v : Fin 5 → M) (old : A.cut t (v 0)) :
    holds A.edge (A.window i) A.test 0 p v unitTest ↔
      Row a ρ (A.cut i) (v 0) := by
  rw [unitRead]
  have eq (w) : (A.cut i w ∧ A.stable i w) ↔ (A.cut i w ∧ sat (ext w ρ) a.upper) := by
    constructor
    · rintro ⟨l,g⟩
      exact ⟨l,(F.typedAt D it ⟨w,l⟩).mp ((A.stableTag _ ⟨w,l⟩).mp g)⟩
    · rintro ⟨l,g⟩
      exact ⟨l,(A.stableTag _ ⟨w,l⟩).mpr ((F.typedAt D it ⟨w,l⟩).mpr g)⟩
  constructor
  · intro h
    exact ⟨D.typedOfEdges old (fun w m => ((eq w).mp ((h w).mp m)).2),
      fun w => (D.edgeAt _ old w).trans ((h w).trans (eq w))⟩
  · intro h w
    exact (D.edgeAt _ old w).symm.trans ((h.2 w).trans (eq w).symm)

theorem Orbit.rowStep (O : A.Orbit m t) (D : A.Presents L R)
    {i x : M} (hi : le i m) (old : A.cut (S i) x) (u : Row a ρ (A.cut i) x) :
    A.cut (S (S i)) (A.h x) ∧ Row a ρ (A.cut (S i)) (A.h x) := by
  have si : le (S i) (S m) := succ_le_of_lt (lt_succ.mpr hi)
  have ss : le (S (S i)) t :=
    le_trans (succ_le_of_lt (lt_succ.mpr si)) O.bound
  have ts : le (S i) t := le_of_lt (lt_of_lt_of_le (lt_succ_self _) ss)
  have ti : le i t := le_of_lt (lt_of_lt_of_le (lt_succ_self _) ts)
  have xt := (A.embed O.rise ts (le_refl t) ⟨x,old⟩).property
  have mid : A.cut (S (S i)) (A.h x) := (O.next i hi x).mp old
  have yt := (A.embed O.rise ss (le_refl t) ⟨A.h x,mid⟩).property
  exact ⟨mid,(O.toFilters.readUnit D ts (A.j (num 0)) (A.h ∘ (fun _ => x)) yt).mp
    ((O.unit i hi x).mp ((O.toFilters.readUnit D ti (num 0) (fun _ => x) xt).mpr u))⟩

def Orbit.steps (O : A.Orbit m t) (D : A.Presents L R)
    (sep : ∀ p, B.Valid (A.rel t) (B.ZAx.sep p).form)
    (graph : ∀ x, A.cut (S m) x → ∀ X Y, R.link x X → R.link (A.h x) Y → Entry L.mem e X Y) :
    Steps R m e where
  low := A.cut
  known := A.dc
  down := fun x y old edge => A.down y x old ((D.edgeAt x
    (A.embed O.rise (zero_le t) (le_refl t) ⟨x,old⟩).property y).mp edge)
  slice := O.toFilters.slice D sep
  start := O.toFilters.start D
  next := by
    intro i hi x old u
    have si : le (S i) (S m) := succ_le_of_lt (lt_succ.mpr hi)
    have os : le (S m) t := le_of_lt (lt_of_lt_of_le (lt_succ_self _) O.bound)
    have first := A.inclAt O.rise si (le_of_lt (lt_of_le_of_lt os (lt_succ_self _))) x old
    obtain ⟨mid,v⟩ := O.rowStep D hi old u
    exact ⟨A.h x,v,fun _ => mid,graph x first _ _ (u.names R) (v.names R)⟩

#print axioms unitRead
#print axioms Orbit.steps
end LTF.TOP3.Offset.Family
