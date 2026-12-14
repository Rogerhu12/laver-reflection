import LTF.TOP3.ColumnDef

/-! A pair of matching lookup relations suffices for either atomic
predicate. The column parameter of membership is literally the same
on both sides. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b X v i j a u x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {m : M → M → M → Prop} {R : M → M → Prop}

def Correspond (d b : M) (R : M → M → Prop) (i j : M) :=
  ∀ e f, R e f → ∀ z, At d b e i z ↔ At d b f j z

theorem distinct (d b : M) (h : i ≠ x) : Correspond d b (Off d b x) i i :=
  fun _ _ m => m i h

theorem replaced (d b x y i : M) : Correspond d b (Rename d b x y) i (ren x y i) := by
  intro e f h
  by_cases a : i = x
  · rw [ren,if_pos a,a]
    exact h.2
  rw [ren,if_neg a]
  exact h.1 i a

/-- At a fixed address either leaf is determined by a binary
relation on the loaded labels. Equality need not be literal. -/
structure ByValue (L : Series T h H l) (p : Finite P b) (d v : M) : Prop where
  equality : ∀ n t, ∃ B : M → M → Prop, ∀ {x y z},
    lt (equal x y) d → Active L (slots p d) (depth (equal x y)) n t z →
    (Pos v (equal x y) (addr n t z) ↔
      ∃ a u, At d b z x a ∧ At d b z y u ∧ B a u)
  member : ∀ n t, ∃ B : M → M → Prop, ∀ {x y z},
    lt (LTF.H.pack 1 [x,y]) d → Active L (slots p d) (depth (LTF.H.pack 1 [x,y])) n t z →
    (Pos v (LTF.H.pack 1 [x,y]) (addr n t z) ↔
      ∃ a u, At d b z x a ∧ At d b z y u ∧ B a u)

theorem byValue (g : Command.Good L (edit p d) (atom L d b m) v d) :
    ByValue L p d v := by
  constructor
  · intro n t
    refine ⟨Eq,?_⟩
    intro x y z hc f
    rw [eqAt g hc f]
    exact ⟨fun ⟨w,r,q⟩ => ⟨w,w,r,q,rfl⟩,fun ⟨w,_,r,q,e⟩ => ⟨w,r,e.symm ▸ q⟩⟩
  intro n t
  refine ⟨m (T.action t (L.col n (num 0))),?_⟩
  intro x y z hc f
  exact memAt g hc f

theorem ByValue.eqMatch (g : ByValue L p d v) (a : lt (equal x y) d) (u : lt (equal i j) d)
    (r : Correspond d b R x i) (q : Correspond d b R y j) :
    Relates L (slots p d) v R (equal x y) (equal i j) := by
  have e : depth (equal x y) = depth (equal i j) := by rw [depthEq,depthEq]
  refine ⟨e,?_⟩
  intro n t z w f h k
  obtain ⟨B,read⟩ := g.equality n t
  have hz := read a f
  rw [e] at h
  rw [hz,read u h]
  exact exists_congr fun l => exists_congr fun l' =>
    and_congr (r z w k l) (and_congr (q z w k l') Iff.rfl)

theorem ByValue.memMatch (g : ByValue L p d v) (a : lt (LTF.H.pack 1 [x,y]) d) (u : lt (LTF.H.pack 1 [i,j]) d)
    (r : Correspond d b R x i) (q : Correspond d b R y j) :
    Relates L (slots p d) v R (LTF.H.pack 1 [x,y]) (LTF.H.pack 1 [i,j]) := by
  have e : depth (LTF.H.pack 1 [x,y]) = depth (LTF.H.pack 1 [i,j]) := by rw [depthMem,depthMem]
  refine ⟨e,?_⟩
  intro n t z w f h k
  obtain ⟨B,read⟩ := g.member n t
  have hz := read a f
  rw [e] at h
  rw [hz,read u h]
  exact exists_congr fun l => exists_congr fun l' =>
    and_congr (r z w k l) (and_congr (q z w k l') Iff.rfl)

variable (g : Command.Good L (edit p d) (atom L d b m) v d)
include g

theorem eqMatch (a : lt (equal x y) d) (u : lt (equal i j) d)
    (r : Correspond d b R x i) (q : Correspond d b R y j) :
    Relates L (slots p d) v R (equal x y) (equal i j) :=
  (byValue g).eqMatch a u r q

theorem memMatch (a : lt (LTF.H.pack 1 [x,y]) d) (u : lt (LTF.H.pack 1 [i,j]) d)
    (r : Correspond d b R x i) (q : Correspond d b R y j) :
    Relates L (slots p d) v R (LTF.H.pack 1 [x,y]) (LTF.H.pack 1 [i,j]) :=
  (byValue g).memMatch a u r q

#print axioms eqMatch
#print axioms memMatch
end LTF.TOP3.Command.Env
