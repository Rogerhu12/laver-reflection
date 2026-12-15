import LTF.GROWTH.Small.Formula

/-! The even observations, including observation zero, are stored
at their own consecutive indices in the output code. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (Saved image Edge decodeEdge)
variable {C} {A F : M → M} {K D B : M}

theorem rowsOf {U V : M → M} (e : Edge C.table (num 0) H U V)
    (a : Saved s H x U) (b : Saved s H y V) :
    Rows H s c (U (num 0)) x y := by
  obtain ⟨_,_,v,_,_,r⟩ := (decodeEdge C.table e.src e.dst a b).mpr e
  rw [v.unique (a _ (zero_le _))] at r
  exact r

theorem Scene.hit (h : Scene C A H l D a F) (t : le (S (S i)) (day l))
    (u : Saved s H x (image C.table (F i) A))
    (v : Saved s H y (image C.table (F (S (S i))) A)) (p : le j H) :
    Hits s c a x y j :=
  ⟨_,_,u _ p,v _ p,(C.table.graph h.small _ _).mpr
    ⟨(u _ p).1,(v _ p).1,h.shift _ t _⟩⟩

theorem Scene.observed (h : Scene C A H l D a F) (g : Spine C r K A) (hr : le H r)
    (p : lt (num 1) s) (base : Saved s H B A) :
    ∃ X T, Digit (pow s (S H)) X (num 0) T ∧ Saved s H T (image C.table (F (num 4)) A) ∧
      Usable l H s c B X ∧ Chain l H s c a X := by
  have d : Definable₂ (fun (i u : M) => day i = u) := by unfold day; definable
  have v := graphComp (F := day) (G := F) d h.graph
  obtain ⟨X,get⟩ := g.grid (F := fun i => F (day i)) (n := l) hr p v
    (fun _ z => h.live _ (dayLe z))
  obtain ⟨T,z,f⟩ := get _ (zero_le _)
  change Saved s H T (image C.table (F (day (num 0))) A) at f
  rw [dayZero] at f
  refine ⟨X,T,z,f,?_,?_⟩
  · intro i u
    have q := lt_succ.mp u
    obtain ⟨x,y,b⟩ := get i q
    have e := h.base _ (dayPos i) (dayLe q)
    exact ⟨x,y,columnOf e.dst b,(decodeEdge C.table e.src e.dst base b).mpr e⟩
  intro i u
  obtain ⟨x,z,b⟩ := get i (le_of_lt u)
  obtain ⟨y,w,d⟩ := get _ (succ_le_of_lt u)
  have e := h.edge _ _ (dayRise i) (dayLe (succ_le_of_lt u))
  refine ⟨x,y,z,w,(decodeEdge C.table e.src e.dst b d).mpr e,?_⟩
  change Saved s H y (image C.table (F (day (S i))) A) at d
  rw [dayNext] at d
  exact fun _ m => h.hit (dayStep u) b d (lt_succ.mp m)

#print axioms Scene.observed
end LTF.GROWTH.Small
