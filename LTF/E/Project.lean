import LTF.E.Frame

/-! Reindex a pair of signs on either endpoint of a comparison. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H r g : Nat} {B : Col} {D X : Type}
  {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
  {A : D × X × X → Col → Prop}

theorem Test.left (h : Test (M.prod (L.prod L)) r A) :
    Test (M.prod ((L.prod L).prod (L.prod L))) r (fun p T => A (p.1,p.2.1) T) :=
  ⟨fun f v j t a => h.move (x := (_, _)) f ⟨v.1,v.2.1⟩ j t a,
   fun f k v e l a => h.raise (x := (_, _)) f k ⟨v.1,v.2.1⟩ e l a⟩

theorem Test.right (h : Test (M.prod (L.prod L)) r A) :
    Test (M.prod ((L.prod L).prod (L.prod L))) r (fun p T => A (p.1,p.2.2) T) :=
  ⟨fun f v j t a => h.move (x := (_, _)) f ⟨v.1,v.2.2⟩ j t a,
   fun f k v e l a => h.raise (x := (_, _)) f k ⟨v.1,v.2.2⟩ e l a⟩

def leftTwo (a : Two (M.prod (L.prod L)) r) :
    Two (M.prod ((L.prod L).prod (L.prod L))) r :=
  ⟨_, _, a.hp.left, a.hn.left⟩

def rightTwo (a : Two (M.prod (L.prod L)) r) :
    Two (M.prod ((L.prod L).prod (L.prod L))) r :=
  ⟨_, _, a.hp.right, a.hn.right⟩

def leftPoint (w : Point H B (M.prod ((L.prod L).prod (L.prod L)))) :
    Point H B (M.prod (L.prod L)) :=
  ⟨w.col, (w.arg.1,w.arg.2.1), w.use, w.valid.1, w.valid.2.1⟩

def rightPoint (w : Point H B (M.prod ((L.prod L).prod (L.prod L)))) :
    Point H B (M.prod (L.prod L)) :=
  ⟨w.col, (w.arg.1,w.arg.2.2), w.use, w.valid.1, w.valid.2.2⟩

theorem leftStep {w v : Point H B (M.prod ((L.prod L).prod (L.prod L)))} {n : Nat}
    (h : Point.Step n w v) : Point.Step n (leftPoint w) (leftPoint v) := by
  obtain ⟨C,u,x,y,e⟩ := h
  exact ⟨C,u,x,y,congrArg (fun p => (p.1,p.2.1)) e⟩

theorem rightStep {w v : Point H B (M.prod ((L.prod L).prod (L.prod L)))} {n : Nat}
    (h : Point.Step n w v) : Point.Step n (rightPoint w) (rightPoint v) := by
  obtain ⟨C,u,x,y,e⟩ := h
  exact ⟨C,u,x,y,congrArg (fun p => (p.1,p.2.2)) e⟩

def leftΓ (Γ : Signs.Test (Point.frame H B (M.prod (L.prod L)))) :
    Signs.Test (Point.frame H B (M.prod ((L.prod L).prod (L.prod L)))) where
  holds w := Γ (leftPoint w)
  stable h := Γ.stable (leftStep h)
  cov := by
    intro w v h
    obtain ⟨j,hj,x,y,e⟩ := h
    exact Γ.cov ⟨j,hj,x,y,congrArg (fun p => (p.1,p.2.1)) e⟩

def rightΓ (Γ : Signs.Test (Point.frame H B (M.prod (L.prod L)))) :
    Signs.Test (Point.frame H B (M.prod ((L.prod L).prod (L.prod L)))) where
  holds w := Γ (rightPoint w)
  stable h := Γ.stable (rightStep h)
  cov := by
    intro w v h
    obtain ⟨j,hj,x,y,e⟩ := h
    exact Γ.cov ⟨j,hj,x,y,congrArg (fun p => (p.1,p.2.2)) e⟩

variable {Γ : Signs.Test (Point.frame H B (M.prod (L.prod L)))}
  {a : Two (M.prod (L.prod L)) r} {hr : r < H}

theorem leftDual (h : Signs.Dual Γ (a.pair hr) g) :
    Signs.Dual (leftΓ Γ) ((leftTwo a).pair hr) g :=
  ⟨fun e t => h.direct (leftStep e) t, fun e t => h.inverse (leftStep e) t⟩

theorem rightDual (h : Signs.Dual Γ (a.pair hr) g) :
    Signs.Dual (rightΓ Γ) ((rightTwo a).pair hr) g :=
  ⟨fun e t => h.direct (rightStep e) t, fun e t => h.inverse (rightStep e) t⟩

end LTF.E
