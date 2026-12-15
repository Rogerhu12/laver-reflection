import LTF.CHOICE.CollapseRank

/-! Absolute ranks under an arbitrary initial inclusion. This
requires no power-set agreement between successive universes. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  {a b f : X}

theorem rankHistory (I : Initial r s i)
    (h : Recursion.History r (Base.Gather r (Base.Lower r)) f) :
    Recursion.History s (Base.Gather s (Base.Lower s)) (i f) := by
  intro x y e
  obtain ⟨u,v,rfl,rfl,p⟩ := oldEntry I e
  obtain ⟨m,d⟩ := h u v p
  constructor
  · intro a ma
    obtain ⟨z,mz,rfl⟩ := (initialTrace I _ _).mp ma
    obtain ⟨w,q⟩ := m z mz
    exact ⟨i w,I.read_up q⟩
  intro z
  constructor
  · intro mz
    obtain ⟨a,ma,rfl⟩ := (initialTrace I _ _).mp mz
    obtain ⟨j,b,l,q,k⟩ := (d a).mp ma
    exact ⟨i j,i b,(I.edge _ _).mp l,I.read_up q,k.imp (I.edge _ _).mp (congrArg i)⟩
  rintro ⟨j,b,l,q,k⟩
  obtain ⟨w,c,rfl,rfl,t⟩ := oldEntry I q
  have mw := (I.edge _ _).mpr l
  rcases k with k|rfl
  · obtain ⟨a,ma,rfl⟩ := (initialTrace I _ _).mp k
    exact (I.edge _ _).mp ((d a).mpr ⟨w,c,mw,t,.inl ma⟩)
  exact (I.edge _ _).mp ((d _).mpr ⟨w,c,mw,t,.inr rfl⟩)

theorem rankUp (I : Initial r s i) (A : Base r) (B : Base s) (x : X) :
    i (A.rank x) = B.rank (i x) := by
  obtain ⟨f,m,k⟩ := A.computed A.rankRule x
  exact Recursion.unique B B.rankRule ⟨i f,rankHistory I m,I.read_up k⟩
    (B.computed B.rankRule (i x))

theorem stageEntry (I : Initial r s i) (A : Base r) (B : Base s)
    (ord : Ordinal r a) (x : X) : r x (A.stage a) ↔ s (i x) (B.stage (i a)) := by
  rw [A.memStage ord,B.memStage (initialOrdinal I a ord),← rankUp I A B]
  exact I.edge _ _

theorem stageStable (I : Initial r s i) (A : Base r) (B : Base s)
    (ord : Ordinal r a) (old : ∀ y, s y (B.stage (i a)) → ∃ x, i x = y) :
    i (A.stage a) = B.stage (i a) := by
  apply B.ext
  intro y
  constructor
  · intro e
    obtain ⟨x,h,rfl⟩ := (initialTrace I _ _).mp e
    exact (stageEntry I A B ord x).mp h
  intro e
  obtain ⟨x,rfl⟩ := old y e
  exact (I.edge _ _).mp ((stageEntry I A B ord x).mpr e)

#print axioms stageStable
end LTF.CHOICE.Collapse
