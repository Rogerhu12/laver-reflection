import LTF.TOPQUOT.Digits

/-! Arithmetic labels first map to a linearly ordered family of
distinct classes modulo the given observational equality. A class
is retained only when it belongs to the internally good part. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.B.ArithGraph (InOmega AtMost AddGraph MulGraph PowGraph)
namespace Kit
variable {D : Table M} (L : Kit D.raw) (A : D.Arithmetic) {i j k u v : M}

def Retained (i : M) := G.W L.outer.mem (L.outer.read i)

noncomputable def bank := L.row (D.cls A.block)

theorem rawMem (x : L.base.World) (i : M) :
    L.outer.mem x (L.outer.read i) ↔ ∃ j, D.R j i ∧ L.outer.read j = x := by
  change L.base.mem x (L.base.cls (D.cls i)) ↔ _
  rw [L.base.mem_cls]
  constructor
  · rintro ⟨y,hy,t⟩
    obtain ⟨j,rfl⟩ := D.rep y
    exact ⟨j,hy,t⟩
  rintro ⟨j,hj,t⟩
  exact ⟨D.cls j,hj,t⟩

theorem asLabel (h : L.Retained i) : (L.label i).val = L.outer.read i :=
  congrArg Subtype.val (L.data.old ⟨L.outer.read i,h⟩)

theorem labelEq (e : D.E i j) : L.label i = L.label j :=
  congrArg L.point (D.eq_cls.mpr e)

theorem outerEq (e : D.E i j) : L.outer.read i = L.outer.read j :=
  congrArg L.base.cls (D.eq_cls.mpr e)

theorem outerIn (r : D.R i j) : L.outer.mem (L.outer.read i) (L.outer.read j) :=
  (L.rawMem _ _).mpr ⟨i,r,rfl⟩

theorem retainedOf (h : L.Retained j) (r : D.R i j) : L.Retained i :=
  G.W.down h (L.outerIn r) L.data.rows

theorem memLabel (h : L.Retained i) (x : L.Sets) :
    L.world.mem x (L.label i) ↔ ∃ j, D.R j i ∧ L.label j = x := by
  change L.outer.mem x.val (L.label i).val ↔ _
  rw [L.asLabel h,L.rawMem]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  rw [← L.asLabel (L.retainedOf h hj)]
  exact ⟨Subtype.ext,congrArg Subtype.val⟩

theorem bankMem (x : L.Sets) :
    L.world.mem x (L.bank A) ↔ ∃ i, D.R i A.block ∧ L.Retained i ∧ L.label i = x := by
  apply (L.data.through L.cuts (L.outer.read A.block) x).trans
  rw [L.rawMem]
  constructor
  · rintro ⟨i,hi,e⟩
    have ok : L.Retained i := by
      unfold Retained
      rw [e]
      exact x.property
    exact ⟨i,hi,ok,Subtype.ext ((L.asLabel ok).trans e)⟩
  rintro ⟨i,hi,ok,rfl⟩
  exact ⟨i,hi,(L.asLabel ok).symm⟩

theorem zeroRetained : L.Retained A.zero := by
  apply G.W.up
  intro x hx
  obtain ⟨i,hi,_⟩ := (L.rawMem x A.zero).mp hx
  exact (A.empty i hi).elim

theorem emptyLabel : G.EmptyAt L.world.mem (L.label A.zero) := by
  intro x hx
  obtain ⟨i,hi,_⟩ := (L.memLabel (L.zeroRetained A) x).mp hx
  exact A.empty i hi

theorem succRetained (ni : D.R i A.block) (hi : L.Retained i) : L.Retained (A.succ i) := by
  apply G.W.up
  intro x hx
  obtain ⟨j,hj,rfl⟩ := (L.rawMem x (A.succ i)).mp hx
  rcases (A.row i ni j).mp hj with m|e
  · exact L.retainedOf hi m
  rw [L.outerEq e]
  exact hi

theorem succLabel (ni : D.R i A.block) (hi : L.Retained i) :
    G.Next L.world.mem (L.label i) (L.label (A.succ i)) := by
  intro x
  rw [L.memLabel (L.succRetained A ni hi),L.memLabel hi]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases (A.row i ni j).mp hj with m|e
    · exact .inl ⟨j,m,rfl⟩
    exact .inr (L.labelEq e)
  rintro (⟨j,hj,rfl⟩|rfl)
  · exact ⟨j,(A.row i ni j).mpr (.inl hj),rfl⟩
  exact ⟨i,(A.row i ni i).mpr (.inr (D.equiv.refl i)),rfl⟩

#print axioms bankMem
#print axioms succLabel
end Kit
end LTF.TOPQUOT
