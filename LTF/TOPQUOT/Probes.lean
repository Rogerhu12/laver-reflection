import LTF.TOPQUOT.Digits

/-! The graph seen on the bottom row may contain irrelevant objects.
First separate its coded numerical triples on raw representatives.
Only the resulting subrow is passed to the extensional quotient. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.TOP2 (Describes)

namespace Table
variable (D : Table M) {x y p a i j z v : M}

theorem opAt (h : D.opName i j p) :
    G.OP D.edge (D.cls i) (D.cls j) (D.cls p) := by
  obtain ⟨b,c,hb,hc,t⟩ := h
  exact ⟨D.cls b,D.cls c,D.two hb,D.two hc,D.two t⟩

theorem opBack (h : G.OP D.edge (D.cls i) (D.cls j) (D.cls p)) :
    D.opName i j p := by
  obtain ⟨b,c,hb,hc,t⟩ := h
  obtain ⟨u,rfl⟩ := D.rep b
  obtain ⟨w,rfl⟩ := D.rep c
  have k (a b c : M) (h : G.Double D.edge (D.cls a) (D.cls b) (D.cls c)) :
      D.doubleName a b c := by
    intro z
    exact (h (D.cls z)).trans (or_congr D.eq_cls D.eq_cls)
  exact ⟨u,w,k _ _ _ hb,k _ _ _ hc,k _ _ _ t⟩

theorem tripleCongr (h : D.triple i j z a) (eq : D.E z v) : D.triple i j v a := by
  obtain ⟨p,l,r⟩ := h
  have q := D.opAt r
  rw [D.eq_cls.mpr eq] at q
  exact ⟨p,l,D.opBack q⟩

def numericTriple (r : X → X → Prop) (b a : X) :=
  ∃ i j z p, r i b ∧ r j b ∧ r z b ∧ G.OP r i j p ∧ G.OP r p z a

def probe : Describes 2 (fun _ r t => numericTriple r (t 1) (t 0)) := by
  unfold numericTriple
  apply Describes.ex
  apply Describes.ex
  apply Describes.ex
  apply Describes.ex
  exact .both (.mem 2 1) (.both (.mem 3 1) (.both (.mem 4 1)
    (.both (.pair 5 2 3) (.pair 0 5 4))))

theorem probeAt {b : M} :
    numericTriple D.edge (D.cls b) (D.cls a) ↔
    ∃ i j z, D.R i b ∧ D.R j b ∧ D.R z b ∧ D.triple i j z a := by
  constructor
  · rintro ⟨i,j,z,p,hi,hj,hz,l,r⟩
    obtain ⟨u,rfl⟩ := D.rep i
    obtain ⟨v,rfl⟩ := D.rep j
    obtain ⟨w,rfl⟩ := D.rep z
    obtain ⟨q,rfl⟩ := D.rep p
    exact ⟨u,v,w,hi,hj,hz,q,D.opBack l,D.opBack r⟩
  rintro ⟨u,v,w,hi,hj,hz,q,l,r⟩
  exact ⟨D.cls u,D.cls v,D.cls w,D.cls q,hi,hj,hz,D.opAt l,D.opAt r⟩

theorem probeSlice (s : Slicing D.raw) (b : M) :
    G.Slice D.edge (numericTriple D.edge (D.cls b)) := by
  apply s
  let e := D.raw.put (num 0) (num 1) (D.cls b)
  refine ⟨num probe.code.body.code,e,num 0,wfNumeral _,?_⟩
  intro x
  rw [World.atSlot,D.raw.standard,probe.eval]
  change numericTriple D.edge (D.raw.value (D.raw.put e (num 0) x) (num 1))
    (D.raw.value (D.raw.put e (num 0) x) (num 0)) ↔ _
  have ne : (num 1 : M) ≠ num 0 := fun h => Nat.one_ne_zero (num_inj.mp h)
  rw [D.raw.here,D.raw.other _ _ ne]
  unfold e
  rw [D.raw.here]

end Table
end LTF.TOPQUOT
