import LTF.RULES.RawFold

/-! A model-internal graph certificate for each actual Raw tree fold. -/
namespace LTF.RULES.RawFold
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
variable {M : Type} [Ops M] [IsPA M]
variable (f : B.Raw.A) (parameter : M)

def Rule (t n y : M) :=
  (n = num 0 ∧ y = num 0) ∨
    (n ≠ num 0 ∧ ∃ a b u v, Left n a ∧ Right n b ∧ mark t a u ∧ mark t b v ∧
      Runs f (pair parameter (pair n (pair u v))) y)

def Closed (t : M) := ∀ n y, mark t n y → Rule f parameter t n y
def Graph (n y : M) := ∃ t, mark t n y ∧ Closed f parameter t

theorem graphDef : Definable₂ (Graph f parameter) := by
  let dr := RawRec.runDef (M := M) f
  let dl := RawRec.runDef (M := M) B.Raw.A.id.tl.hd
  let dd := RawRec.runDef (M := M) B.Raw.A.id.tl.tl.hd
  unfold Definable₂ Graph Closed Rule Left Right
  repeat' first
    | apply app₂ dr
    | apply app₂ dl
    | apply app₂ dd
    | apply dp_mark
    | apply dt_pair
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_ex
    | apply dp_all

variable {f parameter} {t s n y : M}

theorem Rule.mono (h : Rule f parameter t n y)
    (keep : ∀ a b, mark t a b → mark s a b) : Rule f parameter s n y := by
  rcases h with zero | ⟨ne,a,b,u,v,l,r,ha,hb,run⟩
  · exact .inl zero
  · exact .inr ⟨ne,a,b,u,v,l,r,keep a u ha,keep b v hb,run⟩

theorem merge (ht : Closed f parameter t) (hs : Closed f parameter s) :
    ∃ u, Closed f parameter u ∧
      (∀ a b, mark t a b → mark u a b) ∧ (∀ a b, mark s a b → mark u a b) := by
  obtain ⟨u,hu⟩ := Join.combine t s
  have left (a b : M) (h : mark t a b) : mark u a b := (hu a b).mpr (.inl h)
  have right (a b : M) (h : mark s a b) : mark u a b := (hu a b).mpr (.inr h)
  refine ⟨u,?_,left,right⟩
  intro a b h
  exact ((hu a b).mp h).elim (fun q => (ht a b q).mono left)
    (fun q => (hs a b q).mono right)

theorem record (ht : Closed f parameter t) (root : Rule f parameter t n y) :
    Graph f parameter n y := by
  obtain ⟨s,hs⟩ := Diagonal.singleton n y
  obtain ⟨u,hu⟩ := Join.combine t s
  have keep (a b : M) (h : mark t a b) : mark u a b := (hu a b).mpr (.inl h)
  refine ⟨u,(hu n y).mpr (.inr ((hs n y).mpr ⟨rfl,rfl⟩)),?_⟩
  intro a b h
  rcases (hu a b).mp h with old | new
  · exact (ht a b old).mono keep
  · obtain ⟨rfl,rfl⟩ := (hs a b).mp new
    exact root.mono keep

theorem empty (f : B.Raw.A) (parameter : M) : Closed f parameter (num 0) :=
  fun _ _ h => (not_lt_zero _ (Names.bit_lt h)).elim

theorem Graph.zero (f : B.Raw.A) (parameter : M) : Graph f parameter (num 0) (num 0) :=
  record (empty f parameter) (.inl ⟨rfl,rfl⟩)

theorem Graph.step {a b u v : M} (ne : n ≠ num 0) (l : Left n a) (r : Right n b)
    (ga : Graph f parameter a u) (gb : Graph f parameter b v)
    (run : Runs f (pair parameter (pair n (pair u v))) y) : Graph f parameter n y := by
  obtain ⟨t,ha,ht⟩ := ga
  obtain ⟨s,hb,hs⟩ := gb
  obtain ⟨w,hw,left,right⟩ := merge ht hs
  exact record hw (.inr ⟨ne,a,b,u,v,l,r,left a u ha,right b v hb,run⟩)

theorem Graph.fromRun {p a : B.Raw.A} {x n y : M}
    (hp : Runs p x parameter) (ha : Runs a x n)
    (run : Runs (B.Raw.A.foldP p a f) x y) : Graph f parameter n y :=
  invariant p a f (Graph f parameter) (graphDef f parameter) parameter
    (Graph.zero f parameter) (fun _ _ _ _ _ _ => Graph.step) hp ha run

theorem Graph.atZero (h : Graph f parameter (num 0) y) : y = num 0 := by
  obtain ⟨t,root,closed⟩ := h
  rcases closed _ _ root with ⟨_,e⟩ | ⟨ne,_⟩
  · exact e
  · exact (ne rfl).elim

theorem Graph.node (h : Graph f parameter n y) (ne : n ≠ num 0) :
    ∃ a b u v, Left n a ∧ Right n b ∧ Graph f parameter a u ∧ Graph f parameter b v ∧
      Runs f (pair parameter (pair n (pair u v))) y := by
  obtain ⟨t,root,closed⟩ := h
  rcases closed _ _ root with ⟨e,_⟩ | ⟨_,a,b,u,v,l,r,ha,hb,run⟩
  · exact (ne e).elim
  · exact ⟨a,b,u,v,l,r,⟨t,ha,closed⟩,⟨t,hb,closed⟩,run⟩

theorem Graph.unique {z : M} (h : Graph f parameter n y) (g : Graph f parameter n z) :
    y = z := by
  let dg := graphDef (M := M) f parameter
  let Q := fun n => ∀ y z, Graph f parameter n y → Graph f parameter n z → y = z
  have dp : Definable Q := by
    unfold Definable Q
    repeat' first
      | apply app₂ dg
      | apply dt_const
      | apply dt_var
      | apply dp_eq
      | apply dp_imp
      | apply dp_all
  suffices Q n from this y z h g
  apply strong_induction_on n dp
  intro n ih y z hy hz
  by_cases ne : n = num 0
  · subst n
    exact hy.atZero.trans hz.atZero.symm
  obtain ⟨a,b,u,v,ha,hb,ga,gb,run⟩ := hy.node ne
  obtain ⟨c,d,w,o,hc,hd,gc,gd,other⟩ := hz.node ne
  rw [RawRun.unique hc ha] at gc
  rw [RawRun.unique hd hb] at gd
  have uw := ih a (leftSmall ne ha) u w ga gc
  have vo := ih b (rightSmall ne hb) v o gb gd
  rw [← uw,← vo] at other
  exact RawRun.unique run other

theorem Graph.toRun {p a : B.Raw.A} {x n y : M}
    (hp : Runs p x parameter) (ha : Runs a x n) (h : Graph f parameter n y) :
    Runs (B.Raw.A.foldP p a f) x y := by
  obtain ⟨z,run⟩ := RawRun.total (B.Raw.A.foldP p a f) x
  rw [h.unique (Graph.fromRun hp ha run)]
  exact run

theorem graphIff {p a : B.Raw.A} {x n y : M}
    (hp : Runs p x parameter) (ha : Runs a x n) :
    Runs (B.Raw.A.foldP p a f) x y ↔ Graph f parameter n y :=
  ⟨Graph.fromRun hp ha,Graph.toRun hp ha⟩

#print axioms Graph.fromRun
#print axioms Graph.unique
#print axioms Graph.toRun
end LTF.RULES.RawFold
