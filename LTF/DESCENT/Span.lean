import LTF.RULES.RawFormation

/-! Fresh indices for the internal ZF programs. We read the exact span
fold, including both child calls on indices in atomic nodes. -/
namespace LTF.DESCENT.Span
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.B.Raw
open LTF.RULES LTF.RULES.RawRun LTF.RULES.RawTree
open LTF.H6.Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M] {n x y i j : M}

def bigger (a b : A) := a.add (b.sub a)

def body : A :=
  let t := A.id.hd
  let i := t.tl.hd
  let j := t.tl.tl.hd
  let u := A.id.tl.hd
  let v := A.id.tl.tl
  let m := (bigger i j).add (.lit 1)
  mux t.hd m m u (bigger u v) (bigger (i.add (.lit 1)) v)

def step := body.comp A.id.tl
theorem layout : span = A.foldP (.lit 0) A.id step := rfl

abbrev Bound (n y : M) := Runs span n y

private theorem unfoldAt (h : Bound n y) (ne : n ≠ num 0) :
    ∃ i j u v, RawFold.Left n i ∧ RawFold.Right n j ∧
      Bound i u ∧ Bound j v ∧ Runs body (pair n (pair u v)) y := by
  rw [Bound,layout] at h
  have key {p : M} : Runs (.lit 0) p (num 0) := rfl
  have id {p : M} : Runs A.id p p := rfl
  obtain ⟨a,b,u,v,ha,hb,hu,hv,ht⟩ := (RawFold.Graph.fromRun key id h).node ne
  refine ⟨a,b,u,v,ha,hb,?_,?_,?_⟩
  · rw [Bound,layout]
    exact RawFold.Graph.toRun key id hu
  · rw [Bound,layout]
    exact RawFold.Graph.toRun key id hv
  obtain ⟨z,hz,run⟩ := compIff.mp ht
  rwa [sndOf hz] at run

theorem maximum {a b : A} (ha : Runs a x i) (hb : Runs b x j)
    (h : Runs (bigger a b) x y) : le i y ∧ le j y := by
  obtain ⟨u,hu,v,hv,rfl⟩ := addIff.mp h
  rw [RawRun.unique hu ha]
  refine ⟨le_add_right _ _,?_⟩
  obtain ⟨p,hp,q,hq,d⟩ := subIff.mp hv
  rw [RawRun.unique hp hb,RawRun.unique hq ha] at d
  rcases d with e|⟨_,e⟩
  · rw [add_comm,e]
    exact le_refl _
  · exact le_trans e (le_add_right _ _)

theorem inc {a : A} (ha : Runs a x i) : Runs (a.add (.lit 1)) x (S i) :=
  addIff.mpr ⟨_,ha,_,(show Runs (.lit 1) x (num 1) from rfl),by rw [numeral 0,add_succ,add_zero]⟩

private theorem children {k : Nat} (h : Bound (atom k i j) y) :
    ∃ u v, Bound i u ∧ Bound j v ∧ Runs body (pair (atom k i j) (pair u v)) y := by
  obtain ⟨a,b,u,v,ha,hb,hu,hv,h⟩ := unfoldAt h (atomNe k i j)
  rw [RawRun.unique ha (atomLeft k i j)] at hu
  rw [RawRun.unique hb (atomRight k i j)] at hv
  exact ⟨_,_,hu,hv,h⟩

private theorem root {u v : M} {k : Nat} :
    Runs A.id.hd (pair (atom k i j) (pair u v)) (atom k i j) :=
  RawAccess.head (show Runs A.id _ (pair (atom k i j) (pair u v)) from rfl)

private theorem splitting {a b : A} (ha : Runs a x i) (hb : Runs b x j)
    (h : Runs ((bigger a b).add (.lit 1)) x y) : lt i y ∧ lt j y := by
  obtain ⟨m,hm,v,hv,rfl⟩ := addIff.mp h
  rw [runLit hv,numeral 0,add_succ,add_zero]
  have r := maximum ha hb hm
  exact ⟨lt_succ.mpr r.1,lt_succ.mpr r.2⟩

theorem variables {k : Nat} (t : k = 0 ∨ k = 1) (h : Bound (atom k i j) y) :
    lt i y ∧ lt j y := by
  obtain ⟨u,v,_,_,ht⟩ := children h
  have hr := root (k := k) (u := u) (v := v) (i := i) (j := j)
  have hi := RawAccess.head (RawAccess.tail hr)
  have hj := RawAccess.head (RawAccess.tail (RawAccess.tail hr))
  rcases t with rfl|rfl
  · exact splitting hi hj (mux0 (RawAccess.head hr) ht)
  · exact splitting hi hj (mux1 (RawAccess.head hr) ht)

theorem negative (h : Bound (Choice.negCode i) y) : Bound i y := by
  obtain ⟨a,b,u,v,ha,_,hu,_,ht⟩ := unfoldAt h (negNe _)
  rw [RawRun.unique ha (negLeft i)] at hu
  have z : Runs A.id (pair (Choice.negCode i) (pair u v))
      (pair (Choice.negCode i) (pair u v)) := rfl
  have eq := RawRun.unique (mux2 (RawAccess.head (RawAccess.head z)) ht)
    (RawAccess.head (RawAccess.tail z))
  rwa [eq]

theorem implication (h : Bound (atom 3 i j) y) :
    ∃ a b, Bound i a ∧ Bound j b ∧ le a y ∧ le b y := by
  obtain ⟨u,v,hi,hj,ht⟩ := children h
  have z : Runs A.id (pair (atom 3 i j) (pair u v)) (pair (atom 3 i j) (pair u v)) := rfl
  exact ⟨_,_,hi,hj,maximum (RawAccess.head (RawAccess.tail z))
    (RawAccess.tail (RawAccess.tail z)) (mux3 (RawAccess.head (RawAccess.head z)) ht)⟩

theorem binder (h : Bound (atom 4 i j) y) : lt i y ∧ ∃ b, Bound j b ∧ le b y := by
  obtain ⟨u,v,_,hj,ht⟩ := children h
  have z : Runs A.id (pair (atom 4 i j) (pair u v)) (pair (atom 4 i j) (pair u v)) := rfl
  have hr := RawAccess.head z
  have m := maximum (inc (RawAccess.head (RawAccess.tail hr)))
    (RawAccess.tail (RawAccess.tail z)) (mux4 (RawAccess.head hr) ht)
  exact ⟨lt_of_lt_of_le (lt_succ_self _) m.1,v,hj,m.2⟩

end LTF.DESCENT.Span
