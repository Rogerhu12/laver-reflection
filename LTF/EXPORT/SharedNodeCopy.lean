import LTF.EXPORT.SharedNodeScope
import LTF.EXPORT.SharedCopyRollback

/-! The copied node has the same bound-name indices as the node
with fresh operand binders. Every ordinary change uses its actual
free-for proof, derived from bounds on all names. -/
namespace LTF.EXPORT.Shared.NodeCopy
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term)
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

private abbrev oldEnv (z : Nat) := atBinder (z+2) (atBinder (z+1) id)
private abbrev newEnv (w : Nat) := atBinder (w+2) (atBinder (w+1) id)

private theorem belowBound {p : Formula} {w i : Nat}
    (bound : p.bound ≤ w) (free : p.occurs i = true) : i < w := by
  by_cases inside : i < w
  · exact inside
  have absent := (SchemeBody.Index.unused p i 0 (by omega)).1
  rw [absent] at free
  contradiction

private theorem leftEnvironment (z w i : Nat) (room : z+2 < w) (small : i < w)
    (iy : i ≠ z+2) (iz : i ≠ z) :
    LTF.B.Fm.setAt (oldEnv z) z (oldEnv z w) i =
      LTF.B.Fm.setAt (newEnv w) (z+1) (newEnv w (w+1)) i := by
  have iu : i ≠ w+1 := by omega
  have iv : i ≠ w+2 := by omega
  have xy : z+1 ≠ z+2 := by omega
  have xz : z+1 ≠ z := by omega
  have xu : z+1 ≠ w+1 := by omega
  have xv : z+1 ≠ w+2 := by omega
  by_cases ix : i = z+1
  · subst i
    simp [LTF.B.Fm.setAt,oldEnv,newEnv,atBinder,xz,xy]
  · simp [LTF.B.Fm.setAt,oldEnv,newEnv,atBinder,ix,iy,iz,iu,iv]

private theorem rightEnvironment (z w i : Nat) (room : z+2 < w) (small : i < w)
    (ix : i ≠ z+1) (iz : i ≠ z) :
    LTF.B.Fm.setAt (oldEnv z) z (oldEnv z w) i =
      LTF.B.Fm.setAt (newEnv w) (z+2) (newEnv w (w+2)) i := by
  have iu : i ≠ w+1 := by omega
  have iv : i ≠ w+2 := by omega
  have yz : z+2 ≠ z := by omega
  by_cases iy : i = z+2
  · subst i
    simp [LTF.B.Fm.setAt,oldEnv,newEnv,atBinder,yz]
  · simp [LTF.B.Fm.setAt,oldEnv,newEnv,atBinder,ix,iy,iz,iu,iv]

private abbrev newFirst (z w : Nat) :=
  LTF.B.Fm.setAt (newEnv w) (z+2) (newEnv w (w+2))

private abbrev newSecond (z w : Nat) :=
  LTF.B.Fm.setAt (newFirst z w) (z+1) (newFirst z w (w+1))

private abbrev newThird (z w : Nat) :=
  LTF.B.Fm.setAt (newSecond z w) z (newSecond z w w)

private theorem graphEnvironment (z w i : Nat) (room : z+2 < w) (small : i < w) :
    LTF.B.Fm.setAt (oldEnv z) z (oldEnv z w) i = newThird z w i := by
  have iu : i ≠ w+1 := by omega
  have iv : i ≠ w+2 := by omega
  have xy : z+1 ≠ z+2 := by omega
  have xz : z+1 ≠ z := by omega
  have yz : z+2 ≠ z := by omega
  have wx : w ≠ z+1 := by omega
  have wy : w ≠ z+2 := by omega
  have ux : w+1 ≠ z+1 := by omega
  have uy : w+1 ≠ z+2 := by omega
  have vx : w+2 ≠ z+1 := by omega
  have vy : w+2 ≠ z+2 := by omega
  by_cases iz : i = z
  · subst i
    simp [LTF.B.Fm.setAt,oldEnv,newEnv,newFirst,newSecond,newThird,atBinder,wx,wy]
  · by_cases ix : i = z+1
    · subst i
      simp [LTF.B.Fm.setAt,oldEnv,newEnv,newFirst,newSecond,newThird,
        atBinder,xz,xy,uy]
    · by_cases iy : i = z+2
      · subst i
        simp [LTF.B.Fm.setAt,oldEnv,newEnv,newFirst,newSecond,newThird,
          atBinder,yz,Ne.symm xy]
      · simp [LTF.B.Fm.setAt,oldEnv,newEnv,newFirst,newSecond,newThird,
          atBinder,iz,ix,iy,iu,iv]

private theorem leftIndices (p : Formula) (z w : Nat)
    (room : z+2 < w) (bound : p.bound ≤ w)
    (outsideY : p.occurs (z+2) = false) (outsideZ : p.occurs z = false) :
    indices (oldEnv z) (p.change z w) =
      indices (newEnv w) (p.change (z+1) (w+1)) := by
  have source := LTF.B.FromTape.Body.Witness.Index.changeSafe p z w (oldEnv z)
    (SchemeBody.Index.reversible p z w bound).1
  have target := LTF.B.FromTape.Body.Witness.Index.changeSafe p (z+1) (w+1) (newEnv w)
    (SchemeBody.Index.reversible p (z+1) (w+1) (by omega)).1
  refine source.trans (Eq.trans ?_ target.symm)
  apply LTF.B.FromTape.Body.Witness.Index.congrFree
  intro i free
  have iy : i ≠ z+2 := by intro same; subst i; rw [outsideY] at free; contradiction
  have iz : i ≠ z := by intro same; subst i; rw [outsideZ] at free; contradiction
  exact leftEnvironment z w i room (belowBound bound free) iy iz

private theorem rightIndices (q : Formula) (z w : Nat)
    (room : z+2 < w) (bound : q.bound ≤ w)
    (outsideX : q.occurs (z+1) = false) (outsideZ : q.occurs z = false) :
    indices (oldEnv z) (q.change z w) =
      indices (newEnv w) (q.change (z+2) (w+2)) := by
  have source := LTF.B.FromTape.Body.Witness.Index.changeSafe q z w (oldEnv z)
    (SchemeBody.Index.reversible q z w bound).1
  have target := LTF.B.FromTape.Body.Witness.Index.changeSafe q (z+2) (w+2) (newEnv w)
    (SchemeBody.Index.reversible q (z+2) (w+2) (by omega)).1
  refine source.trans (Eq.trans ?_ target.symm)
  apply LTF.B.FromTape.Body.Witness.Index.congrFree
  intro i free
  have ix : i ≠ z+1 := by intro same; subst i; rw [outsideX] at free; contradiction
  have iz : i ≠ z := by intro same; subst i; rw [outsideZ] at free; contradiction
  exact rightEnvironment z w i room (belowBound bound free) ix iz

private theorem reorder (g : Formula) (z w : Nat) (room : z+2 < w) :
    ((g.change (z+1) (w+1)).change (z+2) (w+2)).change z w =
      ((g.change z w).change (z+1) (w+1)).change (z+2) (w+2) := by
  calc
    ((g.change (z+1) (w+1)).change (z+2) (w+2)).change z w =
        ((g.change (z+1) (w+1)).change z w).change (z+2) (w+2) :=
      CopyRollback.commute (g.change (z+1) (w+1)) (z+2) (w+2) z w
        (by omega) (by omega) (by omega)
    _ = ((g.change z w).change (z+1) (w+1)).change (z+2) (w+2) :=
      congrArg (fun p : Formula => p.change (z+2) (w+2))
        (CopyRollback.commute g (z+1) (w+1) z w (by omega) (by omega) (by omega))

private theorem graphIndices (g : Formula) (z w : Nat)
    (room : z+2 < w) (bound : g.bound ≤ w) :
    indices (oldEnv z) (g.change z w) =
      indices (newEnv w) (((g.change (z+1) (w+1)).change (z+2) (w+2)).change z w) := by
  let g0 := g.change z w
  let g1 := g0.change (z+1) (w+1)
  have b0 : g0.bound ≤ w+1 :=
    PrimitiveBounds.changeBound g z w (w+1) (by omega) (by omega)
  have b1 : g1.bound ≤ w+2 :=
    PrimitiveBounds.changeBound g0 (z+1) (w+1) (w+2) (by omega) (by omega)
  have source := LTF.B.FromTape.Body.Witness.Index.changeSafe g z w (oldEnv z)
    (SchemeBody.Index.reversible g z w bound).1
  have last := LTF.B.FromTape.Body.Witness.Index.changeSafe g1 (z+2) (w+2) (newEnv w)
    (SchemeBody.Index.reversible g1 (z+2) (w+2) b1).1
  have middle := LTF.B.FromTape.Body.Witness.Index.changeSafe g0 (z+1) (w+1) (newFirst z w)
    (SchemeBody.Index.reversible g0 (z+1) (w+1) b0).1
  have first := LTF.B.FromTape.Body.Witness.Index.changeSafe g z w (newSecond z w)
    (SchemeBody.Index.reversible g z w bound).1
  have target :
      indices (newEnv w) (((g.change (z+1) (w+1)).change (z+2) (w+2)).change z w) =
        indices (newThird z w) g :=
    (congrArg (indices (newEnv w)) (reorder g z w room)).trans
      (last.trans (middle.trans first))
  refine source.trans (Eq.trans ?_ target.symm)
  apply LTF.B.FromTape.Body.Witness.Index.congrFree
  intro i free
  exact graphEnvironment z w i room (belowBound bound free)

private theorem nodeChange (p q g : Formula) (z w : Nat) :
    (Binary.node (z+1) (z+2) p q g).change z w =
      Binary.node (z+1) (z+2) (p.change z w) (q.change z w) (g.change z w) := by
  have xz : z+1 ≠ z := by omega
  have yz : z+2 ≠ z := by omega
  simp only [Binary.node,Binary.row,ex,conj,Formula.change,if_neg xz,if_neg yz]

private theorem andIndices {σ τ : Nat → Nat} {p q p' q' : Formula}
    (hp : indices σ p = indices τ p') (hq : indices σ q = indices τ q') :
    indices σ (conj p q) = indices τ (conj p' q') := by
  change conj (indices σ p) (indices σ q) = conj (indices τ p') (indices τ q')
  rw [hp,hq]

private theorem exIndices {σ τ : Nat → Nat} {i j : Nat} {p q : Formula}
    (same : indices (atBinder i σ) p = indices (atBinder j τ) q) :
    indices σ (ex i p) = indices τ (ex j q) :=
  congrArg (fun p : Formula => neg (all 0 (neg p))) same

theorem nodeIndices (p q g : Formula) (z w : Nat)
    (room : z+2 < w) (bp : p.bound ≤ w) (bq : q.bound ≤ w) (bg : g.bound ≤ w)
    (py : p.occurs (z+2) = false) (pz : p.occurs z = false)
    (qx : q.occurs (z+1) = false) (qz : q.occurs z = false) :
    indices id ((Binary.node (z+1) (z+2) p q g).change z w) =
      indices id (Binary.node (w+1) (w+2)
        (p.change (z+1) (w+1)) (q.change (z+2) (w+2))
        (((g.change (z+1) (w+1)).change (z+2) (w+2)).change z w)) := by
  rw [nodeChange]
  apply exIndices
  apply exIndices
  exact andIndices (leftIndices p z w room bp py pz)
    (andIndices (rightIndices q z w room bq qx qz) (graphIndices g z w room bg))

theorem formalIndices {n : Nat} (k : Operations.Kind) (r d : Nat)
    (t u : Term n) (z w : Nat) (low : d ≤ z)
    (leftRoom : ValueIndices.freshTop (z+1) t < r)
    (rightRoom : ValueIndices.freshTop (z+2) u < r)
    (high : r < w)
    (bp : (formalValue r d t (z+1)).bound ≤ w)
    (bq : (formalValue r d u (z+2)).bound ≤ w)
    (bg : (Primitive.formal k z).bound ≤ w) :
    indices id ((Binary.node (z+1) (z+2)
      (formalValue r d t (z+1)) (formalValue r d u (z+2))
      (Primitive.formal k z)).change z w) =
      indices id (Binary.node (w+1) (w+2)
        ((formalValue r d t (z+1)).change (z+1) (w+1))
        ((formalValue r d u (z+2)).change (z+2) (w+2))
        (Terms.copiedOperation k z w)) := by
  have margin : z+2 < r := Nat.lt_of_le_of_lt (ValueIndices.start_le (z+2) u) rightRoom
  apply nodeIndices _ _ _ z w (by omega) bp bq bg
  · exact ValueOutside.outside r d t (z+1) (z+2) (by omega) leftRoom
      (by omega) (by omega) (by omega)
  · exact ValueOutside.outside r d t (z+1) z (by omega) leftRoom low (by omega) (by omega)
  · exact ValueOutside.outside r d u (z+2) (z+1) (by omega) rightRoom
      (by omega) (by omega) (by omega)
  · exact ValueOutside.outside r d u (z+2) z (by omega) rightRoom low (by omega) (by omega)

#print axioms nodeIndices
#print axioms formalIndices
end LTF.EXPORT.Shared.NodeCopy
