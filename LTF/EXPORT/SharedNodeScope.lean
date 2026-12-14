import LTF.EXPORT.SharedTermFacts
import LTF.EXPORT.SharedCopies
import LTF.EXPORT.SharedValueOutside

/-! Structural certificates for the original binary-node scope checks.
The original allocator has room below the parameter, and the copied
output lies above it. No graph is evaluated to decide free occurrence. -/
namespace LTF.EXPORT.Shared.NodeScope
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term)

private theorem andOutside {p q : Formula} {v : Nat}
    (hp : p.occurs v = false) (hq : q.occurs v = false) :
    (conj p q).occurs v = false := by
  simp only [conj,Formula.occurs,hp,hq,Bool.false_or]

private theorem exOutside {p : Formula} {x v : Nat} (hp : p.occurs v = false) :
    (ex x p).occurs v = false := by
  simp [ex,Formula.occurs,hp]

private theorem exBound (x : Nat) (p : Formula) : (ex x p).occurs x = false := by
  simp [ex,Formula.occurs]

private theorem nodeFirst (x y : Nat) (p q g : Formula) :
    (Binary.node x y p q g).occurs x = false := exBound _ _

private theorem nodeSecond (x y : Nat) (p q g : Formula) :
    (Binary.node x y p q g).occurs y = false :=
  exOutside (exBound _ _)

private theorem rowOutside {p q g : Formula} {v : Nat}
    (hp : p.occurs v = false) (hq : q.occurs v = false) (hg : g.occurs v = false) :
    (Binary.row p q g).occurs v = false := andOutside hp (andOutside hq hg)

private theorem nodeOutside {p q g : Formula} {x y v : Nat}
    (hp : p.occurs v = false) (hq : q.occurs v = false) (hg : g.occurs v = false) :
    (Binary.node x y p q g).occurs v = false :=
  exOutside (exOutside (rowOutside hp hq hg))

theorem formalOutside (k : Operations.Kind) (z v : Nat) (above : z+3 ≤ v) :
    (Primitive.formal k z).occurs v = false := by
  unfold Primitive.formal
  rw [← occurs_toB,roundtrip]
  exact ((Operations.operation k)
    (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩).bounded v above

theorem totalScope {n : Nat} (k : Operations.Kind) (r d : Nat)
    (t u : Term n) (z : Nat) (low : d ≤ z)
    (leftRoom : ValueIndices.freshTop (z+1) t < r)
    (rightRoom : ValueIndices.freshTop (z+2) u < r) :
    Binary.TotalScope (Environment.context r d)
      (formalValue r d t (z+1)) (formalValue r d u (z+2)) (Primitive.formal k z)
      (Environment.natural (z+1)) (Environment.natural (z+2))
      (Environment.natural z) (z+1) (z+2) z := by
  let c := Environment.context r d
  let p := formalValue r d t (z+1)
  let q := formalValue r d u (z+2)
  let g := Primitive.formal k z
  have margin : z+2 < r := Nat.lt_of_le_of_lt (ValueIndices.start_le (z+2) u) rightRoom
  have cx : c.occurs (z+1) = false := Copies.contextOutside r d (z+1) (by omega) (by omega)
  have cy : c.occurs (z+2) = false := Copies.contextOutside r d (z+2) (by omega) (by omega)
  have cz : c.occurs z = false := Copies.contextOutside r d z low (by omega)
  have py : p.occurs (z+2) = false :=
    ValueOutside.outside r d t (z+1) (z+2) (by omega) leftRoom
      (by omega) (by omega) (by omega)
  have pz : p.occurs z = false :=
    ValueOutside.outside r d t (z+1) z (by omega) leftRoom low (by omega) (by omega)
  have qz : q.occurs z = false :=
    ValueOutside.outside r d u (z+2) z (by omega) rightRoom low (by omega) (by omega)
  have nxy := Environment.naturalOutside (z+1) (z+2) (by omega)
  have nxz := Environment.naturalOutside (z+1) z (by omega)
  have nyz := Environment.naturalOutside (z+2) z (by omega)
  have nzx := Environment.naturalOutside z (z+1) (by omega)
  have nzy := Environment.naturalOutside z (z+2) (by omega)
  change Binary.TotalScope c p q g _ _ _ (z+1) (z+2) z
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [Binary.clear,cx]
  · have h := andOutside nxy py
    simp [Binary.clear,h,cy]
  · have hp := andOutside nxz pz
    have hq := andOutside nyz qz
    simp [Binary.clear,hp,hq,cz]
  · exact exOutside (andOutside nzx (nodeFirst (z+1) (z+2) p q g))
  · exact exOutside (andOutside nzy (nodeSecond (z+1) (z+2) p q g))

theorem totalCheck {n : Nat} (k : Operations.Kind) (r d : Nat)
    (t u : Term n) (z : Nat) (low : d ≤ z)
    (leftRoom : ValueIndices.freshTop (z+1) t < r)
    (rightRoom : ValueIndices.freshTop (z+2) u < r) :
    Binary.TotalScope.check (Environment.context r d)
      (formalValue r d t (z+1)) (formalValue r d u (z+2)) (Primitive.formal k z)
      (Environment.natural (z+1)) (Environment.natural (z+2))
      (Environment.natural z) (z+1) (z+2) z = true := by
  have h := totalScope k r d t u z low leftRoom rightRoom
  unfold Binary.TotalScope.check
  exact decide_eq_true ⟨h.first,h.second,h.third,h.outFirst,h.outSecond⟩

theorem uniqueScope {n : Nat} (k : Operations.Kind) (r d : Nat)
    (t u : Term n) (z w : Nat) (low : d ≤ z)
    (leftRoom : ValueIndices.freshTop (z+1) t < r)
    (rightRoom : ValueIndices.freshTop (z+2) u < r) (high : r < w) :
    Binary.UniqueScope (Environment.context r d)
      (formalValue r d t (z+1)) (formalValue r d u (z+2)) (Primitive.formal k z)
      ((formalValue r d t (z+1)).change (z+1) (w+1))
      ((formalValue r d u (z+2)).change (z+2) (w+2))
      (Terms.copiedOperation k z w)
      ((Binary.node (z+1) (z+2) (formalValue r d t (z+1))
        (formalValue r d u (z+2)) (Primitive.formal k z)).change z w)
      (z+1) (z+2) (w+1) (w+2) z w := by
  let c := Environment.context r d
  let p := formalValue r d t (z+1)
  let q := formalValue r d u (z+2)
  let g := Primitive.formal k z
  let pc := p.change (z+1) (w+1)
  let qc := q.change (z+2) (w+2)
  let gc := Terms.copiedOperation k z w
  let a := Binary.node (z+1) (z+2) p q g
  let copied := a.change z w
  have margin : z+2 < r := Nat.lt_of_le_of_lt (ValueIndices.start_le (z+2) u) rightRoom
  have cx : c.occurs (z+1) = false := Copies.contextOutside r d (z+1) (by omega) (by omega)
  have cy : c.occurs (z+2) = false := Copies.contextOutside r d (z+2) (by omega) (by omega)
  have cu : c.occurs (w+1) = false := Copies.contextOutside r d (w+1) (by omega) (by omega)
  have cv : c.occurs (w+2) = false := Copies.contextOutside r d (w+2) (by omega) (by omega)
  have pu : p.occurs (w+1) = false :=
    ValueOutside.outside r d t (z+1) (w+1) (by omega) leftRoom
      (by omega) (by omega) (by omega)
  have pv : p.occurs (w+2) = false :=
    ValueOutside.outside r d t (z+1) (w+2) (by omega) leftRoom
      (by omega) (by omega) (by omega)
  have qu : q.occurs (w+1) = false :=
    ValueOutside.outside r d u (z+2) (w+1) (by omega) rightRoom
      (by omega) (by omega) (by omega)
  have qv : q.occurs (w+2) = false :=
    ValueOutside.outside r d u (z+2) (w+2) (by omega) rightRoom
      (by omega) (by omega) (by omega)
  have gu : g.occurs (w+1) = false := formalOutside k z (w+1) (by omega)
  have gv : g.occurs (w+2) = false := formalOutside k z (w+2) (by omega)
  have ax : a.occurs (z+1) = false := nodeFirst _ _ _ _ _
  have ay : a.occurs (z+2) = false := nodeSecond _ _ _ _ _
  have au : a.occurs (w+1) = false := nodeOutside pu qu gu
  have av : a.occurs (w+2) = false := nodeOutside pv qv gv
  have ox : copied.occurs (z+1) = false :=
    ValueOutside.changeOutside a z w (z+1) ax (by omega)
  have oy : copied.occurs (z+2) = false :=
    ValueOutside.changeOutside a z w (z+2) ay (by omega)
  have ou : copied.occurs (w+1) = false :=
    ValueOutside.changeOutside a z w (w+1) au (by omega)
  have ov : copied.occurs (w+2) = false :=
    ValueOutside.changeOutside a z w (w+2) av (by omega)
  have ry : (ex (z+2) (Binary.row p q g)).occurs (z+2) = false := exBound _ _
  have ru : (Binary.row p q g).occurs (w+1) = false := rowOutside pu qu gu
  have rv : (Binary.row p q g).occurs (w+2) = false := rowOutside pv qv gv
  have eu : (ex (z+2) (Binary.row p q g)).occurs (w+1) = false := exOutside ru
  have ev : (ex (z+2) (Binary.row p q g)).occurs (w+2) = false := exOutside rv
  have bound : (ex (w+2) (Binary.row pc qc gc)).occurs (w+2) = false := exBound _ _
  change Binary.UniqueScope c p q g pc qc gc copied (z+1) (z+2) (w+1) (w+2) z w
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Binary.clear,ox,cx]
    exact ax
  · simp [Binary.clear,ry,oy,cy]
    exact ay
  · simp [Binary.clear,ru,eu,ou,cu]
    exact au
  · simp [Binary.clear,bound,rv,ev,ov,cv]
    exact av
  · have xw : z+1 ≠ w := by omega
    have xz : z+1 ≠ z := by omega
    simp [Formula.occurs,xw,xz]
  · have yw : z+2 ≠ w := by omega
    have yz : z+2 ≠ z := by omega
    simp [Formula.occurs,yw,yz]
  · have uw : w+1 ≠ w := by omega
    have uz : w+1 ≠ z := by omega
    simp [Formula.occurs,uw,uz]
  · have vw : w+2 ≠ w := by omega
    have vz : w+2 ≠ z := by omega
    simp [Formula.occurs,vw,vz]

theorem uniqueCheck {n : Nat} (k : Operations.Kind) (r d : Nat)
    (t u : Term n) (z w : Nat) (low : d ≤ z)
    (leftRoom : ValueIndices.freshTop (z+1) t < r)
    (rightRoom : ValueIndices.freshTop (z+2) u < r) (high : r < w) :
    Binary.UniqueScope.check (Environment.context r d)
      (formalValue r d t (z+1)) (formalValue r d u (z+2)) (Primitive.formal k z)
      ((formalValue r d t (z+1)).change (z+1) (w+1))
      ((formalValue r d u (z+2)).change (z+2) (w+2))
      (Terms.copiedOperation k z w)
      ((Binary.node (z+1) (z+2) (formalValue r d t (z+1))
        (formalValue r d u (z+2)) (Primitive.formal k z)).change z w)
      (z+1) (z+2) (w+1) (w+2) z w = true := by
  have h := uniqueScope k r d t u z w low leftRoom rightRoom high
  unfold Binary.UniqueScope.check
  exact decide_eq_true ⟨h.first,h.second,h.third,h.fourth,
    h.outFirst,h.outSecond,h.outThird,h.outFourth⟩

#print axioms formalOutside
#print axioms totalScope
#print axioms uniqueScope
#print axioms totalCheck
#print axioms uniqueCheck
end LTF.EXPORT.Shared.NodeScope
