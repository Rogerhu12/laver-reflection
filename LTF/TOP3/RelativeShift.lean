import LTF.TOP3.Relative

/-! Precomposition of a family transports its support by the same
row. The proofs use the full movement law only on the inner family. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M} {T : Table s t}
  {P : Slots T h M} {A B : M → M → Prop}
  {U b u v a c d i j k q r x y z : M}

theorem Family.shift (f : Family P U A) (w : Row T h q) :
    Family P (T.action q U) (shifted T h A q) := by
  refine ⟨shiftedDef T h f.defin q,?_,?_,?_⟩
  · rintro j x ⟨k,⟨a,_,_,e⟩,t⟩
    rw [← e.action U]
    exact ⟨a,(f.small t).2⟩
  · rintro j k x l r e ⟨a,⟨_,_,p,g⟩,t⟩
    obtain ⟨m,c'⟩ := compose T k q
    apply (shiftedAt f r w c').mpr
    exact f.congr p (c'.row r w) (e.before g c') t
  · rintro j r k x v l m ⟨a,⟨z,_,p,g⟩,t⟩
    obtain ⟨b,c'⟩ := compose T r a
    have eq : Compose T k q b := by
      refine ⟨c'.small,fun i => ?_⟩
      rw [c'.law,l.law,g.law]
    have ok : lt (T.action b U) s := by rw [eq.action]; exact m
    exact ⟨b,chainRow (l.row v z) w eq,f.move v c' ok t⟩

theorem shiftCongr (f : Family P U A) (w : Row T h q) (g : Row T h r)
    (e : Through T U q r) :
    shifted T h A q = shifted T h A r := by
  funext j x
  apply propext
  by_cases p : Row T h j
  · obtain ⟨l,a⟩ := compose T j q
    obtain ⟨m,k⟩ := compose T j r
    rw [shiftedAt f p w a,shiftedAt f p g k]
    have b := e.after a k
    exact ⟨f.congr (a.row p w) (k.row p g) b,
      f.congr (k.row p g) (a.row p w) b.symm⟩
  exact iff_of_false (fun ⟨_,t,_⟩ => p t.1) (fun ⟨_,t,_⟩ => p t.1)

theorem shiftZero (f : Family P U A) (e : le h s) (_b : le U s) :
    shifted T h A (num 0) = A := by
  funext j x
  apply propext
  by_cases p : Row T h j
  · obtain ⟨l,a⟩ := compose T j (num 0)
    rw [shiftedAt f p (Row.zero T e) a]
    have z := Through.zeroRight a U
    exact ⟨f.congr (a.row p (Row.zero T e)) p z,
      f.congr p (a.row p (Row.zero T e)) z.symm⟩
  exact iff_of_false (fun ⟨_,t,_⟩ => p t.1) (fun t => p (f.small t).1)

theorem shiftCompose (f : Family P U A) (w : Row T h q) (g : Row T h r)
    (e : Compose T r q k) :
    shifted T h (shifted T h A q) r = shifted T h A k := by
  funext j x
  apply propext
  by_cases p : Row T h j
  · obtain ⟨l,a⟩ := compose T j r
    obtain ⟨m,c'⟩ := compose T l q
    obtain ⟨n,d'⟩ := compose T j k
    rw [shiftedAt (f.shift w) p g a,shiftedAt f (a.row p g) w c',
      shiftedAt f p (e.row g w) d']
    have eq : Through T U m n := by
      apply Through.equal
      intro i
      rw [c'.law,a.law,d'.law,e.law]
    have r₁ := c'.row (a.row p g) w
    have r₂ := d'.row p (e.row g w)
    exact ⟨f.congr r₁ r₂ eq,f.congr r₂ r₁ eq.symm⟩
  exact iff_of_false (fun ⟨_,t,_⟩ => p t.1) (fun ⟨_,t,_⟩ => p t.1)

#print axioms shiftCompose
end LTF.TOP3.Command.Relative
