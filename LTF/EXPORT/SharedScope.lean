import LTF.EXPORT.SharedSyntax

/-! Exact free support of the finite shared syntax. The temporary
binder counter is arbitrary; every bound name is handled by the
syntactic free-variable test itself. -/
namespace LTF.EXPORT.Shared.Scope
open LTF.B (Fm)
open LTF.B.FromTape.GraphTemplate
abbrev Graph := LTF.B.FromTape.GraphTemplate.Z

private def Clean (v : Nat) (p : Graph) := ∀ i, (p i).free v = false
variable {v : Nat}

private theorem eqClean {x y : Nat} (hx : v ≠ x) (hy : v ≠ y) :
    Clean v (eqZ x y) := by intro i; simp [eqZ,Fm.free,hx,hy]

private theorem memClean {x y : Nat} (hx : v ≠ x) (hy : v ≠ y) :
    Clean v (memZ x y) := by intro i; simp [memZ,Fm.free,hx,hy]

private theorem notClean {p : Graph} (hp : Clean v p) : Clean v (notZ p) := hp

private theorem impClean {p q : Graph} (hp : Clean v p) (hq : Clean v q) :
    Clean v (joinZ Fm.imp p q) := by intro i; simp [joinZ,Fm.free,hp i,hq i]

private theorem andClean {p q : Graph} (hp : Clean v p) (hq : Clean v q) :
    Clean v (joinZ LTF.B.ZFHelpers.andF p q) := by
  intro i
  simp [joinZ,LTF.B.ZFHelpers.andF,Fm.free,hp i,hq i]

private theorem orClean {p q : Graph} (hp : Clean v p) (hq : Clean v q) :
    Clean v (joinZ LTF.B.ZFHelpers.orF p q) := by
  intro i
  simp [joinZ,LTF.B.ZFHelpers.orF,Fm.free,hp i,hq i]

private theorem iffClean {p q : Graph} (hp : Clean v p) (hq : Clean v q) :
    Clean v (joinZ LTF.B.ZFHelpers.iffF p q) := by
  intro i
  simp [joinZ,LTF.B.ZFHelpers.iffF,LTF.B.ZFHelpers.andF,Fm.free,hp i,hq i]

private theorem allClean {p : Nat → Graph}
    (h : ∀ x, v ≠ x → Clean v (p x)) : Clean v (allZ p) := by
  intro i
  by_cases same : v = i
  · simp [allZ,Fm.free,same]
  · have inner := h i same (i+1)
    simp [allZ,Fm.free,inner]

private theorem exClean {p : Nat → Graph}
    (h : ∀ x, v ≠ x → Clean v (p x)) : Clean v (exZ p) := by
  intro i
  by_cases same : v = i
  · simp [exZ,LTF.B.ZFHelpers.exF,Fm.free,same]
  · have inner := h i same (i+1)
    simp [exZ,LTF.B.ZFHelpers.exF,Fm.free,inner]

private theorem onClean {a : Nat} {p : Nat → Graph} (ha : v ≠ a)
    (hp : ∀ x, v ≠ x → Clean v (p x)) : Clean v (onSet a p) :=
  allClean (fun x hx => impClean (memClean hx ha) (hp x hx))

private theorem inClean {a : Nat} {p : Nat → Graph} (ha : v ≠ a)
    (hp : ∀ x, v ≠ x → Clean v (p x)) : Clean v (inSet a p) :=
  exClean (fun x hx => andClean (memClean hx ha) (hp x hx))

private theorem emptyClean {x : Nat} (hx : v ≠ x) : Clean v (emptyZ x) :=
  allClean (fun _ hi => notClean (memClean hi hx))

private theorem successorClean {x y : Nat} (hx : v ≠ x) (hy : v ≠ y) :
    Clean v (succZ x y) :=
  allClean (fun _ hi => iffClean (memClean hi hy)
    (orClean (memClean hi hx) (eqClean hi hx)))

private theorem pairClean {p x y : Nat} (hp : v ≠ p) (hx : v ≠ x) (hy : v ≠ y) :
    Clean v (pairZ p x y) :=
  allClean (fun _ hi => iffClean (memClean hi hp)
    (orClean (eqClean hi hx) (eqClean hi hy)))

private theorem orderedClean {p x y : Nat} (hp : v ≠ p) (hx : v ≠ x) (hy : v ≠ y) :
    Clean v (ordered p x y) :=
  exClean (fun _ hu => exClean (fun _ hw =>
    andClean (pairClean hu hx hx)
      (andClean (pairClean hw hx hy) (pairClean hp hu hw))))

private theorem atClean {f x y : Nat} (hf : v ≠ f) (hx : v ≠ x) (hy : v ≠ y) :
    Clean v (atZ f x y) :=
  inClean hf (fun _ hp => orderedClean hp hx hy)

private theorem functionClean {f d : Nat} (hf : v ≠ f) (hd : v ≠ d) :
    Clean v (functionOn f d) :=
  andClean
    (onClean hf (fun _ hp => inClean hd (fun _ hx =>
      exClean (fun _ hy => orderedClean hp hx hy))))
    (onClean hd (fun _ hx => exClean (fun _ hy =>
      andClean (atClean hf hx hy)
        (allClean (fun _ hz => impClean (atClean hf hx hz) (eqClean hy hz))))))

private theorem inductiveClean {a : Nat} (ha : v ≠ a) :
    Clean v (inductiveSet a) :=
  andClean (inClean ha (fun _ hx => emptyClean hx))
    (onClean ha (fun _ hx => inClean ha (fun _ hy => successorClean hx hy)))

private theorem naturalClean {x : Nat} (hx : v ≠ x) : Clean v (natZ x) :=
  allClean (fun _ ha => impClean (inductiveClean ha) (memClean hx ha))

private theorem iterateClean {base : Nat → Graph} {next : Nat → Nat → Graph}
    {y z : Nat} (hy : v ≠ y) (hz : v ≠ z)
    (hb : ∀ b, v ≠ b → Clean v (base b))
    (hn : ∀ a b, v ≠ a → v ≠ b → Clean v (next a b)) :
    Clean v (iterateZ base next y z) :=
  exClean (fun _ hd => exClean (fun _ hf => exClean (fun _ ho =>
    andClean (successorClean hy hd)
      (andClean (functionClean hf hd)
        (andClean (emptyClean ho)
          (andClean (exClean (fun b h => andClean (hb b h) (atClean hf ho h)))
            (andClean (atClean hf hy hz)
              (onClean hy (fun _ hi =>
                exClean (fun _ hj => exClean (fun a ha => exClean (fun b h =>
                  andClean (successorClean hi hj)
                    (andClean (atClean hf hi ha)
                      (andClean (atClean hf hj h) (hn a b ha h)))))))))))))))

private theorem addClean {x y z : Nat} (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) :
    Clean v (addZ x y z) :=
  iterateClean hy hz (fun _ hb => eqClean hx hb)
    (fun _ _ ha hb => successorClean ha hb)

private theorem mulClean {x y z : Nat} (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) :
    Clean v (mulZ x y z) :=
  iterateClean hy hz (fun _ hb => emptyClean hb)
    (fun _ _ ha hb => addClean ha hx hb)

private theorem powClean {x y z : Nat} (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) :
    Clean v (powZ x y z) :=
  iterateClean hy hz
    (fun _ hb => exClean (fun _ ho => andClean (emptyClean ho) (successorClean ho hb)))
    (fun _ _ ha hb => mulClean ha hx hb)

theorem emptyOutside (x i v : Nat) (hx : v ≠ x) : (emptyZ x i).free v = false :=
  emptyClean hx i

theorem successorOutside (x y i v : Nat) (hx : v ≠ x) (hy : v ≠ y) :
    (succZ x y i).free v = false := successorClean hx hy i

theorem naturalOutside (x i v : Nat) (hx : v ≠ x) : (natZ x i).free v = false :=
  naturalClean hx i

theorem addOutside (x y z i v : Nat) (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) :
    (addZ x y z i).free v = false := addClean hx hy hz i

theorem mulOutside (x y z i v : Nat) (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) :
    (mulZ x y z i).free v = false := mulClean hx hy hz i

theorem powOutside (x y z i v : Nat) (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) :
    (powZ x y z i).free v = false := powClean hx hy hz i

private theorem binaryOutside (op : Nat → Nat → Nat → Graph) (z v : Nat) (p q : Fm)
    (left : v ≠ z+1 → p.free v = false) (right : v ≠ z+2 → q.free v = false)
    (operation : v ≠ z+1 → v ≠ z+2 → (op (z+1) (z+2) z (z+3)).free v = false) :
    (Shared.binaryValue op z p q).free v = false := by
  by_cases first : v = z+1
  · simp [Shared.binaryValue,LTF.B.ZFHelpers.exF,Fm.free,first]
  by_cases second : v = z+2
  · simp [Shared.binaryValue,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.andF,Fm.free,second]
  · simp [Shared.binaryValue,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.andF,Fm.free,
      left first,right second,operation first second]

theorem termOutside {n : Nat} (t : LTF.A.Tm n) (r d z v : Nat)
    (parameter : v ≠ r) (output : v ≠ z) (above : d ≤ v) :
    (Shared.term r d t z).free v = false := by
  induction t generalizing z with
  | var i =>
    by_cases old : i.val < d
    · have name : v ≠ d-1-i.val := by omega
      simp [Shared.term,old,Fm.free,output,name]
    · simp [Shared.term,old,Fm.free,output,parameter]
  | zero => exact emptyOutside z (z+1) v output
  | succ t ih =>
    by_cases bound : v = z+1
    · simp [Shared.term,Shared.nextValue,LTF.B.ZFHelpers.exF,Fm.free,bound]
    · have child := ih (z+1) bound
      have edge := successorOutside (z+1) z (z+2) v bound output
      simp [Shared.term,Shared.nextValue,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.andF,
        Fm.free,child,edge]
  | add t u ih jh =>
    exact binaryOutside addZ z v _ _ (fun h => ih _ h) (fun h => jh _ h)
      (fun h k => addOutside _ _ _ _ _ h k output)
  | mul t u ih jh =>
    exact binaryOutside mulZ z v _ _ (fun h => ih _ h) (fun h => jh _ h)
      (fun h k => mulOutside _ _ _ _ _ h k output)
  | pow t u ih jh =>
    exact binaryOutside powZ z v _ _ (fun h => ih _ h) (fun h => jh _ h)
      (fun h k => powOutside _ _ _ _ _ h k output)

private theorem atomOutside (rel : Nat → Nat → Fm) (d v : Nat) (p q : Fm)
    (left : v ≠ d → p.free v = false) (right : v ≠ d+1 → q.free v = false)
    (relation : v ≠ d → v ≠ d+1 → (rel d (d+1)).free v = false) :
    (Shared.atom rel d p q).free v = false := by
  by_cases first : v = d
  · simp [Shared.atom,LTF.B.ZFHelpers.exF,Fm.free,first]
  by_cases second : v = d+1
  · simp [Shared.atom,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.andF,Fm.free,second]
  · simp [Shared.atom,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.andF,Fm.free,
      left first,right second,relation first second]

private theorem restrictOutside (d v : Nat) (first : v ≠ d) (second : v ≠ d+1) :
    (Shared.restrict d).free v = false := by
  have natural := naturalOutside d (d+2) v first
  simp [Shared.restrict,LTF.B.ZFHelpers.andF,Fm.free,natural,first,second]

theorem matrixOutside {n : Nat} (p : LTF.A.Bd n) (r d v : Nat)
    (parameter : v ≠ r) (above : d ≤ v) :
    (Shared.matrix r d p).free v = false := by
  induction p generalizing d with
  | bot =>
    by_cases bound : v = d <;> simp [Shared.matrix,Fm.free,bound]
  | eq t u =>
    exact atomOutside Fm.eq d v _ _
      (fun h => termOutside t r d d v parameter h above)
      (fun h => termOutside u r d (d+1) v parameter h above)
      (fun h k => by simp [Fm.free,h,k])
  | lt t u =>
    exact atomOutside Fm.mem d v _ _
      (fun h => termOutside t r d d v parameter h above)
      (fun h => termOutside u r d (d+1) v parameter h above)
      (fun h k => by simp [Fm.free,h,k])
  | imp p q ih jh =>
    simp [Shared.matrix,Fm.free,ih d above,jh d above]
  | conj p q ih jh =>
    simp [Shared.matrix,LTF.B.ZFHelpers.andF,Fm.free,ih d above,jh d above]
  | all t p ih =>
    by_cases outer : v = d+1
    · simp [Shared.matrix,Shared.univ,LTF.B.ZFHelpers.exF,Fm.free,outer]
    have value := termOutside t r d (d+1) v parameter outer above
    by_cases inner : v = d
    · subst v
      simp [Shared.matrix,Shared.univ,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.andF,
        Fm.free,value]
    · have tail := ih (d+1) (by omega)
      have guard := restrictOutside d v inner outer
      simp [Shared.matrix,Shared.univ,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.andF,
        Fm.free,value,tail,guard]
  | ex t p ih =>
    by_cases outer : v = d+1
    · simp [Shared.matrix,Shared.exist,LTF.B.ZFHelpers.exF,Fm.free,outer]
    have value := termOutside t r d (d+1) v parameter outer above
    by_cases inner : v = d
    · subst v
      simp [Shared.matrix,Shared.exist,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.andF,
        Fm.free,value]
    · have tail := ih (d+1) (by omega)
      have guard := restrictOutside d v inner outer
      simp [Shared.matrix,Shared.exist,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.andF,
        Fm.free,value,tail,guard]

theorem blocksOutside {n : Nat} (p : LTF.A.Bd n) (r d k v : Nat)
    (parameter : v ≠ r) (above : d ≤ v) :
    (Shared.blocks r d k p).free v = false := by
  induction k generalizing d with
  | zero => exact matrixOutside p r d v parameter above
  | succ k ih =>
    by_cases bound : v = d
    · simp [Shared.blocks,Shared.binder,LTF.B.ZFHelpers.exF,Fm.free,bound]
    · have tail := ih (d+1) (by omega)
      have natural := naturalOutside d (d+1) v bound
      simp [Shared.blocks,Shared.binder,LTF.B.ZFHelpers.exF,LTF.B.ZFHelpers.andF,
        Fm.free,tail,natural]

theorem bodyOutside (r v : Nat) (different : v ≠ r) :
    (Shared.body r).free v = false :=
  blocksOutside LTF.A.sigmaBlock.body r 0 LTF.A.sigmaBlock.arity v different (by omega)

#print axioms termOutside
#print axioms matrixOutside
#print axioms blocksOutside
#print axioms bodyOutside
end LTF.EXPORT.Shared.Scope
