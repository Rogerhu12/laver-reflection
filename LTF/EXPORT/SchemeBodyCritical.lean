import LTF.EXPORT.SchemeBodyLevel

/-! Convert the entire critical-chain clause. The old chain contains
an extra membership assertion for the initial value. The independent
chain keeps its range restriction via mapsTo at the original endpoint. -/
namespace LTF.EXPORT.SchemeBody
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (N)
open LTF.B (Fm)
open LTF.EXPORT.SchemeCode

private def lastName (n : Nat) : Fin (n+4) := ⟨n+3, by omega⟩

private def afterStart (n e : Nat) :=
  conj (neg (entry (n+4) e (n+3) (n+3)))
    (all (n+4) (imp (mem (n+4) (n+3)) (entry (n+5) e (n+4) (n+4))))

private def oldStart (n e l : Nat) :=
  conj (fromB (B.emptyAt (n+2))) (conj (entry (n+4) (n+1) (n+2) (n+3))
    (conj (mem (n+3) l)
      (conj (fromB (B.EmbeddingFormula.ordinal (lastName n)).body) (afterStart n e))))

private def newStart (n e : Nat) :=
  conj (all (n+4) (neg (mem (n+4) (n+2)))) (conj (entry (n+4) (n+1) (n+2) (n+3))
    (conj (fromB (ordinalAt (n+3) (n+4))) (afterStart n e)))

private def initial (n e l : Nat) : Arrow (oldStart n e l) (newStart n e) := by
  have h : Seq [oldStart n e l] (oldStart n e l) := Seq.top
  have z := (Seq.mp.liftTree (zeroAt (n+2) (n+4) (by omega))).mp h.first
  have o := (Seq.mp.liftTree (ordinal (lastName n))).mp h.second.second.second.first
  exact (z.pair (h.second.first.pair (o.pair h.second.second.second.second))).intro.proof

private def entries (n e : Nat) :=
  conj (entry (n+6) (n+1) (n+2) (n+4))
    (conj (entry (n+6) (n+1) (n+3) (n+5)) (entry (n+6) e (n+4) (n+5)))

private def iterate (n e m z : Nat) :=
  all (n+2) (imp (mem (n+2) m)
    (ex (n+3) (ex (n+4) (ex (n+5) (conj (successor (n+2) (n+3) z) (entries n e))))))

private def changeIterate (n e m : Nat) :
    Arrow (iterate n e m (successName (n+2) (n+3))) (iterate n e m (n+6)) :=
  under (n+2) (contraCov (same (mem (n+2) m))
    (underEx (n+3) (underEx (n+4) (underEx (n+5)
      (both (changeSucc (n+2) (n+3) (n+6) (by omega) (by omega))
        (same (entries n e)))))))

private def funName (n : Nat) : Fin (n+2) := ⟨n+1,by omega⟩
private def domName (n : Nat) : Fin (n+2) := ⟨n,by omega⟩

private def oldChain {n : Nat} (e l m : Fin n) :=
  ex n (ex (n+1) (conj (successor m n (successName m n))
    (conj (fromB (B.EmbeddingFormula.mapsTo (funName n) (domName n) (B.ArithGraph.u₂ l)).body)
      (conj (ex (n+2) (ex (n+3) (oldStart n e l)))
        (iterate n e m (successName (n+2) (n+3)))))))

private def newChain (n e l m : Nat) :=
  ex n (ex (n+1) (conj (successor m n (n+2))
    (conj (fromB (mapAt (n+2) (n+1) n l))
      (conj (ex (n+2) (ex (n+3) (newStart n e)))
        (iterate n e m (n+6))))))

private def criticalFormula (e l m : Nat) :
    Reify.Exact (LaverReflection.critical (N e) (N l) (N m)) :=
  Reify.syntaxKit.crit (e := N e) (l := N l) (m := N m) () () ()

def criticalAt (n e l m : Nat) := (criticalFormula e l m (N n)).val

theorem criticalCode (n e l m : Nat) :
    (criticalAt n e l m).code = SchemeCode.read (LaverReflection.critical (N e) (N l) (N m) (N n) 0) :=
  (criticalFormula e l m (N n)).property

private theorem implementationChain {n : Nat} (e l m : Fin n) :
    fromB (B.EmbeddingFormula.critical e l m).body = oldChain e l m := rfl

private def firstPart : Fm → Fm
  | .neg (.imp a (.neg _)) => a
  | p => p

private def restPart : Fm → Fm
  | .neg (.imp _ (.neg b)) => b
  | p => p

private def openPart : Fm → Fm
  | .neg (.all _ (.neg p)) => p
  | p => p

private def chainCore (n e l m : Nat) :=
  openPart (openPart (criticalAt n e l m))

private theorem independentPieces (n e l m : Nat) :
    fromB (criticalAt n e l m) =
      ex n (ex (n+1) (conj (fromB (firstPart (chainCore n e l m)))
        (conj (fromB (firstPart (restPart (chainCore n e l m))))
          (conj (fromB (firstPart (restPart (restPart (chainCore n e l m)))))
            (fromB (restPart (restPart (restPart (chainCore n e l m))))))))) := rfl

private theorem independentSuccessor (n e l m : Nat) :
    fromB (firstPart (chainCore n e l m)) = successor m n (n+2) := rfl

private def chainMap (n e l m : Nat) :=
  firstPart (restPart (chainCore n e l m))

private theorem chainMapReify (n e l m : Nat) :
    chainMap n e l m =
      (Reify.syntaxKit.map (f := LaverReflection.inc (N n)) (d := N n)
        (r := N l) () () () (LaverReflection.inc (LaverReflection.inc (N n)))).val := rfl

private theorem fromKitFunctionValue (f d i : LaverReflection.T) :
    fromB ((Reify.syntaxKit.func (f := f) (d := d) () () i).val) =
      newFunction (SchemeCode.read (i 0)) (SchemeCode.read (f 0)) (SchemeCode.read (d 0)) := rfl

private theorem fromKitEntry (f x y i : LaverReflection.T) :
    fromB ((Reify.syntaxKit.entry (f := f) (x := x) (y := y) () () () i).val) =
      entry (SchemeCode.read (i 0)) (SchemeCode.read (f 0)) (SchemeCode.read (x 0)) (SchemeCode.read (y 0)) := rfl

private theorem fromKitMapParts (f d r i : LaverReflection.T) :
    fromB ((Reify.syntaxKit.map (f := f) (d := d) (r := r) () () () i).val) =
      conj (fromB ((Reify.syntaxKit.func (f := f) (d := d) () () i).val))
        (all (SchemeCode.read (i 0)) (all (SchemeCode.read (LaverReflection.inc i 0))
          (imp (fromB ((Reify.syntaxKit.entry (f := f) (x := i)
            (y := LaverReflection.inc i) () () ()
            (LaverReflection.inc (LaverReflection.inc i))).val))
            (mem (SchemeCode.read (LaverReflection.inc i 0)) (SchemeCode.read (r 0)))))) := rfl

private def mapRead (n f d r : Nat) :=
  conj (newFunction n f d)
    (all n (all (n+1) (imp (entry (n+2) f n (n+1)) (mem (n+1) r))))

private theorem fromKitMap (f d r i : LaverReflection.T) :
    fromB ((Reify.syntaxKit.map (f := f) (d := d) (r := r) () () () i).val) =
      mapRead (SchemeCode.read (i 0)) (SchemeCode.read (f 0)) (SchemeCode.read (d 0)) (SchemeCode.read (r 0)) := by
  rw [fromKitMapParts,fromKitFunctionValue,fromKitEntry]
  rfl

private theorem mapAtRead (n f d r : Nat) :
    fromB (mapAt n f d r) = mapRead n f d r :=
  fromKitMap (N f) (N d) (N r) (N n)

private theorem independentMapping (n e l m : Nat) :
    fromB (firstPart (restPart (chainCore n e l m))) =
      fromB (mapAt (n+2) (n+1) n l) := by
  change fromB (chainMap n e l m) = _
  rw [chainMapReify,fromKitMap,mapAtRead]
  rfl

private theorem independentInitial (n e l m : Nat) :
    fromB (firstPart (restPart (restPart (chainCore n e l m)))) =
      ex (n+2) (ex (n+3) (newStart n e)) := rfl

private theorem independentIteration (n e l m : Nat) :
    fromB (restPart (restPart (restPart (chainCore n e l m)))) =
      iterate n e m (n+6) := rfl

private theorem independentChain (n e l m : Nat) :
    fromB (criticalAt n e l m) = newChain n e l m := by
  rw [independentPieces,independentSuccessor,independentMapping,
    independentInitial,independentIteration]
  rfl

def chain {n : Nat} (e l m : Fin n) :
    Arrow (fromB (B.EmbeddingFormula.critical e l m).body) (fromB (criticalAt n e l m)) := by
  rw [implementationChain,independentChain]
  have small := m.isLt
  exact underEx n (underEx (n+1)
    (both (changeSucc m n (n+2) (by omega) (by omega))
    (both (map (funName n) (domName n) (B.ArithGraph.u₂ l))
    (both (underEx (n+2) (underEx (n+3) (initial n e l))) (changeIterate n e m)))))

def critical : Arrow (ex 6 (ex 7 OpenB.chain)) (fromB (criticalAt 6 5 1 0)) :=
  chain (5 : Fin 6) 1 0

private def elementFormula (e v w : Nat) :
    Reify.Exact (LaverReflection.elementary (N e) (N v) (N w)) :=
  Reify.syntaxKit.elem (e := N e) (v := N v) (w := N w) () () ()

def elementaryAt (n e v w : Nat) := (elementFormula e v w (N n)).val

theorem elementaryCode (n e v w : Nat) :
    (elementaryAt n e v w).code = SchemeCode.read (LaverReflection.elementary (N e) (N v) (N w) (N n) 0) :=
  (elementFormula e v w (N n)).property

def structures := conj (fromB (levelAt 6 1 3))
  (conj (fromB (levelAt 6 2 4)) (conj (fromB (elementaryAt 6 5 3 4)) (fromB (criticalAt 6 5 1 0))))

def structureStep (element : Arrow OpenB.elementary (fromB (elementaryAt 6 5 3 4))) :
    Arrow OpenB.structureData structures :=
  both domainStage (both targetStage (both element critical))

#check criticalCode
#check elementaryCode
#print axioms structureStep
#print axioms critical


/-- The independent range clause recovers the membership which the
implementation records explicitly at the first chain value. -/
private def initialBack {n : Nat} (e l : Fin n) :
    Arrow (conj (fromB (mapAt (n+2) (n+1) n l)) (newStart n e))
      (oldStart n e l) := by
  let p := conj (fromB (mapAt (n+2) (n+1) n l)) (newStart n e)
  have h : Seq [p] p := Seq.top
  have mapping : Seq [p] (mapRead (n+2) (n+1) n l) := by
    rw [← mapAtRead]
    exact h.first
  have belongs : Seq [p] (mem (n+3) l) :=
    mapping.second.spec.spec.mp h.second.second.first
  have z := (Seq.mp.liftTree (zeroAtBack (n+2) (n+4) (by omega))).mp h.second.first
  have o := (Seq.mp.liftTree (ordinalBack (lastName n))).mp h.second.second.second.first
  exact (z.pair (h.second.second.first.pair
    (belongs.pair (o.pair h.second.second.second.second)))).intro.proof

private def initialScopeBack {n : Nat} (e l : Fin n) :
    Arrow (conj (fromB (mapAt (n+2) (n+1) n l))
      (ex (n+2) (ex (n+3) (newStart n e))))
      (ex (n+2) (ex (n+3) (oldStart n e l))) := by
  have small := l.isLt
  have fo := mapFresh (n+2) (n+1) n l (n+2) (by omega) (by omega) (by omega)
  have fa := mapFresh (n+2) (n+1) n l (n+3) (by omega) (by omega) (by omega)
  exact follow (moveIn (n+2) _ _ fo)
    (underEx (n+2) (follow (moveIn (n+3) _ _ fa) (underEx (n+3) (initialBack e l))))

private def changeIterateBack (n e m : Nat) :
    Arrow (iterate n e m (n+6)) (iterate n e m (successName (n+2) (n+3))) :=
  under (n+2) (contraCov (same (mem (n+2) m))
    (underEx (n+3) (underEx (n+4) (underEx (n+5)
      (both (changeSuccBack (n+2) (n+3) (n+6) (by omega) (by omega))
        (same (entries n e)))))))

def chainBack {n : Nat} (e l m : Fin n) :
    Arrow (fromB (criticalAt n e l m)) (fromB (B.EmbeddingFormula.critical e l m).body) := by
  rw [implementationChain,independentChain]
  apply underEx n
  apply underEx (n+1)
  let p := conj (successor m n (n+2))
    (conj (fromB (mapAt (n+2) (n+1) n l))
      (conj (ex (n+2) (ex (n+3) (newStart n e))) (iterate n e m (n+6))))
  have h : Seq [p] p := Seq.top
  have small := m.isLt
  have first := (Seq.mp.liftTree (changeSuccBack m n (n+2) (by omega) (by omega))).mp h.first
  have mapping := (Seq.mp.liftTree (mapBack (funName n) (domName n) (B.ArithGraph.u₂ l))).mp
    h.second.first
  have initial := (Seq.mp.liftTree (initialScopeBack e l)).mp
    (h.second.first.pair h.second.second.first)
  have iterations := (Seq.mp.liftTree (changeIterateBack n e m)).mp h.second.second.second
  exact (first.pair (mapping.pair (initial.pair iterations))).intro.proof

def criticalBack : Arrow (fromB (criticalAt 6 5 1 0)) (ex 6 (ex 7 OpenB.chain)) :=
  chainBack (5 : Fin 6) 1 0

def structureBack (element : Arrow (fromB (elementaryAt 6 5 3 4)) OpenB.elementary) :
    Arrow structures OpenB.structureData :=
  both domainStageBack (both targetStageBack (both element criticalBack))

#print axioms chainBack
#print axioms criticalBack

end LTF.EXPORT.SchemeBody
