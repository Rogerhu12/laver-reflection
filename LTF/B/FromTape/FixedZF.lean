import LTF.B.FromTape.Replay
import LTF.B.FromTape.ScanNumeral
import LTF.B.FromTape.ZFAx
import LTF.C.Alpha
import LTF.Integration.FixedTape

/-! Fixed ZF transfers. Empty and foundation require renaming.
Infinity also changes the order of the two conjuncts in both inner
existentials. The trees below are compiled to checked literal tapes. -/
namespace LTF.B.FromTape.FixedZF
open LTF.A.Model
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula

def emptyForm := ex 0 (all 1 (neg (mem 1 0)))
def regularForm := all 0 (imp (neg (all 1 (neg (mem 1 0)))) (ex 1 (memberMin 0)))

def infiniteForm := ex 0 (conj
  (ex 1 (conj (mem 1 0) (all 2 (neg (mem 2 1)))))
  (all 1 (imp (mem 1 0) (ex 2 (conj (mem 2 0)
    (all 3 (iff (mem 3 2) (imp (neg (mem 3 1)) (eq 3 1)))))))))

private def emptyProof : Tree emptyForm :=
  Tree.mp (Alpha.sound 8 (ex 0 (all 7 (neg (mem 7 0)))) emptyForm (by decide)) (.leaf .empty)

private def regularProof : Tree regularForm :=
  Tree.mp (Alpha.sound 16 regular regularForm (by decide)) (.leaf .foundation)

private def exchange {Γ : List Formula} {x : Nat} {a b : Formula}
    (h : Seq Γ (ex x (conj a b))) (fr : Fresh x Γ) : Seq Γ (ex x (conj b a)) := by
  have w : Seq (conj a b :: Γ) (conj a b) := Seq.top
  exact h.obtainEx (Seq.witness x (w.second.pair w.first)) fr
    (by simp [ex,occurs])

private def seed := all 7 (neg (mem 7 4))
private def inside := conj (ex 4 (conj seed (mem 4 6)))
  (all 4 (imp (mem 4 6) (ex 5 (conj (Formula.succAt 4 5) (mem 5 6)))))
private def swapped := conj (ex 4 (conj (mem 4 6) seed))
  (all 4 (imp (mem 4 6) (ex 5 (conj (mem 5 6) (Formula.succAt 4 5)))))

private theorem fresh4 : Fresh 4 [inside] := by
  intro p hp
  rw [List.mem_singleton.mp hp]
  decide

private theorem fresh5 : Fresh 5 [mem 4 6,inside] := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · decide
  · rw [List.mem_singleton.mp hp]
    decide

private def rearrange : Tree (ex 6 swapped) := by
  have inf : Seq [] (ex 6 inside) := Seq.ax .infinity
  have old : Seq [inside] inside := Seq.top
  have a := exchange old.first fresh4
  have step : Seq [mem 4 6,inside] (ex 5 (conj (Formula.succAt 4 5) (mem 5 6))) :=
    old.second.spec.weak.mp Seq.top
  have b := Seq.gen 4 (exchange step fresh5).intro fresh4
  have out : Seq [inside] (ex 6 swapped) := Seq.witness 6 (a.pair b)
  exact (inf.obtainEx out (by simp [Fresh]) (by decide)).proof

def infinityProof : Tree infiniteForm :=
  Tree.mp (Alpha.sound 32 (ex 6 swapped) infiniteForm (by decide)) rearrange

variable {M : Type} [Ops M] [IsPA M] {p q : M}

theorem insert {a : Formula} (tree : Tree a) (hp : Scan.Valid p) :
    Adds p (ZFAx.structural (toB a)) := by
  rw [ZFAx.structural_num]
  exact Scan.appendNum hp (lift_check embedding (LTF.C.Hilbert.compile tree).property)

private theorem codeNum (k : Nat) :
    (Source.closedCode (LaverReflection.N k) : M) = num k := rfl

private theorem codeInc (x : LaverReflection.T) :
    (Source.closedCode (LaverReflection.inc x) : M) = S (Source.closedCode x) := rfl

private theorem codeCons (x y : LaverReflection.T) :
    (Source.closedCode (LaverReflection.cons x y) : M) =
      pair (Source.closedCode x) (Source.closedCode y) := rfl

private theorem codeList (xs : List LaverReflection.T) :
    (Source.closedCode (xs.foldr LaverReflection.cons (LaverReflection.N 0)) : M) =
      (xs.map (Source.closedCode (M := M))).foldr pair (num 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.map_cons, codeCons, ih]

private theorem codeTag (k : Nat) (xs : List LaverReflection.T) :
    (Source.closedCode (LaverReflection.tag k xs) : M) =
      H.pack k (xs.map (Source.closedCode (M := M))) := by
  change pair (num k) (Source.closedCode
    (xs.foldr LaverReflection.cons (LaverReflection.N 0))) = _
  exact congrArg (pair (num k)) (codeList xs)

/-- Preserve each syntax tag while comparing the source infinity entry
with the compiled Hilbert formula. This avoids expanding its whole
arithmetic pairing term during elaboration. -/
private theorem infinityCode :
    (Source.closedCode
      ((LaverReflection.fixedZF[5]'(by decide)) (LaverReflection.N 0)) : M) =
      ZFAx.structural (toB infiniteForm) := by
  change Source.closedCode
    (LaverReflection.exZ LaverReflection.inductiveSet (LaverReflection.N 0)) =
      ZFAx.structural (toB infiniteForm)
  simp only [LaverReflection.exZ, LaverReflection.inductiveSet,
    LaverReflection.inSet, LaverReflection.onSet, LaverReflection.emptyZ,
    LaverReflection.succZ, LaverReflection.allZ, LaverReflection.notZ,
    LaverReflection.joinZ, LaverReflection.memZ, LaverReflection.eqZ,
    LaverReflection.exS, LaverReflection.allS, LaverReflection.andS,
    LaverReflection.iffS, LaverReflection.orS, LaverReflection.negS,
    LaverReflection.impS, LaverReflection.member, LaverReflection.equal,
    codeTag, List.map_cons, List.map_nil, codeNum, codeInc,
    infiniteForm, Formula.ex, Formula.conj, Formula.iff, toB, ZFAx.structural] <;> rfl

/-- The seven cases are discharged with no parameter for ZF. -/
theorem fixed (h : Source.Fixed q) (hw : Scan.WF q) (hp : Scan.Valid p) : Adds p q := by
  rcases ZFAx.splitFixed h with ⟨o,ho⟩ | rest
  · exact Scan.ax hp hw ho
  rcases rest with rfl | rfl | rfl
  · exact insert emptyProof hp
  · rw [infinityCode]
    exact insert infinityProof hp
  · exact insert regularProof hp

end LTF.B.FromTape.FixedZF
