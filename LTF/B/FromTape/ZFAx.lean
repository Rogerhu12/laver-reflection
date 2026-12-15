import LTF.B.FromTape.Scan
import LTF.B.FromTape.Logical

/-! Actual origin checks for fixed ZF axioms in arbitrary PA models.
The four matching independent templates are compared structurally, avoiding
evaluation of the natural-number codes of whole formulas. -/
namespace LTF.B.FromTape.ZFAx
open LTF.A.Model
open LTF.B.HeadCheck
open Scan
open LaverReflection (fixedZF N)

variable {M : Type} [Ops M]

private def nameVal : Nat → M
  | 0 => num 0
  | i+1 => S (nameVal i)

def structural : Fm → M
  | .eq a b => H.pack 0 [nameVal a, nameVal b]
  | .mem a b => H.pack 1 [nameVal a, nameVal b]
  | .neg a => H.pack 2 [structural a]
  | .imp a b => H.pack 3 [structural a, structural b]
  | .all x a => H.pack 4 [nameVal x, structural a]

variable [IsPA M]

private theorem name_num (i : Nat) : (nameVal i : M) = num i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [nameVal,ih,numeral]

theorem structural_num (p : Fm) : (structural p : M) = num p.code := by
  induction p <;> simp only [structural, H.pack, List.foldr_cons, List.foldr_nil,
    name_num, Fm.code, B.node, encList, id_eq, numCons, *]

theorem ofRaw {z q : M} (h : Runs Raw.zf (pair z q) (num 1)) :
    Ax (one 7 z) q := by
  have hp := idRun (pair (one 7 z) q)
  have hz := hdRun (tlRun (hdRun hp))
  unfold Ax Raw.ax
  apply Logical.right
  apply Logical.left
  exact Logical.both (Logical.same (hdRun hp) (Logical.one 7 hz))
    (compRun (pairRun hz (tlRun hp)) h)

private theorem fixedRun (z : ZAx) :
    Runs (Raw.ZACode.fixed z) (pair (num z.code) (structural z.form : M)) (num 1) := by
  have h := litRun (cons z.code z.form.code) (pair (num z.code) (structural z.form : M))
  rw [numCons,← structural_num] at h
  exact eqRun (idRun _) h

def Fixed (z : ZAx) : Prop :=
  z = .ext ∨ z = .empty ∨ z = .pair ∨ z = .union ∨ z = .power ∨
    z = .infinity ∨ z = .foundation

theorem fixed {z : ZAx} (h : Fixed z) :
    Ax (one 7 (num z.code)) (structural z.form : M) := by
  apply ofRaw
  unfold Raw.zf
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact eitherLeft (fixedRun .ext)
  · exact eitherRight (eitherLeft (fixedRun .empty))
  · exact eitherRight (eitherRight (eitherLeft (fixedRun .pair)))
  · exact eitherRight (eitherRight (eitherRight (eitherLeft (fixedRun .union))))
  · exact eitherRight (eitherRight (eitherRight (eitherRight (eitherLeft (fixedRun .power)))))
  · exact eitherRight (eitherRight (eitherRight (eitherRight (eitherRight (eitherLeft (fixedRun .infinity))))))
  · exact eitherRight (eitherRight (eitherRight (eitherRight (eitherRight (eitherRight (eitherLeft (fixedRun .foundation)))))))

/-- The source uses consecutive names starting at 0. Only these four
entries coincide literally with their implementation templates. -/
theorem extAx {n : Nat} (ρ : Fin n → M) :
    Ax (one 7 (num ZAx.ext.code)) (val ρ ((fixedZF[0]'(by decide)) (N 0) n)) := by
  change Ax _ (structural ZAx.ext.form)
  exact fixed (z := .ext) (by simp [Fixed])

theorem pairAx {n : Nat} (ρ : Fin n → M) :
    Ax (one 7 (num ZAx.pair.code)) (val ρ ((fixedZF[2]'(by decide)) (N 0) n)) := by
  change Ax _ (structural ZAx.pair.form)
  exact fixed (z := .pair) (by simp [Fixed])

theorem unionAx {n : Nat} (ρ : Fin n → M) :
    Ax (one 7 (num ZAx.union.code)) (val ρ ((fixedZF[3]'(by decide)) (N 0) n)) := by
  change Ax _ (structural ZAx.union.form)
  exact fixed (z := .union) (by simp [Fixed])

theorem powerAx {n : Nat} (ρ : Fin n → M) :
    Ax (one 7 (num ZAx.power.code)) (val ρ ((fixedZF[4]'(by decide)) (N 0) n)) := by
  change Ax _ (structural ZAx.power.form)
  exact fixed (z := .power) (by simp [Fixed])

/-- Source entries whose binder choices or conjunction order require
additional Hilbert derivations. -/
def Rest (q : M) : Prop :=
  q = Source.closedCode ((fixedZF[1]'(by decide)) (N 0)) ∨
  q = Source.closedCode ((fixedZF[5]'(by decide)) (N 0)) ∨
  q = Source.closedCode ((fixedZF[6]'(by decide)) (N 0))

theorem splitFixed {q : M} (h : Source.Fixed q) :
    (∃ o, Ax o q) ∨ Rest q := by
  obtain ⟨a,ha,rfl⟩ := h
  simp only [fixedZF,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨_,extAx (M := M) Fin.elim0⟩
  · exact .inr (.inl rfl)
  · exact .inl ⟨_,pairAx (M := M) Fin.elim0⟩
  · exact .inl ⟨_,unionAx (M := M) Fin.elim0⟩
  · exact .inl ⟨_,powerAx (M := M) Fin.elim0⟩
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))


section Matrices
open Raw.ZACode
open Source (equal member negS impS allS exS andS iffS)
variable {a b body : Raw.A} {p h x y q z : M}

omit [IsPA M] in
private theorem eqCode (ha : Runs a p x) (hb : Runs b p y) :
    Runs (eqA a b) p (equal x y) := Logical.two 0 ha hb

omit [IsPA M] in
private theorem memCode (ha : Runs a p x) (hb : Runs b p y) :
    Runs (memA a b) p (member x y) := Logical.two 1 ha hb

omit [IsPA M] in
private theorem negCode (ha : Runs a p x) :
    Runs (negA a) p (negS x) := Logical.one 2 ha

omit [IsPA M] in
private theorem impCode (ha : Runs a p x) (hb : Runs b p y) :
    Runs (impA a b) p (impS x y) := Logical.two 3 ha hb

omit [IsPA M] in
private theorem allCode (ha : Runs a p x) (hb : Runs b p y) :
    Runs (allA a b) p (allS x y) := Logical.two 4 ha hb

omit [IsPA M] in
private theorem exCode (ha : Runs a p x) (hb : Runs b p y) :
    Runs (exA a b) p (exS x y) := negCode (allCode ha (negCode hb))

omit [IsPA M] in
private theorem andCode (ha : Runs a p x) (hb : Runs b p y) :
    Runs (andA a b) p (andS x y) := negCode (impCode ha (negCode hb))

omit [IsPA M] in
private theorem iffCode (ha : Runs a p x) (hb : Runs b p y) :
    Runs (iffA a b) p (iffS x y) := andCode (impCode ha hb) (impCode hb ha)

omit [IsPA M] in
theorem sepBody (hs : Runs Raw.span p h) :
    Runs sepA p (Source.separation h p) := by
  have d := addRun hs (litRun 2 p)
  have r := addRun d (litRun 1 p)
  have i := litRun 0 p
  exact allCode d (exCode r (allCode i
    (iffCode (memCode i r) (andCode (memCode i d) (idRun p)))))

theorem replBody (hs : Runs Raw.span p h) :
    Runs replA p (Source.replacement h p) := by
  have d := addRun hs (litRun 2 p)
  have r := addRun d (litRun 1 p)
  have t := addRun hs (litRun 4 p)
  have e : add h (num 4) = S (S (add h (num 2))) := by
    rw [numeral 3,numeral 2,add_succ,add_succ]
  rw [e] at t
  have i := litRun 0 p
  have j := litRun 1 p
  have unique := exCode j (andCode (idRun p) (exCode t
    (andCode (eqCode t j) (allCode j (impCode (idRun p) (eqCode j t))))))
  have image := iffCode (memCode j r)
    (exCode i (andCode (memCode i d) (idRun p)))
  exact allCode d (impCode (allCode i (impCode (memCode i d) unique))
    (exCode r (allCode j image)))

omit [IsPA M] in
private theorem matrixCheck (k : Nat) (hw : Scan.WF p) (hb : Runs body p z)
    (hc : Runs closeA z q) : Runs (scheme k body) (pair (H.pack k [p]) q) (num 1) := by
  have arg := idRun (pair (H.pack k [p]) q)
  have mat := hdRun (tlRun (hdRun arg))
  exact bothRun (compRun mat hw) (eqRun arg
    (pairRun (Logical.one k mat) (compRun (compRun mat hb) hc)))

private theorem matrixAx (hc : Runs (eitherA (scheme 7 sepA) (scheme 8 replA))
    (pair z q) (num 1)) : Ax (one 7 z) q := by
  apply ofRaw
  unfold Raw.zf
  exact eitherRight (eitherRight (eitherRight (eitherRight
    (eitherRight (eitherRight (eitherRight hc))))))

/-- These are exact implementation-side requirements. The independent
closure is a different relation and is not used as evidence for closeA. -/
theorem sep (hw : Scan.WF p) (hs : Runs Raw.span p h)
    (hc : Runs closeA (Source.separation h p) q) : Ax (one 7 (H.pack 7 [p])) q :=
  matrixAx (eitherLeft (matrixCheck 7 hw (sepBody hs) hc))

theorem repl (hw : Scan.WF p) (hs : Runs Raw.span p h)
    (hc : Runs closeA (Source.replacement h p) q) : Ax (one 7 (H.pack 8 [p])) q :=
  matrixAx (eitherRight (matrixCheck 8 hw (replBody hs) hc))

/-- For any matrix recognized by the implementation, both exact generated
axioms exist. No identification with a source closure is assumed. -/
theorem generated (hw : Scan.WF p) : ∃ h u v, Runs Raw.span p h ∧
    Runs closeA (Source.separation h p) u ∧ Runs closeA (Source.replacement h p) v ∧
    Ax (one 7 (H.pack 7 [p])) u ∧ Ax (one 7 (H.pack 8 [p])) v := by
  obtain ⟨h,hs⟩ := total Raw.span p
  obtain ⟨u,hu⟩ := total closeA (Source.separation h p)
  obtain ⟨v,hv⟩ := total closeA (Source.replacement h p)
  exact ⟨h,u,v,hs,hu,hv,sep hw hs hu,repl hw hs hv⟩

end Matrices

end LTF.B.FromTape.ZFAx

