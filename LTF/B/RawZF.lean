import LTF.B.TreeOps
import LTF.B.Wire

/-!
# Arithmetic verification of ZF certificates

A fixed axiom is tested against the whole pair of source and conclusion.
For a scheme certificate, only the proposed matrix is extracted. The matrix
has to be well formed. We then regenerate the source and every binder of
the conclusion and compare both codes. This also rejects unused fields.
-/
namespace LTF.B.Raw

namespace ZACode

def memA (x y : A) := A.tag 1 [x,y]
def eqA (x y : A) := A.tag 0 [x,y]
def negA (a : A) := A.tag 2 [a]
def impA (a b : A) := A.tag 3 [a,b]
def allA (x a : A) := A.tag 4 [x,a]
def exA (x a : A) := negA (allA x (negA a))
def andA (a b : A) := negA (impA a (negA b))
def iffA (a b : A) := andA (impA a b) (impA b a)

/-- The two extra set names are fresh for the matrix p. -/
def sepA : A :=
  let d := span.add (.lit 2)
  let r := d.add (.lit 1)
  allA d (exA r (allA (.lit 0)
    (iffA (memA (.lit 0) r) (andA (memA (.lit 0) d) A.id))))

def uniqA : A :=
  let t := span.add (.lit 4)
  exA (.lit 1) (andA A.id (exA t
    (andA (eqA t (.lit 1)) (allA (.lit 1) (impA A.id (eqA (.lit 1) t))))))

def replA : A :=
  let d := span.add (.lit 2)
  let r := d.add (.lit 1)
  allA d (impA (allA (.lit 0) (impA (memA (.lit 0) d) uniqA))
    (exA r (allA (.lit 1)
      (iffA (memA (.lit 1) r) (exA (.lit 0) (andA (memA (.lit 0) d) A.id))))))

theorem sepA_code (p : Fm) : sepA.run p.code = (ZFHelpers.separation p).code := by
  simp [sepA, allA, exA, iffA, andA, impA, negA, memA, span_code,
    ZFHelpers.separation, ZFHelpers.exF, ZFHelpers.iffF, ZFHelpers.andF, Fm.code]

theorem replA_code (p : Fm) : replA.run p.code = (ZFHelpers.replacement p).code := by
  simp [replA, uniqA, allA, exA, iffA, andA, impA, negA, memA, eqA, span_code,
    ZFHelpers.replacement, ZFHelpers.uniqueOutput, ZFHelpers.exF, ZFHelpers.iffF,
    ZFHelpers.andF, Fm.code]

/-- The argument to a recursion step consists of the original formula,
the current variable number and the closure obtained so far. -/
def bindStep : A :=
  let p := A.id.hd
  let i := A.id.tl.hd
  let r := A.id.tl.tl
  (free.comp (i.pair p)).ite (.lit 1) (allA i r) r

def closeA : A := A.prim A.id span bindStep

theorem bindStep_code (p a : Fm) (i : Nat) :
    bindStep.run (cons p.code (cons i a.code)) =
      (if p.free i then Fm.all i a else a).code := by
  cases h : p.free i <;> simp [bindStep, allA, free_code, h, Fm.code]

theorem bindA_code (p : Fm) (n : Nat) :
    recN bindStep p.code p.code n = (ZFHelpers.bindBelow p n).code := by
  induction n with
  | zero => rfl
  | succ i ih => rw [recN_succ, ih, bindStep_code, ZFHelpers.bindBelow]

theorem closeA_code (p : Fm) : closeA.run p.code = (ZFHelpers.close p).code := by
  simp [closeA, span_code, bindA_code, ZFHelpers.close]

def eitherA (a b : A) : A := a.ite (.lit 1) (.lit 1) b

theorem eitherA_iff (a b : A) (n : Nat) :
    (eitherA a b).run n = 1 ↔ a.run n = 1 ∨ b.run n = 1 := by
  by_cases h : a.run n = 1 <;> simp [eitherA, h]

def fixed (z : ZAx) : A :=
  A.id.ite (.lit (cons z.code z.form.code)) (.lit 1) (.lit 0)

theorem fixed_iff (z : ZAx) (o q : Nat) :
    (fixed z).run (cons o q) = 1 ↔ o = z.code ∧ q = z.form.code := by
  simp [fixed]

def matrix : A := A.id.hd.tl.hd

def scheme (tag : Nat) (body : A) : A :=
  let source := A.tag tag [matrix]
  let result := closeA.comp (body.comp matrix)
  (wf.comp matrix).ite (.lit 1)
    (A.id.ite (source.pair result) (.lit 1) (.lit 0)) (.lit 0)

theorem scheme_iff (tag : Nat) (body : A) (o q : Nat) :
    (scheme tag body).run (cons o q) = 1 ↔
      ∃ p : Fm, o = node tag [p.code] ∧ q = closeA.run (body.run p.code) := by
  have h : (scheme tag body).run (cons o q) = 1 ↔
      wf.run (hd (tl o)) = 1 ∧ o = node tag [hd (tl o)] ∧
        q = closeA.run (body.run (hd (tl o))) := by
    by_cases hw : wf.run (hd (tl o)) = 1 <;> simp [scheme, matrix, hw]
  rw [h, wf_iff]
  constructor
  · rintro ⟨⟨p, hp⟩, ho, hq⟩
    rw [hp] at ho hq
    exact ⟨p, ho, hq⟩
  · rintro ⟨p, rfl, rfl⟩
    have he : hd (tl (node tag [p.code])) = p.code := by simp [node, encList]
    rw [he]
    exact ⟨⟨p,rfl⟩, rfl, rfl⟩

theorem sep_iff (o q : Nat) : (scheme 7 sepA).run (cons o q) = 1 ↔
    ∃ p : Fm, o = (ZAx.sep p).code ∧ q = (ZAx.sep p).form.code := by
  simp only [scheme_iff, sepA_code, closeA_code, ZAx.code, ZAx.form]

theorem repl_iff (o q : Nat) : (scheme 8 replA).run (cons o q) = 1 ↔
    ∃ p : Fm, o = (ZAx.repl p).code ∧ q = (ZAx.repl p).form.code := by
  simp only [scheme_iff, replA_code, closeA_code, ZAx.code, ZAx.form]

/-- Alternation of the two variable names uses exactly two numeral codes. -/
def packA (v : Nat) (a b : A) : A :=
  negA (allA (.lit v) (impA a (negA b)))

def nextPair : A :=
  A.pair (packA 1 A.id.tl (.lit (succAt 1 0).code))
    (packA 0 A.id.hd (.lit (succAt 0 1).code))

def pairAt (k : Nat) := cons (nm k 0).code (nm k 1).code

theorem nextPair_run (k : Nat) : nextPair.run (pairAt k) = pairAt (k+1) := by
  simp [nextPair, pairAt, packA, allA, impA, negA, nm, pack, Fm.code]

private theorem orbit (f s : Nat → Nat) (hf : ∀ k, f (s k) = s (k+1)) (k : Nat) :
    iterN f (s 0) k = s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterN, ih, hf]

theorem iteratePair_run (k : Nat) :
    iterN nextPair.run (pairAt 0) k = pairAt k :=
  orbit nextPair.run pairAt nextPair_run k

end ZACode

open ZACode

def zf : A :=
  eitherA (fixed .ext)
    (eitherA (fixed .empty)
    (eitherA (fixed .pair)
    (eitherA (fixed .union)
    (eitherA (fixed .power)
    (eitherA (fixed .infinity)
    (eitherA (fixed .foundation)
    (eitherA (scheme 7 sepA) (scheme 8 replA))))))))

theorem zf_iff (o q : Nat) : zf.run (cons o q) = 1 ↔
    ∃ z : ZAx, o = z.code ∧ q = z.form.code := by
  simp only [zf, eitherA_iff, fixed_iff, sep_iff, repl_iff]
  constructor
  · rintro (h|h|h|h|h|h|h|⟨p,h⟩|⟨p,h⟩)
    · exact ⟨.ext,h⟩
    · exact ⟨.empty,h⟩
    · exact ⟨.pair,h⟩
    · exact ⟨.union,h⟩
    · exact ⟨.power,h⟩
    · exact ⟨.infinity,h⟩
    · exact ⟨.foundation,h⟩
    · exact ⟨.sep p,h⟩
    · exact ⟨.repl p,h⟩
  · rintro ⟨z,h⟩
    cases z with
    | ext => exact .inl h
    | empty => exact .inr (.inl h)
    | pair => exact .inr (.inr (.inl h))
    | union => exact .inr (.inr (.inr (.inl h)))
    | power => exact .inr (.inr (.inr (.inr (.inl h))))
    | infinity => exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    | foundation => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    | sep p => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨p,h⟩)))))))
    | repl p => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨p,h⟩)))))))

def instanceCode (e : Unary) : A :=
  packA 0 ((A.iter nextPair (.lit (pairAt 0)) A.id).hd) (.lit e.body.code)

theorem instanceCode_run (e : Unary) (k : Nat) :
    (instanceCode e).run k = (instanceAt e k).code := by
  simp [instanceCode, packA, allA, negA, impA, iteratePair_run, instanceAt, pack, Fm.code]
  <;> simp [pairAt]

end LTF.B.Raw
