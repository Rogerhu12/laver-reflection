import LTF.DESCENT.Invariant
import LTF.DESCENT.OneRow

/-! All four remaining ZF outputs start with a universal binder,
including the result of closing a nonstandard scheme matrix. -/
namespace LTF.DESCENT.Scan
open LTF.A.Model LTF.B LTF.B.HeadCheck
open LTF.B.Raw.ZACode (allA sepA replA closeA bindStep fixed scheme)
variable {M : Type} [Ops M] [IsPA M] {a b : Raw.A} {x y z c : M}

def universal (q : M) : Prop := ∃ tail, q = pair (num 4) tail

omit [IsPA M] in
theorem universalDef : Definable (universal (M := M)) := by
  unfold universal pair S
  definable

omit [IsPA M] in
theorem allHead (h : Runs (allA a b) x y) : universal y := by
  obtain ⟨i,t,hi,_,e⟩ := runPair h
  exact ⟨t,e.trans (congrArg (fun j => pair j t) (runLit hi))⟩

theorem closeHead (h : Runs closeA x y) (hx : universal x) : universal y := by
  apply invariant universalDef (a := .id) (b := Raw.span) (f := bindStep) h
  · intro z hz
    rw [runId hz]
    exact hx
  intro i z w hz hw
  unfold bindStep at hw
  obtain ⟨_,_,_,_,⟨_,u⟩|⟨_,v⟩⟩ := runIf hw
  · exact allHead u
  · have e : w = z := tlOf (a := Raw.A.id.tl) (p := i)
      (fun _ eq => sndOf eq) v
    rw [e]
    exact hz

theorem schemeHead (k : Nat) (body : Raw.A)
    (head : ∀ u v : M, Runs body u v → universal v)
    (h : Runs (scheme k body) (pair z c) (num 1)) : universal c := by
  let key := Raw.A.tag k [Raw.ZACode.matrix]
  let out := closeA.comp (body.comp Raw.ZACode.matrix)
  have test := runBoth (a := Raw.wf.comp Raw.ZACode.matrix)
    (b := Raw.TapeAux.eqT Raw.A.id (key.pair out)) h
  obtain ⟨_,hi,hout⟩ := runEq test.2
  rw [runId hi] at hout
  obtain ⟨_,v,_,hv,e⟩ := runPair hout
  obtain ⟨r,hr,close⟩ := runComp hv
  obtain ⟨_,_,hb⟩ := runComp hr
  rw [(pair_inj e).2]
  exact closeHead close (head _ _ hb)

theorem sepHead (h : Runs (scheme 7 sepA) (pair z c) (num 1)) : universal c :=
  schemeHead 7 sepA (fun _ _ g => allHead g) h

theorem replHead (h : Runs (scheme 8 replA) (pair z c) (num 1)) : universal c :=
  schemeHead 8 replA (fun _ _ g => allHead g) h

theorem literalHead (a : ZAx) {i : Nat} {p : Fm} (shape : a.form = .all i p)
    (h : Runs (fixed a) (pair z c) (num 1)) : universal c := by
  obtain ⟨w,hi,hp⟩ := runEq (a := Raw.A.id) (b := .lit (B.cons a.code a.form.code)) h
  have e := (runId hi).symm.trans (runLit hp)
  rw [numCons] at e
  rw [(pair_inj e).2,shape,Fm.code]
  exact ⟨_,numCons _ _⟩

def remaining : Raw.A :=
  Raw.ZACode.eitherA (fixed .union) (Raw.ZACode.eitherA (fixed .power)
    (Raw.ZACode.eitherA (scheme 7 sepA) (scheme 8 replA)))

theorem head (h : Runs remaining (pair z c) (num 1)) : universal c := by
  unfold remaining at h
  rcases runEither h with hu|h
  · exact literalHead .union rfl hu
  rcases runEither h with hp|h
  · exact literalHead .power rfl hp
  rcases runEither h with hs|hr
  · exact sepHead hs
  · exact replHead hr

end LTF.DESCENT.Scan
