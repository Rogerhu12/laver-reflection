import LTF.B.FromTape.BinaryCore
import LTF.B.FromTape.GraphEval
import LTF.B.FromTape.InductiveGuard
import LTF.B.FromTape.NaturalCode

/-! Compile a fixed Hilbert proof at slots 0, 1 and 2. Each subsequent
substitution is a checked generalization and specialization on the
whole implication, including both hypotheses about the inputs.
The final step restores the original internal binder names. -/
namespace LTF.B.FromTape.Witness.Walk.Binary
open LTF.A.Model
open LTF.C.Hilbert (Formula Tree toB fromB roundtrip)
open Source (impS andS)
open LTF.B.FromTape.Syntax (Formed)
open Change (strong diff)
open InductiveGuard (wStrong strongChange strongAt)
open Fresh (Shift)
open Natural (localized)
open GraphTemplate (Represents atLow)
variable {M : Type} [Ops M]

def Compared (src : M → M → M → M → M) (dst : B.ArithGraph.Ternary) :=
  ∀ old z x y b c d, lt (src (S old) (S (S old)) old (S (S (S old)))) z →
    lt (Slots.code dst) z → lt (num 7) z → lt z x → lt x y →
    Shift (num 2) z (Slots.code dst) b → Shift (num 0) x b c → Shift (num 1) y c d →
    Output (andS (localized x) (localized y)) z (src x y z (S (S (S old)))) (placed dst x y z)

def inputs := Formula.conj (fromB (B.X.natFm 0)) (fromB (B.X.natFm 1))

private def Clauses (x y z a b : M) :=
  MatrixEnv.Bi (andS (strong x) (strong y)) a b ∧ Under (andS (strong x) (strong y)) a (strong z)

variable [IsPA M]

private theorem impCode (p q : Formula) :
    (num (toB (.imp p q)).code : M) = impS (num (toB p).code) (num (toB q).code) := by
  rw [← GraphTemplate.renderNum,← GraphTemplate.renderNum (toB p),← GraphTemplate.renderNum (toB q)] <;> rfl

private theorem guardCode (i : Nat) : (num (B.X.natFm i).code : M) = strong (num i) := by
  rw [← GraphTemplate.renderNum] <;> rfl

private theorem conjCode (p q : Formula) :
    (num (toB (Formula.conj p q)).code : M) = andS (num (toB p).code) (num (toB q).code) := by
  rw [← GraphTemplate.renderNum,← GraphTemplate.renderNum (toB p),← GraphTemplate.renderNum (toB q)] <;> rfl

private theorem inputsCode :
    (num (toB inputs).code : M) = andS (strong (num 0)) (strong (num 1)) := by
  unfold inputs
  rw [conjCode,roundtrip,roundtrip,guardCode,guardCode]

private theorem readTree {p q : Fm}
    (t : Tree (.imp inputs (.imp (fromB p) (fromB q)))) :
    Under (andS (strong (num 0 : M)) (strong (num 1))) (num p.code) (num q.code) := by
  have h := Natural.fromTree (M := M) t
  rw [inputsCode,impCode,roundtrip,roundtrip] at h
  exact h

private theorem initial {p q : Fm}
    (up : Tree (.imp inputs (.imp (fromB p) (fromB q))))
    (down : Tree (.imp inputs (.imp (fromB q) (fromB p))))
    (nat : Tree (.imp inputs (.imp (fromB p) (fromB (B.X.natFm 2))))) :
    Clauses (num 0 : M) (num 1) (num 2) (num p.code) (num q.code) := by
  have h := readTree (M := M) nat
  rw [guardCode] at h
  exact ⟨⟨readTree up,readTree down⟩,h⟩

variable {i t a b c d x y z u v w : M}

private theorem transport (h : Implies a b) (p : ChangeNames i t a c) (q : ChangeNames i t b d)
    (wc : Formed c) (wd : Formed d) : Implies c d := by
  have old := Syntax.imp h.1 h.2.1
  have result := Syntax.imp wc wd
  have s := (p.imp q).rename.specialize old result
  exact ⟨wc,wd,Prov.mp s.2.2 (Prov.gen i h.2.2 old) result⟩

private theorem moveClauses {j : Nat} (hj : j < 3) (ht : lt (num 7) t)
    (hx : Source.Change (num j) t x u) (hy : Source.Change (num j) t y v)
    (hz : Source.Change (num j) t z w) (ha : ChangeNames (num j) t a c)
    (hb : Shift (num j) t b d) (wc : Formed c) (h : Clauses x y z a b) :
    Clauses u v w c d := by
  have g := (strongChange hj ht hx).conj (strongChange hj ht hy)
  have f := Syntax.conj (wStrong u) (wStrong v)
  have e := hb.changeNames
  have wd := hb.view.2.2.1
  exact ⟨⟨transport h.1.1 g (ha.imp e) f (Syntax.imp wc wd),
      transport h.1.2 g (e.imp ha) f (Syntax.imp wd wc)⟩,
    transport h.2 g (ha.imp (strongChange hj ht hz)) f (Syntax.imp wc (wStrong w))⟩

private theorem stay {j k : Nat} (t : M) (h : j ≠ k) :
    Source.Change (num k) t (num j) (num j) := .inr ⟨fun e => h (num_inj.mp e),rfl⟩

private theorem outsideSeven (h : lt (num 7) t) : Slots.Outside t :=
  ⟨diff (lt_trans (num_lt.mpr (by decide : 0 < 7)) h),
    diff (lt_trans (num_lt.mpr (by decide : 1 < 7)) h),
    diff (lt_trans (num_lt.mpr (by decide : 2 < 7)) h)⟩

private theorem lowForm (p : Fm) (x y z : M) : Formed (atLow p x y z) :=
  GraphTemplate.formed _ p

private theorem instantiate {src : M → M → M → M → M} {p : Fm} {dst : B.ArithGraph.Ternary}
    (rep : Represents src p)
    (trees : Clauses (num 0 : M) (num 1) (num 2) (num p.code) (Slots.code dst)) :
    Compared src dst := by
  intro old z x y b c d hs _ hz zx xy sb sc sd
  have hx := lt_trans hz zx
  have hy := lt_trans hx xy
  have oz := outsideSeven hz
  have ox := outsideSeven hx
  have oy := outsideSeven hy
  obtain ⟨p₁,p₂,p₃,srcPair⟩ := rep.place hs hz zx xy
  have a := moveClauses (by decide : 2 < 3) hz
    (stay z (by decide : 0 ≠ 2)) (stay z (by decide : 1 ≠ 2)) (.inl ⟨rfl,rfl⟩)
    p₁ sb (lowForm p _ _ z) trees
  have e := moveClauses (by decide : 0 < 3) hx
    (.inl ⟨rfl,rfl⟩) (stay x (by decide : 1 ≠ 0)) (.inr ⟨oz.1.symm,rfl⟩)
    p₂ sc (lowForm p x _ z) a
  have h := moveClauses (by decide : 1 < 3) hy
    (.inr ⟨ox.2.1.symm,rfl⟩) (.inl ⟨rfl,rfl⟩) (.inr ⟨oz.2.1.symm,rfl⟩)
    p₃ sd (lowForm p x y z) e
  have gs := (strongAt hx).conj (strongAt hy)
  have dstPair := Slots.three ox oy oz sb sc sd
  exact ⟨⟨gs.2.trans (h.1.1.trim srcPair.2 dstPair.1),gs.2.trans (h.1.2.trim dstPair.2 srcPair.1)⟩,
    gs.2.trans (h.2.trim srcPair.2 (strongAt hz).1)⟩

theorem compareFromTrees {src : M → M → M → M → M} {p : Fm} (dst : B.ArithGraph.Ternary)
    (rep : Represents src p)
    (up : Tree (.imp inputs (.imp (fromB p) (fromB (dst (j := 3) 0 1 2).body))))
    (down : Tree (.imp inputs (.imp (fromB (dst (j := 3) 0 1 2).body) (fromB p))))
    (nat : Tree (.imp inputs (.imp (fromB p) (fromB (B.X.natFm 2))))) :
    Compared src dst :=
  instantiate (dst := dst) rep (initial up down nat)

#check compareFromTrees
#print axioms compareFromTrees
end LTF.B.FromTape.Witness.Walk.Binary
