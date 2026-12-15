import LTF.DESCENT.TrialSupport
import LTF.DESCENT.TrialPrograms
import LTF.DESCENT.TrialOpen

/-! Semantic output for the first quotient. The transfer hypothesis
is invoked only at well-formed codes. In particular, the matrix
of a scheme instance need not be externally standard. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.B.HeadCheck
open LTF.TOP2.Branch
open LTF.TOP3.Command.Heredity.Expiry
open LTF.LA2.Checker (WF)
variable {M X : Type} [Ops M] [IsPA M]

open LTF.B.Raw.ZACode (fixed)
open LTF.B (ZAx Fm)

structure RawLaws (w : World M X) : Prop where
  slices : ∀ P, w.Represented P → G.Slice w.mem P
  rows : G.Rows w.mem
  power : B.Valid w.mem Merge.powerTest
  collect : Collects w.mem (Merge.pull Merge.crop)
  empty : ∃ a, ∀ x, ¬ w.mem x a
  union : B.Valid w.mem ZAx.union.form
  infinity : B.Valid w.mem ZAx.infinity.form

private theorem fixedRun (z : ZAx) :
    program (fixed z) (num z.form.code : M) (num z.code) := by
  exact RULES.RawRun.ifIff.mpr ⟨pair (num z.code) (num z.form.code),rfl,
    num (B.cons z.code z.form.code),rfl,.inl ⟨(numCons _ _).symm,rfl⟩⟩

variable (w : World M X) {V : M → Prop}
    (transfer : ∀ {q : M}, WF q → ∀ e, w.holds q e ↔ V (pair q e))
    (src : ∀ q z, Source q z → ∀ e, V (pair q e))
    (extra : ∀ f ∈ support, ∀ e, V (pair (num f.code) e))

include transfer in
theorem closedAt (f : Fm) (cl : ∀ i, f.free i = false)
    (yes : ∀ e, V (pair (num f.code) e)) : B.Valid w.mem f := by
  intro η
  have h := (transfer (wfNumeral f) (num 0)).mpr (yes _)
  refine (Fm.holds_congr f (s := w.env (num 0)) (t := η) ?_).mp ((w.standard _ _).mp h)
  intro i hi
  rw [cl] at hi
  contradiction

include transfer src in
theorem slices : ∀ P, w.Represented P → G.Slice w.mem P := by
  apply w.slicesFromScheme
  intro q z formed run e
  exact (transfer formed e).mpr (src q z (.inr (.inr (.inr (.inr (.inl run))))) e)

include transfer src in
theorem images {p : M} (hp : WF p) (e : M) (a : X)
    (fn : G.FunctionalOn w.mem (w.binary p e) a) :
    G.Row w.mem (G.ImageOf w.mem (w.binary p e) a) := by
  refine w.imagesFromScheme ?_ hp e a fn
  intro q z formed run f
  exact (transfer formed f).mpr (src q z (.inr (.inr (.inr (.inr (.inr run))))) f)

include transfer src in
private theorem fixedAt (z : ZAx)
    (chosen : ∀ q y : M, program (fixed z) q y → Source q y) :
    B.Valid w.mem z.form :=
  closedAt w transfer z.form z.closed (src _ _ (chosen _ _ (fixedRun z)))

include transfer src extra in
theorem rawLaws : RawLaws w := by
  have pairs := fixedAt w transfer src .pair (fun _ _ r => .inr (.inl r))
  have un := fixedAt w transfer src .union (fun _ _ r => .inr (.inr (.inr (.inl r))))
  have empty := fixedAt w transfer src .empty (fun _ _ r => .inl r)
  have inf := fixedAt w transfer src .infinity (fun _ _ r => .inr (.inr (.inl r)))
  have cover := Shelter.cover (closedAt w transfer _ Shelter.closed (extra _ (.head _)))
  have box := Boxes.box (closedAt w transfer _ Boxes.closed (extra _ (.tail _ (.head _))))
  have two (x y : X) : ∃ p, G.Double w.mem x y p := by
    have h := pairs (fun _ => x) x y
    simp [B.holds_exF,B.Fm.Holds,B.holds_iffF,B.holds_orF,B.Fm.setAt] at h
    exact h
  have join (x : X) : ∃ a, ∀ z, w.mem z a ↔ ∃ y, w.mem y x ∧ w.mem z y := by
    have h := un (fun _ => x) x
    simp [B.holds_exF,B.holds_iffF,B.holds_andF,B.Fm.Holds,B.Fm.setAt] at h
    exact h
  refine ⟨slices w transfer src,⟨two,Bill.join two join,cover,box⟩,?_,?_,?_,un,inf⟩
  · exact closedAt w transfer _ Merge.powerClosed (extra _ (.tail _ (.tail _ (.head _))))
  · exact Collects.read (closedAt w transfer _ (Collects.closed (Merge.pull Merge.crop))
      (extra _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have h := empty (w.env (num 0))
  simpa [ZAx.form,B.holds_emptyAt,B.holds_exF,B.Fm.setAt] using h

#print axioms rawLaws
end LTF.DESCENT.Trial
