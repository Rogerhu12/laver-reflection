import LTF.CHOICE.ZMaps
import LTF.CHOICE.CollapseChoice
import LTF.CHOICE.TapeInput

namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M}
  {i j k l : T} {x y z : X}

theorem fixedExt : Real w e k (fixedZF[0]'(by decide))
    (∀ a b, (∀ u, w.mem u a ↔ w.mem u b) → a = b) := by
  change Real w e k (all₂ fun a b => joinZ impS (allZ fun u =>
    joinZ iffS (memZ u a) (memZ u b)) (eqZ a b)) _
  unfold all₂
  apply allNames
  intro a A
  apply allNames
  intro b B
  apply Real.imp _ (equalAt (A.up b) B)
  apply allNames
  intro u U
  exact (edgeAt U ((A.up b).up u)).iff' (edgeAt U (B.up u))

theorem fixedEmpty : Real w e k (fixedZF[1]'(by decide))
    (∃ a, G.EmptyAt w.mem a) := by
  change Real w e k (exZ emptyZ) _
  apply pick
  exact fun _ Zt => empty Zt

theorem fixedPair : Real w e k (fixedZF[2]'(by decide))
    (∀ x y, ∃ p, G.Double w.mem x y p) := by
  change Real w e k (all₂ fun a b => exZ fun p => pairZ p a b) _
  unfold all₂ pairZ G.Double
  apply allNames
  intro a A
  apply allNames
  intro b B
  apply pick
  intro p P
  apply allNames
  intro u U
  exact (edgeAt U (P.up u)).iff'
    ((equalAt U (((A.up b).up p).up u)).alt (equalAt U ((B.up p).up u)))

theorem fixedUnion : Real w e k (fixedZF[3]'(by decide))
    (∀ a, G.Row w.mem (fun x => ∃ b, w.mem b a ∧ w.mem x b)) := by
  change Real w e k (allZ fun a => exZ fun u => allZ fun x =>
    joinZ iffS (memZ x u) (inSet a fun b => memZ x b)) _
  unfold G.Row
  apply allNames
  intro a A
  apply pick
  intro u U
  apply allNames
  intro x X'
  apply Real.iff' (edgeAt X' (U.up x))
  apply pickMember ((A.up u).up x)
  exact fun b B => edgeAt (X'.up b) B

theorem fixedPower : Real w e k (fixedZF[4]'(by decide))
    (∀ a, G.Row w.mem (fun x => G.Sub w.mem x a)) := by
  change Real w e k (allZ fun a => exZ fun p => allZ fun x =>
    joinZ iffS (memZ x p) (subSet x a)) _
  unfold G.Row
  apply allNames
  intro a A
  apply pick
  intro p P
  apply allNames
  intro x X'
  exact (edgeAt X' (P.up x)).iff' (subsetAt X' ((A.up p).up x))

theorem fixedInductiveAt (a : Name w e k i x) :
    Real w e k (inductiveSet i) (G.InductiveSet w.mem x) := by
  unfold inductiveSet G.InductiveSet
  apply Real.both
  · apply pickMember a
    exact fun _ Zt => empty Zt
  apply allMembers a
  intro u U
  apply pickMember (a.up u)
  exact fun v V => nextAt (U.up v) V

theorem fixedInfinity : Real w e k (fixedZF[5]'(by decide))
    (∃ a, G.InductiveSet w.mem a) := by
  change Real w e k (exZ inductiveSet) _
  apply pick
  exact fun _ A => fixedInductiveAt A

theorem fixedFoundation : Real w e k (fixedZF[6]'(by decide))
    (∀ a, ¬ G.EmptyAt w.mem a → ∃ x, w.mem x a ∧ ∀ y, w.mem y x → ¬ w.mem y a) := by
  change Real w e k (allZ fun a => joinZ impS (notZ (emptyZ a)) (inSet a fun x =>
    onSet x fun y => notZ (memZ y a))) _
  apply allNames
  intro a A
  apply Real.imp (empty A).neg
  apply pickMember A
  intro x V
  apply allMembers V
  exact fun y Y => (edgeAt Y ((A.up x).up y)).neg

theorem zfValid (B : Base w.mem) (inf : ∃ a, G.InductiveSet w.mem a)
    {q : M} (h : Source.Fixed q) : w.Valid q := by
  obtain ⟨a,u,rfl⟩ := h
  intro e
  simp only [fixedZF,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Iff.mpr (fixedExt (w := w) (e := e) (k := N 0)) B.ext
  · obtain ⟨_,⟨z,_,h⟩,_⟩ := inf
    exact Iff.mpr (fixedEmpty (w := w) (e := e) (k := N 0)) ⟨z,h⟩
  · exact Iff.mpr (fixedPair (w := w) (e := e) (k := N 0)) B.rows.two
  · exact Iff.mpr (fixedUnion (w := w) (e := e) (k := N 0)) B.union
  · exact Iff.mpr (fixedPower (w := w) (e := e) (k := N 0)) B.power
  · exact Iff.mpr (fixedInfinity (w := w) (e := e) (k := N 0)) inf
  apply Iff.mpr (fixedFoundation (w := w) (e := e) (k := N 0))
  intro a h
  exact B.foundation a (Classical.byContradiction (fun no => h (fun x m => no ⟨x,m⟩)))

#print axioms zfValid
end LTF.CHOICE.Scheme
