import LTF.CHOICE.TapeSchemas

namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.FromTape
open LTF.DESCENT.Code (each equal member arrow)
open LTF.EXPORT.Logical (builtFixed)
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
open LaverReflection (N Z)
variable {M : Type} [Ops M] [IsPA M] {p s : M}

private theorem closedAll (i : LaverReflection.T) (a : LaverReflection.T) :
    (Source.closedCode (LaverReflection.allS i a) : M) =
      each (Source.closedCode i) (Source.closedCode a) := rfl
private theorem closedImp (a b : LaverReflection.T) :
    (Source.closedCode (LaverReflection.impS a b) : M) =
      arrow (Source.closedCode a) (Source.closedCode b) := rfl
private theorem closedNeg (a : LaverReflection.T) :
    (Source.closedCode (LaverReflection.negS a) : M) =
      H6.Choice.negCode (Source.closedCode a) := rfl
private theorem closedEq (a b : LaverReflection.T) :
    (Source.closedCode (LaverReflection.equal a b) : M) =
      equal (Source.closedCode a) (Source.closedCode b) := rfl
private theorem closedMem (a b : LaverReflection.T) :
    (Source.closedCode (LaverReflection.member a b) : M) =
      member (Source.closedCode a) (Source.closedCode b) := rfl

private def Well (M : Type) [Ops M] (a : Z) : Prop :=
  ∀ i, WF (Source.closedCode (a i) : M)

private theorem quant {a : LaverReflection.T → Z} (h : ∀ x, Well (M := M) (a x)) :
    Well (M := M) (LaverReflection.allZ a) := by
  intro i
  unfold LaverReflection.allZ
  rw [closedAll]
  exact wfAllIntro _ (h i _)

private theorem arr {a b : Z} (h : Well (M := M) a) (k : Well (M := M) b) :
    Well (M := M) (LaverReflection.joinZ LaverReflection.impS a b) := by
  intro i
  unfold LaverReflection.joinZ
  rw [closedImp]
  exact wfImpIntro (h i) (k i)

private theorem neg {a : Z} (h : Well (M := M) a) : Well (M := M) (LaverReflection.notZ a) := by
  intro i
  unfold LaverReflection.notZ
  rw [closedNeg]
  exact wfNegIntro (h i)

private theorem atomEq {x y : LaverReflection.T} : Well (M := M) (LaverReflection.eqZ x y) := by
  intro i
  unfold LaverReflection.eqZ
  rw [closedEq]
  exact wfEqIntro _ _

private theorem atomMem {x y : LaverReflection.T} : Well (M := M) (LaverReflection.memZ x y) := by
  intro i
  unfold LaverReflection.memZ
  rw [closedMem]
  exact wfMemIntro _ _

private theorem conj {a b : Z} (h : Well (M := M) a) (k : Well (M := M) b) :
    Well (M := M) (LaverReflection.joinZ LaverReflection.andS a b) :=
  neg (arr h (neg k))

private theorem equiv {a b : Z} (h : Well (M := M) a) (k : Well (M := M) b) :
    Well (M := M) (LaverReflection.joinZ LaverReflection.iffS a b) :=
  conj (arr h k) (arr k h)

private theorem alt {a b : Z} (h : Well (M := M) a) (k : Well (M := M) b) :
    Well (M := M) (LaverReflection.joinZ LaverReflection.orS a b) :=
  arr (neg h) k

private theorem ex {a : LaverReflection.T → Z} (h : ∀ x, Well (M := M) (a x)) :
    Well (M := M) (LaverReflection.exZ a) :=
  neg (quant (a := fun x => LaverReflection.notZ (a x)) (fun x => neg (h x)))

private theorem fixedWell {a : Z} (h : a ∈ LaverReflection.fixedZF) : Well (M := M) a := by
  simp only [LaverReflection.fixedZF,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact quant fun a => quant fun b =>
      arr (quant fun x => equiv (atomMem (x := x) (y := a)) (atomMem (x := x) (y := b)))
        (atomEq (x := a) (y := b))
  · exact ex fun a => quant fun x => neg (atomMem (x := x) (y := a))
  · exact quant fun x => quant fun y => ex fun p => quant fun z =>
      equiv (atomMem (x := z) (y := p)) (alt (atomEq (x := z) (y := x)) (atomEq (x := z) (y := y)))
  · exact quant fun a => ex fun u => quant fun x =>
      equiv (atomMem (x := x) (y := u))
        (ex fun b => conj (atomMem (x := b) (y := a)) (atomMem (x := x) (y := b)))
  · exact quant fun a => ex fun p => quant fun x =>
      equiv (atomMem (x := x) (y := p))
        (quant fun y => arr (atomMem (x := y) (y := x)) (atomMem (x := y) (y := a)))
  · exact ex fun a =>
      conj (ex fun z => conj (atomMem (x := z) (y := a))
        (quant fun t => neg (atomMem (x := t) (y := z))))
        (quant fun x => arr (atomMem (x := x) (y := a))
          (ex fun y => conj (atomMem (x := y) (y := a))
            (quant fun t => equiv (atomMem (x := t) (y := y))
              (alt (atomMem (x := t) (y := x)) (atomEq (x := t) (y := x))))))
  exact quant fun a =>
    arr (neg (quant fun x => neg (atomMem (x := x) (y := a))))
      (ex fun x => conj (atomMem (x := x) (y := a))
        (quant fun y => arr (atomMem (x := y) (y := x)) (neg (atomMem (x := y) (y := a)))))

theorem fixedWF (h : Source.Fixed p) : WF p := by
  obtain ⟨a,g,rfl⟩ := h
  exact fixedWell g (N 0)

theorem fixedValid (hs : Consistent s) (h : Source.Fixed p) : (table hs).raw.Valid p :=
  valid hs (fixedWF h) (builtFixed h (formed (fixedWF h)))

#print axioms fixedValid
end LTF.CHOICE.Henkin
