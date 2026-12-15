import LTF.TOP3.RunSub
import LTF.TOP3.CommandHeight

/-! Quietness for the checked program forces literal identity of the
substitution output. The induction ranges over internal codes. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B LTF.LA2.Checker
open Classical
variable {M : Type} [Ops M] [IsPA M] {x y i j a b c z : M}

open LTF.TOP3.Command.Height (negSmall)

theorem dpQuiet {n : Nat} {x a : (Fin n → M) → M} (u : DT x) (v : DT a) :
    DP (fun e => Quiet (x e) (a e)) :=
  dp_not (app₂ (R := fun i j : M => eval Raw.free i = j)
    (evalDef Raw.free) (dt_pair u v) (dt_const (num 1)))

theorem dpWf {n : Nat} {a : (Fin n → M) → M} (u : DT a) :
    DP (fun e => WF (a e)) :=
  app₂ (R := Runs Raw.wf) (runsDef Raw.wf) u (dt_const (num 1))

theorem dpSafe {n : Nat} {x y a : (Fin n → M) → M} (u : DT x) (v : DT y) (t : DT a) :
    DP (fun e => Safe (x e) (y e) (a e)) :=
  app₂ (R := Runs Raw.safe) (runsDef Raw.safe) (dt_pair u (dt_pair v t)) (dt_const (num 1))

theorem dpReplace {n : Nat} {x y a b : (Fin n → M) → M}
    (u : DT x) (v : DT y) (t : DT a) (s : DT b) :
    DP (fun e => replaceAt (x e) (y e) (a e) = b e) :=
  app₂ (R := fun i j : M => eval Raw.subst i = j)
    (evalDef Raw.subst) (dt_pair u (dt_pair v t)) s

theorem fixedName (x y a : M) : WF a → Quiet x a → replaceAt x y a = a := by
  apply strong_induction_on (P := fun z => WF z → Quiet x z → replaceAt x y z = z) a
  · unfold Definable
    apply dp_imp
    · apply dpWf <;> definable
    apply dp_imp
    · apply dpQuiet <;> definable
    apply dpReplace <;> definable
  intro z prior wf q
  cases shape wf with
  | eq i j =>
    obtain ⟨u,v⟩ := q.eq
    rw [renEq,ren,ren,if_neg u,if_neg v]
  | mem i j =>
    obtain ⟨u,v⟩ := q.mem
    rw [renMem,ren,ren,if_neg u,if_neg v]
  | neg c wc =>
    rw [renNeg,prior c (negSmall c) wc q.neg]
  | imp c d wc wd =>
    rw [renImp,prior c (Command.Height.left ..) wc q.imp.1,
      prior d (Command.Height.right ..) wd q.imp.2]
  | all i c wc =>
    rw [renAll]
    by_cases h : i = x
    · rw [if_pos h]
    rw [if_neg h,prior c (Command.Height.sub ..) wc (q.all h)]

#print axioms fixedName
end LTF.TOP3.Run
