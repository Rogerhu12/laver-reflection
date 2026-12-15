import LTF.RULES.RankTailReachPath

/-! The actual environments in a dependency path retain a seed
ancestor.  Updates use names below the seed's formula bound; all
larger names keep exactly their ancestor's lookup values.  The
values written at the lower names are not asserted to be bounded. -/
namespace LTF.RULES.RankTail.Dependency
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s seed reached bound c e f g i x : M}

def Outside (bound e f : M) :=
  ∀ j z, le bound j → (Lookup e j z ↔ Lookup f j z)

theorem outsideDefined (bound : M) : Definable₂ (Outside bound) := by
  unfold Definable₂ Outside le
  repeat' first
    | apply Assignment.dpLookup
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_or
    | apply dp_iff
    | apply dp_imp
    | apply dp_all

theorem Outside.refl (bound e : M) : Outside bound e e :=
  fun _ _ _ => Iff.rfl

theorem Outside.trans (first : Outside bound e f) (second : Outside bound f g) :
    Outside bound e g :=
  fun j z above => (first j z above).trans (second j z above)

theorem Outside.change (small : lt i bound) (step : Assignment.Change e i x f) :
    Outside bound e f := by
  intro j z above
  have different : j ≠ i := by
    intro equal
    subst j
    exact not_lt_of_le above small
  constructor
  · exact step.2 j different z
  · intro current
    obtain ⟨y,old⟩ := Diagonal.existsLookup e j
    have same : y = z := Diagonal.unique (step.2 j different y old) current
    exact same ▸ old

/-- If the initial queried assignments are admissible, reachability
never introduces an inadmissible auxiliary assignment. -/
theorem Codes.admitted (code : Codes h b p s seed reached)
    (initial : ∀ a f, bit seed (pair a f) → Assignment.Admissible (names h) f)
    (hit : bit reached (pair c e)) : Assignment.Admissible (names h) e := by
  let P := fun point : M => ∀ a f, point = pair a f →
    Assignment.Admissible (names h) f
  have defined : Definable P := by
    unfold Definable P Assignment.Admissible
    repeat' first
      | apply app₁ (Tower.defined h)
      | apply Assignment.dpLookup
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_imp
      | apply dp_all
  have inherited : P (pair c e) := by
    apply InternalHorn.invariant defined (member := (code (pair c e)).mp hit)
    · intro point small selected a f equal
      exact initial a f (equal ▸ selected)
    · intro left right point small rule first second
      obtain ⟨parent,equal,edge⟩ := rule
      have same : left = parent := (pair_inj equal).1
      have previous : P parent := same ▸ first
      obtain ⟨i,body,degree,env,x,updated,d,parentAt,pointAt,
        rank,request,next,marked,member,lower⟩ := edge
      have typed := Assignment.preserves
        (previous (atom 4 i body) env parentAt) request.1 next.1
      intro a f pointIs
      have envEqual : f = updated := (pair_inj (pointIs.symm.trans pointAt)).2
      exact envEqual.symm ▸ typed
  exact inherited c e rfl

/-- The source spelling may lie outside a small point window, but
its entire assignment outside the fixed seed-name window is inherited
from one genuine seed point. -/
theorem Codes.ancestorAgreement (code : Codes h b p s seed reached)
    (initial : ∀ a f, bit seed (pair a f) → lt a bound)
    (hit : bit reached (pair c e)) :
    ∃ root rootEnv, bit seed (pair root rootEnv) ∧
      le c root ∧ Outside bound rootEnv e := by
  let P := fun point : M => ∀ a f, point = pair a f →
    ∃ root rootEnv, bit seed (pair root rootEnv) ∧
      le a root ∧ Outside bound rootEnv f
  have defined : Definable P := by
    unfold Definable P le
    repeat' first
      | apply app₂ (outsideDefined bound)
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_and
      | apply dp_or
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
  have inherited : P (pair c e) := by
    apply InternalHorn.invariant defined (member := (code (pair c e)).mp hit)
    · intro point small selected a f equal
      exact ⟨a,f,equal ▸ selected,.inr rfl,Outside.refl bound f⟩
    · intro left right point small rule first second
      obtain ⟨parent,equal,edge⟩ := rule
      have same : left = parent := (pair_inj equal).1
      have previous : P parent := same ▸ first
      obtain ⟨i,body,degree,env,x,updated,d,parentAt,pointAt,
        rank,request,next,marked,member,lower⟩ := edge
      obtain ⟨root,rootEnv,selected,above,unchanged⟩ :=
        previous (atom 4 i body) env parentAt
      have binderSmall : lt i bound :=
        lt_trans (lt_of_lt_of_le (Choice.leftSmall 4 i body) above)
          (initial root rootEnv selected)
      have preserved : Outside bound rootEnv updated :=
        unchanged.trans (Outside.change binderSmall next.1)
      intro a f pointIs
      have equalParts := pair_inj (pointIs.symm.trans pointAt)
      have codeEqual : a = d := equalParts.1
      have envEqual : f = updated := equalParts.2
      subst a
      subst f
      exact ⟨root,rootEnv,selected,
        .inl (lt_of_lt_of_le
          (lt_of_le_of_lt (lt_succ.mp lower) (Choice.rightSmall 4 i body)) above),
        preserved⟩
  exact inherited c e rfl

#print axioms Codes.admitted
#print axioms Codes.ancestorAgreement
end LTF.RULES.RankTail.Dependency
