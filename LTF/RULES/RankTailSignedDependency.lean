import LTF.RULES.RankTailEssential
import LTF.RULES.RankTailSeedMaximum

/-! Signed essential dependencies.  An edge retains an actual
single-source deletion and the exact parent sign whose original
body force is destroyed.  It is stronger than the conservative
query-dependency relation used for safe pruning. -/
namespace LTF.RULES.RankTail.EssentialGraph
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open KeyDegree (Degree)
open MinimalMask (Erase BrokenBody Needed Minimal)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s u v parent child c e i body degree sourceEnv x z : M}

def plus (c e : M) := pair (num 0) (pair c e)
def minus (c e : M) := pair (num 1) (pair c e)

def Point (point c e : M) := point = plus c e ∨ point = minus c e

def Marked (p s point : M) :=
  ∃ c e, (point = plus c e ∧ mark p c e) ∨
    (point = minus c e ∧ mark s c e)

theorem pointUnique {point a f : M}
    (first : Point point c e) (second : Point point a f) : c = a ∧ e = f := by
  rcases first with first | first <;> rcases second with second | second <;>
    exact pair_inj (pair_inj (first.symm.trans second)).2

theorem markedDefined (p s : M) : Definable (Marked p s) := by
  unfold Definable Marked plus minus
  repeat' first
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_ex

def SignedBody (h b p s u v parent i body degree e x z : M) :=
  Degree (atom 4 i body) degree ∧ Next e i x z ∧
    ((parent = plus (atom 4 i body) e ∧
        mark u (atom 4 i body) e ∧
        (lt x b ∨ chart selector i body e x) ∧ names h x ∧
        TailForces p s degree body z True ∧
        ¬ TailForces u v degree body z True) ∨
      (parent = minus (atom 4 i body) e ∧
        mark v (atom 4 i body) e ∧ names h x ∧
        chart selector i body e x ∧ TailForces p s degree body z False ∧
        ¬ TailForces u v degree body z False))

theorem signedBody (broken : BrokenBody h b p s u v i body degree e x z) :
    ∃ parent, SignedBody h b p s u v parent i body degree e x z := by
  rcases broken.2.2 with yes | no
  · exact ⟨plus (atom 4 i body) e,broken.1,broken.2.1,.inl ⟨rfl,yes⟩⟩
  · exact ⟨minus (atom 4 i body) e,broken.1,broken.2.1,.inr ⟨rfl,no⟩⟩

theorem SignedBody.broken
    (failed : SignedBody h b p s u v parent i body degree e x z) :
    BrokenBody h b p s u v i body degree e x z :=
  ⟨failed.1,failed.2.1,failed.2.2.elim (fun yes => .inl yes.2) (fun no => .inr no.2)⟩

theorem SignedBody.original
    (failed : SignedBody h b p s u v parent i body degree e x z)
    (included : Free.Includes u v p s) :
    (parent = plus (atom 4 i body) e ∧ mark p (atom 4 i body) e) ∨
      (parent = minus (atom 4 i body) e ∧ mark s (atom 4 i body) e) :=
  failed.2.2.elim
    (fun yes => .inl ⟨yes.1,included.1 _ _ yes.2.1⟩)
    (fun no => .inr ⟨no.1,included.2 _ _ no.2.1⟩)

def Step (h b p s parent child : M) :=
  ∃ c e i body degree sourceEnv x z,
    Needed degree body z c e ∧
      ((∃ out, child = plus c e ∧ mark p c e ∧ Erase p (pair c e) out ∧
          SignedBody h b p s out s parent i body degree sourceEnv x z) ∨
        (∃ out, child = minus c e ∧ mark s c e ∧ Erase s (pair c e) out ∧
          SignedBody h b p s p out parent i body degree sourceEnv x z))

theorem stepDefined (h b p s : M) : Definable₂ (Step h b p s) := by
  unfold Definable₂ Step SignedBody Needed Erase plus minus Diagonal.atom
  repeat' first
    | apply app₂ KeyDegree.defined
    | apply lowerFamilyDef
    | apply tailTrueDef
    | apply tailFalseDef
    | apply nextDef
    | apply selectorDef
    | apply app₁ (Tower.defined h)
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_iff
    | apply dp_all
    | apply dp_ex

theorem Step.childMarked (edge : Step h b p s parent child) : Marked p s child := by
  obtain ⟨c,e,i,body,degree,f,x,z,needed,kind⟩ := edge
  rcases kind with ⟨out,equal,hit,erased,failed⟩ | ⟨out,equal,hit,erased,failed⟩
  · exact ⟨c,e,.inl ⟨equal,hit⟩⟩
  · exact ⟨c,e,.inr ⟨equal,hit⟩⟩

theorem Step.unpack (edge : Step h b p s parent child) :
    ∃ u v c e i body degree sourceEnv x z,
      Point child c e ∧ Needed degree body z c e ∧
      SignedBody h b p s u v parent i body degree sourceEnv x z ∧
      Free.Includes u v p s := by
  obtain ⟨c,e,i,body,degree,f,x,z,needed,kind⟩ := edge
  rcases kind with ⟨out,equal,hit,erased,failed⟩ | ⟨out,equal,hit,erased,failed⟩
  · exact ⟨out,s,c,e,i,body,degree,f,x,z,.inl equal,needed,failed,
      ⟨fun _ _ marked => erased.forget _ marked,fun _ _ marked => marked⟩⟩
  · exact ⟨p,out,c,e,i,body,degree,f,x,z,.inr equal,needed,failed,
      ⟨fun _ _ marked => marked,fun _ _ marked => erased.forget _ marked⟩⟩

theorem Step.parentMarked (edge : Step h b p s parent child) : Marked p s parent := by
  obtain ⟨u,v,c,e,i,body,degree,f,x,z,point,needed,failed,included⟩ := edge.unpack
  exact ⟨atom 4 i body,f,failed.original included⟩

/-- Necessity gives a genuinely higher universal parent, with the
same signed source that was used in the failed body clause. -/
theorem Step.parentAbove
    (edge : Step h b p s parent child)
    (point : Point child c e) (rank : Degree c degree) :
    ∃ i body parentDegree sourceEnv,
      Degree (atom 4 i body) parentDegree ∧ lt degree parentDegree ∧
      ((parent = plus (atom 4 i body) sourceEnv ∧
          mark p (atom 4 i body) sourceEnv) ∨
        (parent = minus (atom 4 i body) sourceEnv ∧
          mark s (atom 4 i body) sourceEnv)) := by
  obtain ⟨u,v,d,f,i,body,parentDegree,sourceEnv,x,z,
    childAt,needed,failed,included⟩ := edge.unpack
  have same : c = d := (pointUnique point childAt).1
  obtain ⟨wf,childDegree,childRank,lower⟩ := needed.2.2
  have sameDegree : degree = childDegree := KeyDegree.unique (same ▸ rank) childRank
  exact ⟨i,body,parentDegree,sourceEnv,failed.1,sameDegree.symm ▸ lower,
    failed.original included⟩

theorem parentStep {seedP seedS oldP oldS : M}
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (marked : Marked p s child) (notSeed : ¬ Marked seedP seedS child) :
    ∃ parent, Step h b p s parent child := by
  obtain ⟨c,e,kind⟩ := marked
  rcases kind with ⟨equal,hit⟩ | ⟨equal,hit⟩
  · have absent : ¬ mark seedP c e :=
      fun root => notSeed ⟨c,e,.inl ⟨equal,root⟩⟩
    obtain ⟨out,i,body,degree,sourceEnv,x,z,erased,broken,needed⟩ :=
      minimal.positiveParent hit absent
    obtain ⟨parent,failed⟩ := signedBody broken
    exact ⟨parent,c,e,i,body,degree,sourceEnv,x,z,needed,
      .inl ⟨out,equal,hit,erased,failed⟩⟩
  · have absent : ¬ mark seedS c e :=
      fun root => notSeed ⟨c,e,.inr ⟨equal,root⟩⟩
    obtain ⟨out,i,body,degree,sourceEnv,x,z,erased,broken,needed⟩ :=
      minimal.negativeParent hit absent
    obtain ⟨parent,failed⟩ := signedBody broken
    exact ⟨parent,c,e,i,body,degree,sourceEnv,x,z,needed,
      .inr ⟨out,equal,hit,erased,failed⟩⟩

def bound (p s : M) := pair (S (num 1)) (add p s)

theorem Marked.small (marked : Marked p s child) : lt child (bound p s) := by
  obtain ⟨c,e,kind⟩ := marked
  rcases kind with ⟨rfl,hit⟩ | ⟨rfl,hit⟩
  · exact pair_lt_pair (zero_lt_succ _)
      (Dependency.sourceBound (.inl hit))
  · exact pair_lt_pair (lt_succ_self _)
      (Dependency.sourceBound (.inr hit))

def Roots (seedP seedS code : M) :=
  ∀ point, bit code point ↔ Marked seedP seedS point

theorem roots (seedP seedS : M) : ∃ code, Roots seedP seedS code := by
  obtain ⟨code,_,matching⟩ :=
    Coded.boundedCode (markedDefined seedP seedS) (bound seedP seedS)
      (fun _ marked => marked.small)
  exact ⟨code,matching⟩

def Rule (h b p s premises child : M) :=
  ∃ parent, premises = pair parent parent ∧ Step h b p s parent child

theorem ruleDefined (h b p s : M) : Definable₂ (Rule h b p s) := by
  unfold Definable₂ Rule
  apply dp_ex
  exact dp_and (dp_eq (dt_var 1) (dt_pair (dt_var 0) (dt_var 0)))
    (app₂ (stepDefined h b p s) (dt_var 0) (dt_var 2))

def Codes (h b p s seed reached : M) :=
  ∀ point, bit reached point ↔
    InternalHorn.Derived (Rule h b p s) seed (bound p s) point

theorem construct (h b p s seed : M) : ∃ reached, Codes h b p s seed reached := by
  obtain ⟨reached,code,_⟩ :=
    InternalHorn.least (ruleDefined h b p s) seed (bound p s)
  exact ⟨reached,code⟩

theorem Codes.fire {seed reached : M} (code : Codes h b p s seed reached)
    (edge : Step h b p s parent child) (kept : bit reached parent) :
    bit reached child :=
  (code child).mpr (InternalHorn.fire edge.childMarked.small
    ⟨parent,rfl,edge⟩ ((code parent).mp kept) ((code parent).mp kept))

#print axioms parentStep
#print axioms Step.parentAbove
#print axioms roots
#print axioms construct
end LTF.RULES.RankTail.EssentialGraph
