import LTF.RULES.RankTailDef
import LTF.RULES.InternalHorn

/-! Internally finite dependency reachability for an actual mask.
An edge records a permitted quantifier update and a strictly lower
source leaf used at that exact body query.  Assignment codes may grow;
the formula code and structural degree both strictly decrease. -/
namespace LTF.RULES.RankTail.Dependency
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open KeyDegree (Degree)
open RankSlice (Family)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s seed reached parent child c e f i body degree x : M}

/-- Both signs use their actual update policy.  Negative requests retain
the original selector, rather than an arbitrary domain witness. -/
def Request (h b p s i body e x : M) :=
  names h x ∧
    ((mark p (atom 4 i body) e ∧
        (lt x b ∨ chart selector i body e x)) ∨
      (mark s (atom 4 i body) e ∧ chart selector i body e x))

def Edge (h b p s parent child : M) :=
  ∃ i body degree e x f c,
    parent = pair (atom 4 i body) e ∧ child = pair c f ∧
    Degree (atom 4 i body) degree ∧ Request h b p s i body e x ∧
    Next e i x f ∧ (mark p c f ∨ mark s c f) ∧
    Family degree c ∧ lt c (S body)

def Rule (h b p s premises child : M) :=
  ∃ parent, premises = pair parent parent ∧ Edge h b p s parent child

def Reach (h b p s seed point : M) :=
  InternalHorn.Derived (Rule h b p s) seed (add p s) point

def Codes (h b p s seed reached : M) :=
  ∀ point, bit reached point ↔ Reach h b p s seed point

theorem edgeDefined (h b p s : M) : Definable₂ (Edge h b p s) := by
  unfold Definable₂ Edge Request Diagonal.atom
  repeat' first
    | apply app₂ KeyDegree.defined
    | apply lowerFamilyDef
    | apply nextDef
    | apply selectorDef
    | apply app₁ (Tower.defined h)
    | apply dp_mark
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_or
    | apply dp_ex

theorem ruleDefined (h b p s : M) : Definable₂ (Rule h b p s) := by
  unfold Definable₂ Rule
  apply dp_ex
  exact dp_and (dp_eq (dt_var 1) (dt_pair (dt_var 0) (dt_var 0)))
    (app₂ (edgeDefined h b p s) (dt_var 0) (dt_var 2))

theorem reachDefined (h b p s seed : M) :
    Definable (Reach h b p s seed) :=
  InternalHorn.derivedDefined (ruleDefined h b p s) seed (add p s)

theorem codesDefined (h b p s seed : M) :
    Definable (Codes h b p s seed) := by
  unfold Definable Codes
  apply dp_all
  exact dp_iff (dp_bit (dt_var 1) (dt_var 0))
    (app₁ (reachDefined h b p s seed) (dt_var 0))

theorem sourceBound {point : M} (hit : bit p point ∨ bit s point) :
    lt point (add p s) := by
  rcases hit with yes | no
  · exact lt_of_lt_of_le (Names.bit_lt yes) (le_add_right p s)
  · exact lt_of_lt_of_le (Names.bit_lt no) (le_add_left p s)

theorem Edge.childBound (edge : Edge h b p s parent child) :
    lt child (add p s) := by
  obtain ⟨i,body,degree,e,x,f,c,_,rfl,_,_,_,marked,_,_⟩ := edge
  exact sourceBound marked

theorem Edge.parentBound (edge : Edge h b p s parent child) :
    lt parent (add p s) := by
  obtain ⟨i,body,degree,e,x,f,c,rfl,_,_,request,_,_,_,_⟩ := edge
  exact sourceBound (request.2.elim (fun yes => .inl yes.1) (fun no => .inr no.1))

theorem construct (h b p s seed : M) :
    ∃ reached, Codes h b p s seed reached ∧
      InternalHorn.Closed (Rule h b p s) seed (add p s) reached :=
  InternalHorn.least (ruleDefined h b p s) seed (add p s)

theorem Codes.root (code : Codes h b p s seed reached)
    {point : M} (selected : bit seed point) (marked : bit p point ∨ bit s point) :
    bit reached point :=
  (code point).mpr (InternalHorn.fromSeed (sourceBound marked) selected)

theorem Codes.fire (code : Codes h b p s seed reached)
    (edge : Edge h b p s parent child) (hit : bit reached parent) :
    bit reached child :=
  (code child).mpr (InternalHorn.fire edge.childBound
    ⟨parent,rfl,edge⟩ ((code parent).mp hit) ((code parent).mp hit))

theorem Codes.positiveChild (code : Codes h b p s seed reached)
    (parent : bit reached (pair (atom 4 i body) e))
    (rank : Degree (atom 4 i body) degree)
    (yes : mark p (atom 4 i body) e)
    (allowed : lt x b ∨ chart selector i body e x) (domain : names h x)
    (next : Next e i x f) (marked : mark p c f ∨ mark s c f)
    (member : Family degree c) (small : lt c (S body)) :
    bit reached (pair c f) :=
  code.fire ⟨i,body,degree,e,x,f,c,rfl,rfl,rank,
    ⟨domain,.inl ⟨yes,allowed⟩⟩,next,marked,member,small⟩ parent

theorem Codes.negativeChild (code : Codes h b p s seed reached)
    (parent : bit reached (pair (atom 4 i body) e))
    (rank : Degree (atom 4 i body) degree)
    (no : mark s (atom 4 i body) e)
    (allowed : chart selector i body e x) (domain : names h x)
    (next : Next e i x f) (marked : mark p c f ∨ mark s c f)
    (member : Family degree c) (small : lt c (S body)) :
    bit reached (pair c f) :=
  code.fire ⟨i,body,degree,e,x,f,c,rfl,rfl,rank,
    ⟨domain,.inr ⟨no,allowed⟩⟩,next,marked,member,small⟩ parent

/-- Every retained non-seed point has a genuine retained parent.
The predecessor is an actual permitted body query of the original mask. -/
theorem Codes.predecessor (code : Codes h b p s seed reached)
    (hit : bit reached child) (new : ¬ bit seed child) :
    ∃ parent, bit reached parent ∧ Edge h b p s parent child := by
  obtain ⟨left,right,rule,first,_,_,_⟩ :=
    InternalHorn.unpack (ruleDefined h b p s) ((code child).mp hit) new
  obtain ⟨parent,equal,edge⟩ := rule
  have same : left = parent := (pair_inj equal).1
  exact ⟨parent,(code parent).mpr (same ▸ first),edge⟩

/-- The decrease is in actual raw formula codes, independent of
how large the updated assignment has become. -/
theorem Edge.codeDrop {a : M}
    (edge : Edge h b p s (pair a e) (pair c f)) : lt c a := by
  obtain ⟨i,body,degree,g,x,v,d,first,second,_,_,_,_,_,small⟩ := edge
  have aeq : a = atom 4 i body := (pair_inj first).1
  have ceq : c = d := (pair_inj second).1
  subst a
  subst c
  exact lt_of_le_of_lt (lt_succ.mp small) (Choice.rightSmall 4 i body)

theorem Edge.rankDrop {a r : M}
    (edge : Edge h b p s (pair a e) (pair c f))
    (rank : Degree a r) : Family r c := by
  obtain ⟨i,body,degree,g,x,v,d,first,second,parentRank,_,_,_,member,_⟩ := edge
  have aeq : a = atom 4 i body := (pair_inj first).1
  have ceq : c = d := (pair_inj second).1
  subst a
  subst c
  exact KeyDegree.unique parentRank rank ▸ member

/-- A retained auxiliary leaf is smaller in both measures than its
actual retained universal parent. -/
theorem Codes.auxiliary (code : Codes h b p s seed reached)
    (hit : bit reached (pair c f)) (new : ¬ bit seed (pair c f)) :
    ∃ i body degree e x,
      bit reached (pair (atom 4 i body) e) ∧
      Degree (atom 4 i body) degree ∧ Request h b p s i body e x ∧
      Next e i x f ∧ (mark p c f ∨ mark s c f) ∧
      Family degree c ∧ lt c (atom 4 i body) := by
  obtain ⟨parent,retained,edge⟩ := code.predecessor hit new
  obtain ⟨i,body,degree,e,x,v,d,rfl,second,rank,request,next,marked,member,small⟩ := edge
  have dc : d = c := (pair_inj second).1.symm
  have vf : v = f := (pair_inj second).2.symm
  subst d
  subst v
  exact ⟨i,body,degree,e,x,retained,rank,request,next,marked,member,
    lt_of_le_of_lt (lt_succ.mp small) (Choice.rightSmall 4 i body)⟩

#print axioms construct
#print axioms Codes.positiveChild
#print axioms Codes.negativeChild
#print axioms Codes.predecessor
#print axioms Codes.auxiliary
end LTF.RULES.RankTail.Dependency
