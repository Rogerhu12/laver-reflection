import LTF.CHOICE.Scope
import LTF.CHOICE.OrbitStrong

/-! One witness for the maximal order gives all orders used by a
possibly nonstandard proof. Truncation is a separation on the graph. -/
namespace LTF.CHOICE
open G A.Model DESCENT
variable {M X Y Z : Type} [Ops M] [IsPA M] {w : World M X} {v : World M Y}
  {r : X → X → Prop} {s : Z → Z → Prop} {f a b x y l : X}

theorem naturalOrdinal (B : Base r) {t : X} (ind : InductiveSet r t)
    (h : Arithmetic.Natural r x) : Ordinal r x := by
  apply Arithmetic.natInduct B ind (Q := Ordinal r) (Base.ordinalPure .root) _ _ h
  · intro z e
    exact ⟨fun u m => (e u m).elim,fun u m => (e u m).elim,fun u _ m => (e u m).elim⟩
  intro i _ hi j n
  rw [B.ext j (B.succ i) (fun u => (n u).trans (B.next i u).symm)]
  exact B.succOrd hi

theorem Scheme.Critical.shorten (B : Base r) (o : Ordinal r y) (m : r x y)
    (e : Scheme.Critical r f a y) : Scheme.Critical r f a x := by
  obtain ⟨D,u,next,run,⟨z,c,empty,init,ord,neq,fixed⟩,step⟩ := e
  have ox := o.down m
  have sub : Sub r (B.succ x) D := by
    intro i h
    apply (next i).mpr
    rcases (B.next x i).mp h with t|rfl
    · exact .inl (o.1 _ m _ t)
    exact .inl m
  have pure : Collapse.Formula r (Reads r u) :=
    fun {_ _ _ _} i j => TypedPure.reads (.param _) i j
  have total (i : X) (n : r i (B.succ x)) : ∃ j, r j a ∧ Reads r u i j := by
    obtain ⟨j,h,_⟩ := run.2.1 _ (sub _ n)
    exact ⟨j,run.2.2 _ _ h,h⟩
  obtain ⟨g,hg,t⟩ := B.toSets.collect pure total
    (fun _ _ _ _ _ _ h k => Collapse.single run h k)
  have keep {i v} (h : r i (B.succ x)) (p : Reads r u i v) : Reads r g i v :=
    (t i v).mpr ⟨h,run.2.2 _ _ p,p⟩
  have oz : Ordinal r z :=
    ⟨fun i h => (empty i h).elim,fun i h => (empty i h).elim,
      fun i _ h => (empty i h).elim⟩
  have zle := B.ordLe oz ox (fun i h => (empty i h).elim)
  refine ⟨_,g,B.next x,hg,⟨z,c,empty,keep ((B.next _ _).mpr (Or.symm zle)) init,ord,neq,fixed⟩,?_⟩
  intro i n
  obtain ⟨j,v,w,k,s,p,e⟩ := step _ (o.1 _ m _ n)
  have eq := B.ext j (B.succ i) fun z => (k z).trans (B.next i z).symm
  subst j
  have bound := B.ordLe (B.succOrd (ox.down n)) ox (by
    intro t p
    rcases (B.next i t).mp p with g|rfl
    · exact ox.1 _ n _ g
    exact n)
  exact ⟨_,v,w,k,keep ((B.next _ _).mpr (.inl n)) s,
    keep ((B.next _ _).mpr (Or.symm bound)) p,e⟩

theorem Scheme.Below.restrict (B : Base r) {t : X} (ind : InductiveSet r t)
    (e : Scheme.Below r l y) (m : r x y ∨ x = y) : Scheme.Below r l x := by
  rcases m with m|rfl
  · obtain ⟨n,o,a,b,num,lo,hi,oa,ab,bl,V,W,f,A,C,h,d⟩ := e
    exact ⟨Arithmetic.below B ind n m,o,a,b,num,lo,hi,oa,ab,bl,V,W,f,A,C,h,
      d.shorten B (naturalOrdinal B ind n) m⟩
  exact e

namespace Comparison
variable (C : Comparison w v s)

theorem numberEq (k : w.NumberOps) (j : v.NumberOps) (d : M) :
    C.left (k.number d) = C.right (j.number d) := by
  let P := fun i => C.left (k.number i) = C.right (j.number i)
  have code (i : M) : P i ↔ ∃ x y, w.Digit i x ∧ v.Digit i y ∧
      C.left (w.read x) = C.right (v.read y) := by
    constructor
    · intro h
      obtain ⟨x,a⟩ := k.total i
      obtain ⟨y,b⟩ := j.total i
      exact ⟨x,y,a,b,by rw [← k.value a,← j.value b]; exact h⟩
    rintro ⟨x,y,a,b,t⟩
    unfold P
    rwa [k.value a,j.value b]
  have p : Definable P := by
    simp only [Definable,code]
    apply dp_ex
    apply dp_ex
    exact dp_and (app₂ w.digitDef (dt_var 2) (dt_var 1))
      (dp_and (app₂ v.digitDef (dt_var 2) (dt_var 0))
        (app₂ C.equalDef (dt_var 1) (dt_var 0)))
  apply induction_on d p
  · exact C.common.ext _ _ (fun z => iff_of_false (Arithmetic.sendEmpty C.first k.first z)
      (Arithmetic.sendEmpty C.second j.first z))
  intro i ih
  have l := Arithmetic.sendNext C.first (k.increase i)
  unfold P at ih
  rw [ih] at l
  exact C.common.ext _ _ fun z => (l z).trans (Arithmetic.sendNext C.second (j.increase i) z).symm

end Comparison
#print axioms Scheme.Below.restrict
#print axioms Comparison.numberEq
end LTF.CHOICE
