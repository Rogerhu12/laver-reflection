import LTF.TOPJOIN.Residue

/-! A row carries the image of the support and all its projected
values at that image.  This information can be restricted and
composed, and it transports a moving graph through the support. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table val2 val2_spec val2_bound)
open LTF.E.Coded.PAQuery.Table (Tail tail_lt tail_exists tail_bound)
variable {M : Type} [Ops M] [IsPA M] {s t h u v r d j k a b c p q x y z : M}
  {T : Table s t}

structure Through (T : Table s t) (u j k : M) : Prop where
  top : T.action j u = T.action k u
  proj : ∀ x, Residue T (T.action j u) (T.star j x) (T.star k x)

namespace Through

theorem self (T : Table s t) (u j : M) : Through T u j j :=
  ⟨rfl,fun _ => Residue.self ..⟩

theorem symm (e : Through T u j k) : Through T u k j := by
  refine ⟨e.top.symm,fun x => ?_⟩
  rw [← e.top]
  exact (e.proj x).symm

theorem trans (e : Through T u j k) (f : Through T u k p) : Through T u j p := by
  refine ⟨e.top.trans f.top,fun x => (e.proj x).trans ?_⟩
  rw [e.top]
  exact f.proj x

theorem atCoord (e : Through T u j k) (i : M) (l : le i u) :
    T.action j i = T.action k i := by
  have a : le (T.action j i) (T.action j u) := T.act_mono l
  have b : le (T.action k i) (T.action j u) := by rw [e.top]; exact T.act_mono l
  exact (e.proj (pow (num 2) i)).valEq (T.action_bound j u) a b

theorem cut (e : Through T u j k) (l : le d u) : Through T d j k :=
  ⟨e.atCoord d l,fun x => (e.proj x).down (T.action_bound j u) (T.act_mono l)⟩

theorem equal (law : ∀ x, T.star j x = T.star k x) (u : M) : Through T u j k := by
  refine ⟨?_,fun x => ?_⟩
  · exact congrArg (val2 s) (law (pow (num 2) u))
  rw [law]
  exact Residue.self ..

theorem compose (e : Through T u j k) (f : Through T (T.action j u) p q)
    (g : Compose T p j a) (m : Compose T q k b) : Through T u a b := by
  refine ⟨?_,fun x => ?_⟩
  · rw [g.action,m.action,← e.top,f.top]
  rw [g.law,m.law,g.action]
  exact ((e.proj x).move (T.action_bound j u) p).trans (f.proj _)

theorem after (e : Through T u j k) (g : Compose T p j a) (m : Compose T p k b) :
    Through T u a b :=
  e.compose (self ..) g m

theorem before (f : Through T (T.action j u) p q)
    (g : Compose T p j a) (m : Compose T q j b) : Through T u a b :=
  (self ..).compose f g m

/-- The graph of p on d is indexed by a support containing d and p(d).
At a moved support the new operator is j*p, including on arguments
which are absent from the range of j. -/
theorem lift (e : Through T u j k) (ld : le d u) (lp : le (T.action p d) u) :
    Through T (T.action j d) (T.star j p) (T.star k p) := by
  refine ⟨?_,fun x => ?_⟩
  · rw [T.act_intertwine,e.atCoord d ld,T.act_intertwine,e.atCoord _ lp]
  rw [T.act_intertwine]
  exact ((e.cut lp).proj p).applyRow x

theorem zeroRight (g : Compose T j (num 0) k) (u : M) : Through T u k j := by
  apply equal
  intro x
  rw [g.law,T.ld,T.zero,T.unit (T.star_lt ..)]

theorem zeroLeft (g : Compose T (num 0) j k) (u : M) : Through T u k j := by
  apply equal
  intro x
  rw [g.law,T.unit (T.star_lt ..)]

theorem ofFixed (r : Row T (S u) j) (small : le u s) : Through T u j (num 0) := by
  have hi := r.fix u (lt_succ_self u)
  have lo : le u (val2 s j) := (T.fixed_iff small).mp
    (fun i e => r.fix _ (lt_trans e (lt_succ_self _)))
  refine ⟨hi.trans (T.atZero small).symm,fun x => ?_⟩
  rw [hi]
  intro a ha
  rw [Residue.erase ha lo,T.ld a (num 0),T.zero,T.unit (T.star_lt ..)]

end Through
#print axioms Through.compose
#print axioms Through.lift
end LTF.TOP3.Command
