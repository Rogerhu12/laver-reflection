import LTF.TOP3.SyntaxEnv

/-! Projection and rejection under two different binder labels on the
same active row. The quantified domains and available heights coincide. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b x y r v a u : M}
  {T : Table s t} {P : Slots T h M} {R : M → M → Prop}
  {L : Series T h H l} {p : Finite P b} {U V : M → Prop}

theorem projectBoth (inj : PartialBijection R) (hx : lt x d) (hy : lt y d)
    (hit : R x y) (m : Matches L (slots p d) r (Coupled d b R) U V) :
    Matches L (slots p d) r (Coupled d b R)
      (Projected L (edit p d) r x U) (Projected L (edit p d) r y V) := by
  intro i j e f q g h
  constructor
  · rintro ⟨_,⟨n,t,a,z,l,rfl,c,k⟩,yes⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj l
    obtain ⟨w,ok,o,pair⟩ := updateBoth p inj h hx hy hit g.2.2.2 c.2.2.2 k
    have good := g.fill ok
    exact ⟨_,⟨_,_,_,_,rfl,rfl,good,o⟩,(m _ _ _ _ c good pair).mp yes⟩
  rintro ⟨_,⟨n,t,a,z,l,rfl,c,k⟩,yes⟩
  obtain ⟨rfl,rfl,rfl⟩ := addr_inj l
  have rev : PartialBijection (fun j i => R i j) := fun a b => (inj a b).symm
  obtain ⟨w,ok,o,pair⟩ := updateBoth p rev h.symm hy hx hit q.2.2.2 c.2.2.2 k
  have good := q.fill ok
  exact ⟨_,⟨_,_,_,_,rfl,rfl,good,o⟩,(m _ _ _ _ good c pair.symm).mpr yes⟩

theorem quantifyBoth {read : M → M → Prop}
    (g : Command.Good L (edit p d) read v d) (hd : lt d H)
    (inj : PartialBijection R) (hit : R x y)
    (f : lt (quant x a) d) (k : lt (quant y u) d)
    (m : Relates L (slots p d) v (Coupled d b R) a u) :
    Relates L (slots p d) v (Coupled d b R) (quant x a) (quant y u) := by
  have hx : lt x d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) f
  have hy : lt y d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) k
  have e : depth (quant x a) = depth (quant y u) := by rw [depthAll,depthAll,m.1]
  have l := le_of_lt (affordable hd f)
  have rank : le (S (depth a)) (depth (quant x a)) := by
    rw [depthAll]
    exact le_of_lt (lt_succ_self _)
  have c := coupledMove p d R
  have neg := Relates.negative g hd c (lt_trans (Height.sub ..) f)
    (lt_trans (Height.sub ..) k) m
  have proj := projectBoth inj hx hy hit neg
  have t := (proj.weaken l rank).denied l c
  refine ⟨e,t.same (fun h => g.atQuant f h) ?_⟩
  intro i j w h
  rw [e] at h ⊢
  rw [m.1]
  exact g.atQuant k h

#print axioms projectBoth
#print axioms quantifyBoth
end LTF.TOP3.Command.Env
