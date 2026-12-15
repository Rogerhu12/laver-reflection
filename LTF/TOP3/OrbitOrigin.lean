import LTF.TOP3.OrbitAtom

/-! Realization of the logic interface from one bounded domain with
a definable membership relation preserved by its row actions. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b X : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {m : M → M → M → Prop}

structure Membership (P : Slots T h M) (m : M → M → M → Prop) : Prop where
  graph : Definable₄ (fun u x y (_ : M) => m u x y)
  moved : ∀ {u x y j}, P.ok u x → P.ok u y → Row T h j → lt (T.action j u) s →
    m u x y → m (T.action j u) (P.push j x) (P.push j y)

theorem reflexive (L : Series T h H l) (p : Finite P b) (m : M → M → M → Prop)
    (d : M) : ReflexiveAt L (slots p d) (atom L d b m) d := by
  intro k hc i j x f
  have small : lt k d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) hc
  have ok : Good P d b (T.action j (L.col i (num 0))) x := f.2.2.2
  obtain ⟨w,hit⟩ := ok.get small
  exact (eqAtom ..).mpr ⟨w,hit,hit⟩

theorem covariance (L : Series T h H l) (p : Finite P b) (u : Membership P m)
    (hd : lt d H) : Atoms L (slots p d) (atom L d b m) d := by
  rintro c hc _ _ _ ⟨i,j,x,k,q,y,rfl,rfl,f,g,w,hw,eq,agree,_⟩ hit
  have b₁ : le (num 1) H := by
    rw [numeral 0]
    exact succ_le_of_lt (lt_of_le_of_lt (zero_le _) hd)
  have a := agree (num 0) zero_lt_one
  have small : lt (T.action w (T.action j (L.col i (num 0)))) s := by
    rw [show T.action w (T.action j (L.col i (num 0))) = _ from a]
    exact (g.front b₁).bound (zero_le _)
  have ok : Good P d b (T.action j (L.col i (num 0))) x := f.2.2.2
  have move {r z : M} (hx : At d b x r z) : At d b y r (P.push w z) := by
    rw [← eq]
    exact moved p ok hw small hx
  obtain ⟨i',j',x',e,test⟩ := hit
  obtain ⟨rfl,rfl,rfl⟩ := addr_inj e
  rcases test with ⟨v,z,r,rfl,m₁,m₂⟩|⟨v,z,_,r,s',rfl,⟨_,rfl⟩,m₁,m₂,edge⟩
  · exact (eqAtom ..).mpr ⟨_,move m₁,move m₂⟩
  · apply (memAtom _ _ _ _ _ _ _ _ _ g.2.1).mpr
    refine ⟨_,_,move m₁,move m₂,?_⟩
    have new := u.moved (ok.ok m₁) (ok.ok m₂) hw small edge
    unfold image at a
    rw [a] at new
    exact new

theorem tables (c : Chain T h H l X) (p : Finite P b) (u : Membership P m) (hd : lt d H) :
    ∃ v, Command.Good c.series (edit p d) (atom c.series d b m) v d ∧
      Logic d (Test.top (Point.frame c.series (slots p d)))
        (tests c.series (slots p d) v hd) (edit p d).under :=
  existsLogic c (liftFinite p d) (editDef p d) hd (atomDef c d b u.graph)
    (covariance _ p u hd) (reflexive _ p m d)

#print axioms tables
end LTF.TOP3.Command.Env
