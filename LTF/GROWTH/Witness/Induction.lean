import LTF.GROWTH.Witness.Trace

/-! Induction through the chosen input on the first quotient.
The least bad name is the same one in both calls to the minimum rule.
This avoids identifying the numeral readings of different samples. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOPQUOT (Kit Table ofTrial)
open LTF.DESCENT.Readout
open LTF.RULES.LongTrial.Number (origin block nextSlot)
open LTF.TOPJOIN (shift)
variable {M : Type} [Ops M] [IsPA M] {r : Obstruction M} {b i j k n m x y z u t : M} {V F : M → Prop}
  {D : Table M} {G : M → M → Prop}

theorem lowName (j : M) : lt j (leastName j) :=
  lt_trans (snd_lt_pair (num 10) j) (snd_lt_pair ..)

namespace Book
variable (B : Book D G r)

include B in
theorem inputInduction {P : D.Domain → Prop}
    (cut : LTF.G.Slice D.raw.mem (fun x => ¬ P x)) (base : P (D.cls origin))
    (step : ∀ i, D.R i block → D.R i source → P (D.cls i) → P (D.cls (nextSlot i))) :
    P (D.cls source) := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨y,all⟩ := cut (D.cls (nextSlot source))
  obtain ⟨j,rfl⟩ := D.rep y
  have bad (i : M) : D.R i j ↔ D.R i (nextSlot source) ∧ ¬ P (D.cls i) :=
    all (D.cls i)
  have row := B.arith.row _ B.input
  have hit : D.R source j :=
    (bad _).mpr ⟨(row _).mpr (.inr (D.equiv.refl _)),fail⟩
  obtain ⟨k,u,ha,hb,hs,hz,s,x,t,l,no,src,_,least⟩ :=
    B.four (leastName j) (nextSlot (prevName j)) source origin
  have hj := lt_trans (lowName _) ha
  have hp := Assemble.prev hb
  obtain ⟨r,m,a,va,vp,h,sm⟩ :=
    least j source x hj hs ha hp (src hs) (le_refl _) hit
  have badA := ((bad _).mp r).2
  rcases h with ⟨rfl,rfl⟩|rfl
  · have eq := (s.eq _ _ ha hz _ _ va (s.zero hz)).mpr rfl
    exact badA (by rw [D.eq_cls.mpr eq]; exact base)
  have pred : D.R (prevName j) source :=
    (s.ordered hp hs vp (src hs)).mpr (lt_of_lt_of_le (lt_succ_self _) sm)
  have member := (s.block _ hp).mpr ⟨a,vp⟩
  have prevOk : P (D.cls (prevName j)) := by
    apply Classical.byContradiction
    intro badP
    have inSet := (bad _).mpr ⟨(row _).mpr (.inl pred),badP⟩
    obtain ⟨_,m',_,v',_,_,lo⟩ :=
      least j _ a hj hp ha hp vp (le_trans (le_of_lt (lt_succ_self _)) sm) inSet
    rw [s.unique _ ha _ _ v' va] at lo
    exact not_lt_of_le lo (lt_succ_self _)
  have eq := (s.eq _ _ ha hb _ _ va (s.succ _ hp hb _ vp)).mpr rfl
  apply badA
  rw [D.eq_cls.mpr eq]
  exact step _ member pred prevOk

end Book
#print axioms Book.inputInduction
end LTF.GROWTH.Witness
