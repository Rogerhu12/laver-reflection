import LTF.LA34.Copies

/-! A04 without a formation hypothesis. Transport one premise diagram
to every update by using a distinct length interval for each source
valuation. All quantification is over the PA model. -/
namespace LTF.LA34
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]
set_option maxHeartbeats 1200000

private theorem copied {D : M → Prop} {L B e r b k p s g h c u v : M}
    (one : D (num 1)) (big : lt (num 1) k) (diagram : Diagram D k p s)
    (hp : lt p L) (large : lt (num 1) B) (hb : lt b B)
    (seen : Cloned L B e r p g) (yes : Cloned L B e r s h)
    (m : mark p c u) (t : Copy L B e u v) :
    Atoms h c v ∧ Connectives g h c v ∧ Binders D b g h c v := by
  obtain ⟨atoms,prop,bind⟩ := diagram c u m
  have root := yes.atCopy t c
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact ⟨fun eq pos => (atoms i j).1 eq (root.mp pos),
      fun eq pos => (atoms i j).2 eq (root.mp pos)⟩
  · intro x
    constructor
    · intro eq
      obtain ⟨mx,sign⟩ := (prop x).1 eq
      exact ⟨(seen.atCopy t x).mpr mx,root.trans
        (sign.trans (not_congr (yes.atCopy t x).symm))⟩
    · intro y eq
      obtain ⟨mx,my,sign⟩ := (prop x).2 y eq
      exact ⟨(seen.atCopy t x).mpr mx,(seen.atCopy t y).mpr my,
        root.trans (sign.trans (imp_congr (yes.atCopy t x).symm (yes.atCopy t y).symm))⟩
  · intro i y eq
    have small := lt_trans (markSmall m).1 hp
    rw [eq] at small
    have hi := lt_trans (leftSmall 4 i y) small
    have rule := bind i y eq
    constructor
    · intro pos x hx _
      obtain ⟨w,_,mw,sw⟩ := rule.1 (root.mp pos) (num 1) big one
      obtain ⟨z,upd,tz⟩ := t.advance large hi (lt_trans hx hb) w
      exact ⟨z,upd,(seen.atCopy tz y).mpr mw,(yes.atCopy tz y).mpr sw⟩
    · intro no
      obtain ⟨_,_,w,_,mw,sw⟩ := rule.2 (fun pos => no (root.mpr pos))
      obtain ⟨z,upd,tz⟩ := t.advance large hi large w
      exact ⟨num 1,one,z,upd,(seen.atCopy tz y).mpr mw,
        fun pos => sw ((yes.atCopy tz y).mp pos)⟩

private theorem rootRule {D : M → Prop} {L B e b p s g h i a : M}
    (box : Box L B e) (hi : lt i L) (large : lt (num 1) B) (hb : lt b B)
    (seen : Cloned L B e (binaryCode 4 i a) p g)
    (yes : Cloned L B e (binaryCode 4 i a) s h)
    (mp : mark p a e) (ms : mark s a e) :
    Atoms h (binaryCode 4 i a) e ∧ Connectives g h (binaryCode 4 i a) e ∧
      Binders D b g h (binaryCode 4 i a) e := by
  have pos := (yes (binaryCode 4 i a) e).mpr (.inl ⟨rfl,rfl⟩)
  refine ⟨?_,?_,?_⟩
  · intro j l
    constructor
    · intro eq
      have : 4 = 0 := num_inj.mp (pair_inj eq).1
      contradiction
    · intro eq
      have : 4 = 1 := num_inj.mp (pair_inj eq).1
      contradiction
  · intro x
    constructor
    · intro eq
      have : 4 = 2 := num_inj.mp (pair_inj eq).1
      contradiction
    · intro y eq
      have : 4 = 3 := num_inj.mp (pair_inj eq).1
      contradiction
  · intro j y eq
    obtain ⟨hij,tail⟩ := pair_inj (pair_inj eq).2
    have hay := (pair_inj tail).1
    subst j
    subst y
    refine ⟨?_,fun no => (no pos).elim⟩
    intro _ x hx _
    obtain ⟨v,upd,t⟩ := copyFromRoot box large hi (lt_trans hx hb) e
    exact ⟨v,upd,(seen.atCopy t a).mpr mp,(yes.atCopy t a).mpr ms⟩

/-- The checked premise is used only at the initial legal valuation.
The diagram is copied across a bounded set of actual list codes, using
the empty similarity relation to transfer atomic signs. -/
theorem universal {D : M → Prop} {a : M} (i : M) (one : D (num 1))
    (premise : ValidAt D a) : ValidAt D (binaryCode 4 i a) := by
  intro e legal b
  obtain ⟨k,_,big⟩ := larger b
  obtain ⟨p,s,mp,ms,d⟩ := premise e legal k
  let L := pair e (pair i p)
  have he : lt e L := fst_lt_pair _ _
  have hi : lt i L := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
  have hp : lt p L := lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _)
  obtain ⟨B,h,large⟩ := larger (pair e b)
  have hb := lt_trans (snd_lt_pair _ _) h
  have box := box_root he (lt_trans (fst_lt_pair _ _) h)
  let r := binaryCode 4 i a
  obtain ⟨g,seen⟩ := clone L B e r p
  obtain ⟨u,yes⟩ := clone L B e r s
  refine ⟨g,u,(seen r e).mpr (.inl ⟨rfl,rfl⟩),(yes r e).mpr (.inl ⟨rfl,rfl⟩),?_⟩
  intro c v visit
  rcases (seen c v).mp visit with ⟨eq,ev⟩|⟨z,m,t⟩
  · rw [eq,ev]
    exact rootRule box hi large hb seen yes mp ms
  · exact copied one big d hp large hb seen yes m t

#print axioms universal
end LTF.LA34
