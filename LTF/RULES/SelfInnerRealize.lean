import LTF.RULES.SelfInnerSupport

/-! A table can match the actual truth of finitely many fixed
standard subformulas and satisfy every internal self law. Real
positive universal marks use persistent saturation; prescribed true
standard universals use actual truth of their bodies. -/
namespace LTF.RULES.SelfInner.Sound
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open Free.Sound (leaves evaluate insertAll Agrees)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s c e cut t : M}

def Reflects (a : B.Fm) (θ : Nat → Obj h) (e : M) :=
  (Positive (names h) (chart selector) (num a.code) e → B.Fm.Holds rel θ a) ∧
  (Negative (names h) (chart selector) (num a.code) e → ¬ B.Fm.Holds rel θ a)

private theorem choose (p s k e t : M)
    (leaf : mark p k e ∨ mark s k e → Free.Leaf k)
    (separate : mark p k e → ¬ mark s k e) :
    ∃ P, Free.Legal p s k e t P ∧
      ∀ i y, k = atom 4 i y → P → mark p k e := by
  by_cases universal : ∃ i y, k = atom 4 i y
  · obtain ⟨i,y,rfl⟩ := universal
    exact ⟨mark p (atom 4 i y) e,
      Free.leafLegal ⟨i,y,.inr (.inr rfl)⟩ id (fun no yes => separate yes no),
      fun _ _ _ hit => hit⟩
  · obtain ⟨P,legal⟩ := Free.chooseBit leaf separate t
    exact ⟨P,legal,fun i y eq _ => (universal ⟨i,y,eq⟩).elim⟩

theorem realize (a : B.Fm) (θ : Nat → Obj h)
    (live : Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e)
    (readings : ∀ q ∈ rich a, Reflects q θ e) :
    ∃ t, Compatible p s (S (num a.code)) e t ∧
      (bit t (num a.code) ↔ B.Fm.Holds rel θ a) := by
  let cut : M := S (num a.code)
  obtain ⟨r,d,large,keep,closed⟩ := selfSaturated live admitted cut
  have agrees (q : B.Fm) (member : q ∈ rich a) : Agrees r d e θ q :=
    ⟨fun hit => (readings q member).1 (large.positive (byPositive hit)),
      fun hit => (readings q member).2 (large.negative (byNegative hit))⟩
  obtain ⟨u,hu⟩ := insertAll e r (rich a) (B.Fm.Holds rel θ)
  obtain ⟨v,hv⟩ := insertAll e d (rich a) (fun q => ¬ B.Fm.Holds rel θ q)
  have leaf (k : M) (hit : mark u k e ∨ mark v k e) : Free.Leaf k := by
    rw [hu,hv] at hit
    rcases hit with (old|⟨q,member,rfl,_⟩)|(old|⟨q,member,rfl,_⟩)
    · exact large.leaf (.inl old)
    · exact richLeaf a q member
    · exact large.leaf (.inr old)
    · exact richLeaf a q member
  have separate (k : M) (yes : mark u k e) (no : mark v k e) : False := by
    rw [hu] at yes
    rw [hv] at no
    rcases yes with old | ⟨q,member,rfl,truth⟩
    · rcases no with bad | ⟨q,member,rfl,falsehood⟩
      · exact large.separate admitted old bad
      · exact falsehood ((agrees q member).1 old)
    · rcases no with old | ⟨z,_,eq,falsehood⟩
      · exact (agrees q member).2 old truth
      · obtain rfl := B.Fm.code_inj.mp (num_inj.mp eq)
        exact falsehood truth
  have forget {k z : M} (table : Compatible u v k e z) : Compatible r d k e z := by
    refine ⟨⟨table.1.1,?_⟩,table.2⟩
    intro q small
    exact ⟨fun hit => (table.1.2 q small).1 ((hu q).mpr (.inl hit)),
      fun hit => (table.1.2 q small).2 ((hv q).mpr (.inl hit))⟩
  have truthAt {k z : M} (table : Free.Compatible u v k e z) :
      ∀ q ∈ rich a, lt (num q.code) k →
        (bit z (num q.code) ↔ B.Fm.Holds rel θ q) := by
    intro q member small
    have assertions := table.2 (num q.code) small
    by_cases truth : B.Fm.Holds rel θ q
    · exact iff_of_true
        (assertions.1 ((hu _).mpr (.inr ⟨q,member,rfl,truth⟩))) truth
    · exact iff_of_false
        (assertions.2 ((hv _).mpr (.inr ⟨q,member,rfl,truth⟩))) truth
  let R := fun k => le k cut → ∃ z, Compatible u v k e z
  have dp : Definable R := by
    unfold Definable R le Compatible Free.Compatible Free.Laws
      SelfExtension.Law negCode atom
    repeat' first
      | apply dp_mark
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_not
      | apply dp_and
      | apply dp_or
      | apply dp_imp
      | apply dp_iff
      | apply dp_all
      | apply dp_ex
  have build : R cut := by
    apply induction_on cut dp
    · intro _
      exact ⟨num 0,
        ⟨⟨fun k low => (not_lt_zero k low).elim,
            fun k low => (not_lt_zero k low).elim⟩,
          fun _ _ low _ => (not_lt_zero _ low).elim⟩⟩
    · intro k ih room
      have below : lt k cut := lt_of_lt_of_le (lt_succ_self k) room
      obtain ⟨z,prefixTable⟩ := ih (.inl below)
      obtain ⟨P,legal,guard⟩ := choose u v k e z (leaf k) (separate k)
      obtain ⟨w,full,old,top⟩ := Free.advance prefixTable.1 legal
      have lowerLaw : SelfExtension.Law k w := by
        intro i y small yes
        exact (old _ (lt_trans (Choice.rightSmall 4 i y) small)).mp
          (prefixTable.2 i y small ((old _ small).mpr yes))
      refine ⟨w,⟨full,?_⟩⟩
      intro i y small yes
      rcases lt_succ.mp small with low | eq
      · exact lowerLaw i y low yes
      · subst k
        have marked := guard i y rfl (top.mp yes)
        rcases (hu _).mp marked with original | ⟨q,member,code,truth⟩
        · have bodyTable : Compatible u v (S y) e w :=
            ⟨full.atCode (lt_trans (Choice.rightSmall 4 i y) (lt_succ_self _)),
              lowerLaw.restrict (succ_le_of_lt (Choice.rightSmall 4 i y))⟩
          exact (closed i y below original w (forget bodyTable)).mpr trivial
        · exact trueBody a q θ full (truthAt full) member code truth
            (lt_trans (Choice.rightSmall 4 i y) (lt_succ_self _))
  obtain ⟨z,full⟩ := build (le_refl _)
  have original := (forget full).pull keep
  refine ⟨z,original,evaluate a θ original.1 (lt_succ_self _) ?_⟩
  intro q member small
  exact truthAt full.1 q (narrow a q member) small

theorem fromReadings (a : B.Fm) (θ : Nat → Obj h)
    (admitted : Assignment.Admissible (names h) e)
    (readings : ∀ q ∈ rich a, Reflects q θ e) : Reflects a θ e := by
  constructor
  · intro positive
    obtain ⟨p,s,live,forced⟩ := positiveIff.mp positive
    obtain ⟨t,table,meaning⟩ := realize a θ live admitted readings
    exact meaning.mp ((forced t table).mpr trivial)
  · intro negative truth
    obtain ⟨p,s,live,forced⟩ := negativeIff.mp negative
    obtain ⟨t,table,meaning⟩ := realize a θ live admitted readings
    exact (forced t table).mp (meaning.mpr truth)

#print axioms realize
#print axioms fromReadings
end LTF.RULES.SelfInner.Sound
