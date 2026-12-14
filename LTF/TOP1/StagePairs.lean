import LTF.TOP1.StageLaws

/-! T1-R: actual Kuratowski pair witnesses in the rank-name candidate.
The witnesses are normal ordinal or bag rows, not arithmetic pairs
substituted for set pairs. In particular these are usable as entries
of a proposed transfinite rank history. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

def DoubleRow (a b y : M) :=
  RowShape y ∧ ∀ x, StageMember x y ↔ x = a ∨ x = b

theorem doubleRowExists {a b : M} (ha : Typed a) (hb : Typed b) :
    ∃ y, Typed y ∧ DoubleRow a b y := by
  let B := S (add a b)
  have da : lt a B := lt_of_le_of_lt (le_add_right _ _) (lt_succ_self _)
  have db : lt b B := lt_of_le_of_lt (le_add_left _ _) (lt_succ_self _)
  have d : Definable (fun x : M => x = a ∨ x = b) := by definable
  obtain ⟨y,h⟩ := boundedRow d B
    (fun _ e => e.elim (fun h => h.symm ▸ da) (fun h => h.symm ▸ db))
    (fun _ e => e.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb))
  rcases h with ⟨ty,j,rfl,h⟩ | ⟨ty,s,rfl,h⟩
  · exact ⟨_,ty,.inl ⟨_,_,rfl⟩,fun x => ordinalMember.trans (h x)⟩
  · exact ⟨_,ty,.inr (.inl ⟨_,rfl⟩),fun x => bagMember.trans (h x)⟩

/-- Exact rank of a doubleton, with the larger member rank specified.
Neither the cardinality nor the numerical size of a name is a rank. -/
theorem doubleRank {a b y u i k : M}
    (ha : Value Typed Seed a u) (hb : Value Typed Seed b (ord i k))
    (le : LeCode u (ord i k)) (hy : Typed y) (row : DoubleRow a b y) :
    Value Typed Seed y (ord i (S k)) := by
  obtain ⟨v,hv⟩ := rankTotal hy
  obtain ⟨small,cofinal⟩ := rowRanks hv row.1
  have ow : OrdCode (ord i (S k)) := ⟨i,S k,rfl⟩
  have step : NextCode (ord i k) (ord i (S k)) := ⟨i,k,rfl,rfl⟩
  rcases compare (valueOrd hv) ow with e | vsmall | vlarge
  · exact e ▸ hv
  · obtain ⟨w,hw,wv⟩ := small b ((row.2 b).mpr (.inr rfl))
    rw [rankUnique hw hb] at wv
    rcases (nextView step (valueOrd hv)).mp vsmall with e | vm
    · rw [e] at wv
      exact (Names.irrefl_ord i k wv).elim
    · exact (Names.irrefl_ord i k (Names.transOrd vm wv)).elim
  · obtain ⟨x,w,hx,hw,wl⟩ := cofinal (ord i (S k)) ow vlarge
    have below : LeCode w (ord i k) := by
      rcases (row.2 x).mp hx with rfl | rfl
      · rw [rankUnique hw ha]
        exact le
      · exact .inl (rankUnique hw hb)
    have strict : mem w (ord i (S k)) := (nextView step (valueOrd hw)).mpr below
    rcases wl with e | h
    · rw [← e] at strict
      exact (Names.irrefl_ord i (S k) strict).elim
    · exact (Names.irrefl_ord i (S k) (Names.transOrd strict h)).elim

def PairRow (a b p : M) :=
  ∃ u v, DoubleRow a a u ∧ DoubleRow a b v ∧ DoubleRow u v p

/-- Construct the pair and its precise rank on the same witnesses. -/
theorem pairRowRank {a b u i k : M}
    (ha : Value Typed Seed a u) (hb : Value Typed Seed b (ord i k))
    (le : LeCode u (ord i k)) :
    ∃ p, PairRow a b p ∧ Value Typed Seed p (ord i (S (S k))) := by
  obtain ⟨x,tx,rx⟩ := doubleRowExists (valueDomain ha) (valueDomain ha)
  obtain ⟨y,ty,ry⟩ := doubleRowExists (valueDomain ha) (valueDomain hb)
  obtain ⟨p,tp,rp⟩ := doubleRowExists tx ty
  have vy := doubleRank ha hb le ty ry
  exact ⟨p,⟨x,y,rx,ry,rp⟩,by
    obtain ⟨j,l,e⟩ := valueOrd ha
    have aa : Value Typed Seed a (ord j l) := e ▸ ha
    have xx := doubleRank aa aa (.inl rfl) tx rx
    have comp : LeCode (ord j (S l)) (ord i (S k)) := by
      rcases le with h | h
      · obtain ⟨rfl,rfl⟩ := Names.ord_inj (e.symm.trans h)
        exact .inl rfl
      · rw [e] at h
        rcases Names.comparable.mp h with h | ⟨h,hk⟩
        · exact .inr (Names.comparable.mpr (.inl h))
        · exact .inr (Names.comparable.mpr (.inr ⟨h,succ_lt_succ hk⟩))
    exact doubleRank xx vy comp tp rp⟩

#print axioms doubleRowExists
#print axioms doubleRank
#print axioms pairRowRank
end LTF.TOP1.RankNames
