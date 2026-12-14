import LTF.H6.Bounded
import LTF.H6.Join

/-! The entire finite cumulative hierarchy, including nonstandard
indices. Each new row ranges over all names in the ambient domain.
The temporary bit table will be replaced by a set of ordered pairs. -/
namespace LTF.H6.Rank
open LTF.A.Model
open LTF.H6.Names (domain mem)
open LTF.H6.FiniteGraph (FiniteName domainDef memDef)
variable {M : Type} [Ops M] {t h i n y : M}

def NextRow (D R : M → M → Prop) (h t i x : M) :=
  D x h ∧ ∃ j z, lt j i ∧ mark t j z ∧ ∀ u, R u x → R u z

def Rows (D R : M → M → Prop) (h n t : M) :=
  (∀ i y, mark t i y → lt i n ∧ D y h ∧ FiniteName y ∧
    ∀ x, R x y ↔ NextRow D R h t i x) ∧
  ∀ i, lt i n → ∃ y, mark t i y ∧ ∀ z, mark t i z → y = z

private theorem rowDefAux (D R : M → M → Prop) (dd : Definable₂ D) (dm : Definable₂ R)
    (h t i : M) : Definable (NextRow D R h t i) := by
  unfold NextRow mark bit pair S
  definable

private theorem rowsDefAux (D R : M → M → Prop) (dd : Definable₂ D) (dm : Definable₂ R)
    (h : M) : Definable (fun n => ∃ t, Rows D R h n t) := by
  unfold Rows NextRow FiniteName Names.ord Names.bag mark bit pair S
  definable

variable [IsPA M]

theorem buildRow (a : Rows domain mem h n t) :
    ∃ y, domain y h ∧ FiniteName y ∧ ∀ x, mem x y ↔ NextRow domain mem h t n x := by
  apply FiniteGraph.boundedFamily (n := t)
    (rowDefAux _ _ domainDef memDef _ _ _) (fun _ d => d.1)
  rintro x ⟨_,j,z,_,m,s⟩ u g
  have o := a.1 j z m
  exact lt_trans (FiniteGraph.lessOfFinite o.2.1 o.2.2.1 (s u g))
    (lt_trans (snd_lt_pair j z) (Names.bit_lt m))

theorem extendRows (a : Rows domain mem h n t) :
    ∃ s, Rows domain mem h (S n) s := by
  obtain ⟨v,dv,fv,ev⟩ := buildRow a
  obtain ⟨p,hp⟩ := Diagonal.singleton n v
  obtain ⟨s,e⟩ := Join.combine t p
  have view (j z) : mark s j z ↔ mark t j z ∨ j = n ∧ z = v := by rw [e,hp]
  have same (j z) (l : lt j n) : mark s j z ↔ mark t j z := by
    rw [view]
    exact ⟨fun g => g.elim id (fun g => (lt_irrefl n (g.1 ▸ l : lt n n)).elim),Or.inl⟩
  have eq (i) (u : le i n) (x) :
      NextRow domain mem h s i x ↔ NextRow domain mem h t i x := by
    apply and_congr_right
    intro _
    refine exists_congr fun j => exists_congr fun z => and_congr_right fun l => ?_
    exact and_congr (same _ _ (lt_of_lt_of_le l u)) Iff.rfl
  refine ⟨s,?_,?_⟩
  · intro i y g
    rcases (view i y).mp g with b|⟨rfl,rfl⟩
    · obtain ⟨l,d,f,k⟩ := a.1 _ _ b
      exact ⟨lt_succ.mpr (.inl l),d,f,fun x => (k x).trans (eq i (.inl l) x).symm⟩
    · exact ⟨lt_succ_self _,dv,fv,fun x => (ev x).trans (eq _ (.inr rfl) x).symm⟩
  · intro i l
    rcases lt_succ.mp l with b|rfl
    · obtain ⟨y,m,u⟩ := a.2 i b
      exact ⟨y,(same i y b).mpr m,fun z g => u z ((same i z b).mp g)⟩
    · refine ⟨v,(view _ _).mpr (.inr ⟨rfl,rfl⟩),fun z g => ?_⟩
      rcases (view _ _).mp g with m|k
      · exact (lt_irrefl _ (a.1 _ _ m).1).elim
      · exact k.2.symm

theorem rows (h n : M) : ∃ t, Rows domain mem h n t := by
  apply induction_on n (rowsDefAux _ _ domainDef memDef h)
  · exact ⟨num 0,fun i y g => (not_lt_zero _ (Names.bit_lt g)).elim,
      fun i l => (not_lt_zero _ l).elim⟩
  · rintro j ⟨t,a⟩
    exact extendRows a

#print axioms rows
end LTF.H6.Rank
