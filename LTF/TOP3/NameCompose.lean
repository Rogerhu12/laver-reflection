import LTF.TOP3.NameArrow

/-! T3-R. A converse or a composite is witnessed by a *single*
internal certificate, including for a nonstandard source DAG. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}
variable {R U V : M → M → Prop}


theorem Matches.flip (h : Matches R a b) : Matches (fun y x => R x y) b a := ⟨h.2,h.1⟩

theorem Matches.comp (p : Matches R a b) (q : Matches U b c)
    (f : ∀ x y z, R x y → U y z → V x z) : Matches V a c := by
  constructor
  · intro x g
    obtain ⟨y,hy,r⟩ := p.1 _ g
    obtain ⟨z,hz,t⟩ := q.1 _ hy
    exact ⟨z,hz,f _ _ _ r t⟩
  · intro z g
    obtain ⟨y,hy,r⟩ := q.2 _ g
    obtain ⟨x,hx,t⟩ := p.2 _ hy
    exact ⟨x,hx,f _ _ _ t r⟩

variable [IsPA M]

private theorem transpose (c : M) : ∃ d, ∀ x y, mark d x y ↔ mark c y x := by
  let P := fun z => ∃ x y, z = pair x y ∧ mark c y x
  have dp : Definable P := by
    unfold P mark bit pair S
    definable
  obtain ⟨d,h,_⟩ := code_of dp (pair c c) (by
    rintro z ⟨x,y,rfl,e⟩
    exact pair_lt_pair (lt_trans (snd_lt_pair _ _) (bit_lt e))
      (lt_trans (fst_lt_pair _ _) (bit_lt e)))
  refine ⟨d,fun x y => (h _).trans ⟨?_,fun e => ⟨x,y,rfl,e⟩⟩⟩
  rintro ⟨a,b,g,e⟩
  obtain ⟨rfl,rfl⟩ := pair_inj g
  exact e

theorem Move.flip (p : Move R x y) : Move (fun y x => R x y) y x := by
  obtain ⟨c,g,e⟩ := p
  obtain ⟨d,h⟩ := transpose c
  refine ⟨d,?_,(h y x).mpr e⟩
  intro v u k
  rcases g u v ((h v u).mp k) with ⟨i,j,n,rfl,rfl,m⟩|⟨a,b,rfl,rfl,t,l,f⟩
  · exact .inl ⟨j,i,n,rfl,rfl,m⟩
  · exact .inr ⟨b,a,rfl,rfl,l,t,f.flip.mono fun x y => (h x y).mpr⟩

private theorem product (c d : M) :
    ∃ w, ∀ x z, mark w x z ↔ ∃ y, mark c x y ∧ mark d y z := by
  let P := fun r => ∃ x y z, r = pair x z ∧ mark c x y ∧ mark d y z
  have dp : Definable P := by
    unfold P mark bit pair S
    definable
  obtain ⟨w,h,_⟩ := code_of dp (pair c d) (by
    rintro r ⟨x,y,z,rfl,p,q⟩
    exact pair_lt_pair (lt_trans (fst_lt_pair _ _) (bit_lt p))
      (lt_trans (snd_lt_pair _ _) (bit_lt q)))
  refine ⟨w,fun x z => (h _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,y,b,g,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj g
    exact ⟨y,e⟩
  · rintro ⟨y,e⟩
    exact ⟨x,y,z,rfl,e⟩

theorem Move.comp (p : Move R x y) (q : Move U y z)
    (f : ∀ i j k, R i j → U j k → V i k) : Move V x z := by
  obtain ⟨c,g,e⟩ := p
  obtain ⟨d,h,t⟩ := q
  obtain ⟨w,k⟩ := product c d
  refine ⟨w,?_,(k x z).mpr ⟨y,e,t⟩⟩
  intro a b m
  obtain ⟨v,r,l⟩ := (k a b).mp m
  rcases g a v r with ⟨i,j,n,rfl,rfl,u⟩|⟨s,t,rfl,rfl,ns,_,p⟩
  · rcases h _ _ l with ⟨j',k',n',eq,rfl,v⟩|⟨_,_,eq,_⟩
    · obtain ⟨rfl,rfl⟩ := ord_inj eq
      exact .inl ⟨_,_,_,rfl,rfl,f _ _ _ u v⟩
    · exact (bag_ne_ord eq.symm).elim
  · rcases h _ _ l with ⟨_,_,_,eq,_⟩|⟨t',r',eq,rfl,_,nr,q⟩
    · exact (bag_ne_ord eq).elim
    obtain rfl := bag_inj eq
    exact .inr ⟨_,_,rfl,rfl,ns,nr,p.comp q fun x y z e l => (k x z).mpr ⟨y,e,l⟩⟩

#print axioms Move.flip
#print axioms Move.comp
end LTF.TOP3.Command.Names
