import LTF.H6.LiftOrder

/-!
# Lifting ordered pairs and graph membership

A finite row can be a finite ordinal. Its other presentation is a
normal bag. We handle both presentations in each direction. In
particular, the two coordinates of a pair in the image are recovered
from the pair itself, without assuming surjectivity on the next level.
-/
namespace LTF.H6.Names
open LTF.A.Model

variable {M : Type} [Ops M] [IsPA M] {h x y u v c d p q j : M}

private theorem fixedPred {z k : M} (e : predOf z (num 0) k) : target z z := by
  obtain ⟨i,l,rfl,before⟩ := e
  obtain rfl := (before.resolve_left (not_lt_zero _)).1
  obtain ⟨w,a⟩ := target_total (ord (num 0) l)
  rw [(target_num a l).mp rfl] at a
  exact a

/-- A row transported from the source, including the case x = y. -/
theorem target_row (dp : domain p h) (r : target p q) (a : target x u) (b : target y v)
    (f : finiteRow x y p) : finiteRow u v q := by
  rcases f with ⟨k,rfl,eq⟩ | ⟨s,rfl,eq⟩
  · have hx := fixedPred ((eq x).mpr (.inl rfl))
    have hy := fixedPred ((eq y).mpr (.inr rfl))
    rw [target_unique a hx,target_unique b hy]
    exact .inl ⟨k,(target_num r k).mp rfl,eq⟩
  · obtain ⟨t,rfl⟩ := target_bag r dp
    refine .inr ⟨t,rfl,fun w => ?_⟩
    rw [← mem_bag,target_mem_bag r dp]
    constructor
    · rintro ⟨z,hz,z'⟩
      rcases (eq z).mp hz with rfl|rfl
      · exact .inl (target_unique z' a)
      · exact .inr (target_unique z' b)
    · rintro (rfl|rfl)
      · exact ⟨x,(eq _).mpr (.inl rfl),a⟩
      · exact ⟨y,(eq _).mpr (.inr rfl),b⟩

private theorem sourceOfBag {t : M} (dp : domain p h) (r : target p (bag t)) :
    ∃ s, p = bag s := by
  rcases inspect dp with ⟨i,k,rfl,_⟩|⟨i,rfl,_⟩|⟨s,rfl,_⟩|⟨i,rfl,_⟩
  · rcases target_ord r with ⟨_,_,_,e⟩|⟨_,e⟩
    · exact (bag_ne_ord e).elim
    · exact (bag_ne_ord e.symm).elim
  · exact (bound_ne_bag (target_bound r).symm).elim
  · exact ⟨s,rfl⟩
  · exact (graph_ne_bag (target_graph r).symm).elim

theorem source_row (dp : domain p h) (r : target p q) (f : finiteRow u v q) :
    ∃ x y, target x u ∧ target y v ∧ finiteRow x y p := by
  rcases f with ⟨k,rfl,eq⟩ | ⟨t,rfl,eq⟩
  · exact ⟨u,v,fixedPred ((eq u).mpr (.inl rfl)),fixedPred ((eq v).mpr (.inr rfl)),
      .inl ⟨k,(target_num r k).mpr rfl,eq⟩⟩
  · obtain ⟨s,rfl⟩ := sourceOfBag dp r
    have image (w : M) : w = u ∨ w = v ↔ ∃ z, bit s z ∧ target z w :=
      (eq w).symm.trans (mem_bag.symm.trans (target_mem_bag r dp w))
    obtain ⟨x,hx,a⟩ := (image u).mp (.inl rfl)
    obtain ⟨y,hy,b⟩ := (image v).mp (.inr rfl)
    refine ⟨x,y,a,b,.inr ⟨s,rfl,fun z => ?_⟩⟩
    constructor
    · intro hz
      obtain ⟨w,cw⟩ := target_total z
      rcases (image w).mpr ⟨z,hz,cw⟩ with e | e
      · rw [e] at cw
        exact .inl (target_injective cw a)
      · rw [e] at cw
        exact .inr (target_injective cw b)
    · rintro (rfl|rfl)
      · exact hx
      · exact hy

private theorem rowDomains (dp : domain p h) (f : finiteRow x y p) :
    domain x h ∧ domain y h :=
  ⟨initial dp ((unpackDouble f _).mpr (.inl rfl)),
    initial dp ((unpackDouble f _).mpr (.inr rfl))⟩

theorem target_pair (dp : domain p h) (r : target p q) (a : target x u) (b : target y v)
    (f : objectPair x y p) : objectPair u v q := by
  obtain ⟨w,z,l,k,t⟩ := f
  obtain ⟨dw,dz⟩ := rowDomains dp t
  obtain ⟨w',cw⟩ := target_total w
  obtain ⟨z',cz⟩ := target_total z
  exact ⟨w',z',target_row dw cw a a l,target_row dz cz a b k,target_row dp r cw cz t⟩

theorem source_pair (dp : domain p h) (r : target p q) (f : objectPair u v q) :
    ∃ x y, target x u ∧ target y v ∧ objectPair x y p := by
  obtain ⟨w',z',l,k,t⟩ := f
  obtain ⟨w,z,cw,cz,outer⟩ := source_row dp r t
  obtain ⟨dw,dz⟩ := rowDomains dp outer
  obtain ⟨x,x',a,a',left⟩ := source_row dw cw l
  obtain ⟨x'',y,a'',b,right⟩ := source_row dz cz k
  rw [target_injective a' a] at left
  rw [target_injective a'' a] at right
  exact ⟨x,y,a,b,w,z,left,right,outer⟩

/-- The image of the entry (x, j(x)) is (j(x), j(j(x))). Conversely,
recover x in the smaller domain and identify the middle coordinate by
injectivity. -/
theorem target_entry (r : target p q) (j : M) : entry p j ↔ entry q (S j) := by
  constructor
  · rintro ⟨dp,x,y,dx,a,f⟩
    obtain ⟨z,b⟩ := target_total y
    exact ⟨(target_iff r (S j)).mp dp,y,z,(target_iff a j).mp dx,b,
      target_pair dp r a b f⟩
  · rintro ⟨dq,u,v,du,b,f⟩
    have dp := (target_iff r (S j)).mpr dq
    obtain ⟨x,y,a,c,g⟩ := source_pair dp r f
    rw [target_injective c b] at g
    exact ⟨dp,x,u,(target_iff a j).mpr du,a,g⟩

theorem target_mem (dx : domain x h) (dy : domain y h) (a : target x u) (b : target y v) :
    mem x y ↔ mem u v := by
  rcases inspect dy with ⟨j,l,rfl,_⟩|⟨j,rfl,_⟩|⟨s,rfl,_⟩|⟨j,rfl,_⟩
  · exact target_member dx a b
  · rw [target_bound b,mem_bound,mem_bound]
    exact target_iff a j
  · rw [mem_bag,target_mem_bag b dy]
    refine ⟨fun hx => ⟨x,hx,a⟩,?_⟩
    rintro ⟨z,hz,c⟩
    rw [target_injective a c]
    exact hz
  · rw [target_graph b,mem_graph,mem_graph]
    exact target_entry a j

#print axioms target_pair
#print axioms source_pair
#print axioms target_entry
#print axioms target_mem
end LTF.H6.Names
