import LTF.TOP2.LanguageLocalCore

/-!
# Local graph, node and map formulas

A table S used in an entry test can be outside the rank. Only its
two arguments must be inside. Their pair then belongs to the rank.
For the maps test the graph itself is inside, which bounds every
entry and its two components even in the uniqueness clause.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (tag binary functionOn mapsTo)
open LTF.B.Fm (setAt)
open LTF.H6.Atomic (Tagged Node)
open LTF.H6.FiniteGraph (FunctionOn Maps)
variable {α : Type} {r : α → α → Prop} {W : α} {θ : Nat → α} {m : Nat}

private def Two (r : α → α → Prop) (W p x y : α) :=
  ∀ z : Point r W, r z.val p ↔ z.val = x ∨ z.val = y

private def Ordered (r : α → α → Prop) (W p x y : α) :=
  ∃ a b : Point r W, Two r W a.val x x ∧ Two r W b.val x y ∧ Two r W p a.val b.val

private def Has (r : α → α → Prop) (W s i x : α) :=
  ∃ p : Point r W, r p.val s ∧ Ordered r W p.val i x

private def Tag (r : α → α → Prop) (W : α) (k : Nat) (p a : α) :=
  ∃ t : Point r W, B.IsNum r k t.val ∧ Ordered r W p t.val a

private def Head (r : α → α → Prop) (W : α) (k : Nat) (p x y : α) :=
  ∃ a : Point r W, Ordered r W a.val x y ∧ Tag r W k p a.val

private def Graph (r : α → α → Prop) (W s n : α) :=
  (∀ p : Point r W, r p.val s →
    ∃ i x : Point r W, r i.val n ∧ Ordered r W p.val i.val x.val) ∧
  (∀ i : Point r W, r i.val n →
    ∃ x : Point r W, Has r W s i.val x.val ∧
      ∀ y : Point r W, Has r W s i.val y.val → x.val = y.val)

private theorem localTwo (p x y : Fin m) :
    Local r W θ (doubleton p x y).body ↔ Two r W (θ p) (θ x) (θ y) := by
  simp only [doubleton,local_univ,local_equiv,local_mem,local_disj,local_eq,
    read_new,read_old,Two]

private theorem localOrdered (p x y : Fin m) :
    Local r W θ (orderedPair p x y).body ↔ Ordered r W (θ p) (θ x) (θ y) := by
  simp only [orderedPair,local_ex,local_conj,localTwo,Ordered,u₂,read_new,read_old]

private theorem localHas (s i x : Fin m) :
    Local r W θ (entry s i x).body ↔ Has r W (θ s) (θ i) (θ x) := by
  simp only [entry,local_ex,local_conj,local_mem,localOrdered,Has,read_new,read_old]

private theorem localGraph (s n : Fin m) :
    Local r W θ (functionOn s n).body ↔ Graph r W (θ s) (θ n) := by
  change Local r W θ (conj
    (univ (arr (mem (fresh m) (u s))
      (existsF (existsF (conj (mem (u (fresh (m+1))) (u₃ n))
        (orderedPair (u₂ (fresh m)) (u (fresh (m+1))) (fresh (m+2))))))))
    (univ (arr (mem (fresh m) (u n))
      (existsF (conj (entry (u₂ s) (u (fresh m)) (fresh (m+1)))
        (univ (arr (entry (u₃ s) (u₂ (fresh m)) (fresh (m+2)))
          (eq (u (fresh (m+1))) (fresh (m+2)))))))))).body ↔ _
  simp only [local_conj,local_univ,local_arr,local_mem,local_ex,localOrdered,
    localHas,local_eq,u₃,u₂,read_new,read_old,Graph]

private theorem localMaps (s n V : Fin m) :
    Local r W θ (mapsTo s n V).body ↔ Graph r W (θ s) (θ n) ∧
      ∀ i x : Point r W, Has r W (θ s) i.val x.val → r x.val (θ V) := by
  change Local r W θ (conj (functionOn s n)
    (univ (univ (arr (entry (u₂ s) (u (fresh m)) (fresh (m+1)))
      (mem (fresh (m+1)) (u₂ V)))))).body ↔ _
  simp only [local_conj,localGraph,local_univ,local_arr,local_mem,localHas,u₂,read_new,read_old]

variable (d : Data r W)
include d

private theorem twoIff {p x y : α} (hp : r p W) (hx : r x W) (hy : r y W) :
    Two r W p x y ↔ Doubleton r p x y := by
  constructor
  · intro h z
    constructor
    · exact fun e => (h ⟨z,d.rank.closed p hp z e⟩).mp e
    · rintro (e|e)
      · subst z
        exact (h ⟨x,hx⟩).mpr (.inl rfl)
      · subst z
        exact (h ⟨y,hy⟩).mpr (.inr rfl)
  · exact fun h z => h z.val

private theorem orderedIff {p x y : α} (hp : r p W) (hx : r x W) (hy : r y W) :
    Ordered r W p x y ↔ Pair r p x y := by
  constructor
  · rintro ⟨a,b,s,t,h⟩
    exact ⟨a.val,b.val,(twoIff d a.property hx hx).mp s,
      (twoIff d b.property hx hy).mp t,(twoIff d hp a.property b.property).mp h⟩
  · rintro ⟨a,b,s,t,h⟩
    have aw := d.rank.doubleton hx hx s
    have bw := d.rank.doubleton hx hy t
    exact ⟨⟨a,aw⟩,⟨b,bw⟩,(twoIff d aw hx hx).mpr s,
      (twoIff d bw hx hy).mpr t,(twoIff d hp aw bw).mpr h⟩

private theorem hasIff {s i x : α} (hi : r i W) (hx : r x W) :
    Has r W s i x ↔ Entry r s i x := by
  constructor
  · rintro ⟨p,ps,h⟩
    exact ⟨p.val,ps,(orderedIff d p.property hi hx).mp h⟩
  · rintro ⟨p,ps,h⟩
    have pw := d.rank.pair hi hx h
    exact ⟨⟨p,pw⟩,ps,(orderedIff d pw hi hx).mpr h⟩

theorem local_pair (p x y : Fin m) (hp : r (θ p) W) (hx : r (θ x) W) (hy : r (θ y) W) :
    Local r W θ (orderedPair p x y).body ↔ Pair r (θ p) (θ x) (θ y) :=
  (localOrdered p x y).trans (orderedIff d hp hx hy)

theorem local_entry (s i x : Fin m) (hi : r (θ i) W) (hx : r (θ x) W) :
    Local r W θ (entry s i x).body ↔ Entry r (θ s) (θ i) (θ x) :=
  (localHas s i x).trans (hasIff d hi hx)

private theorem localTag (k : Nat) (p a : Fin m) :
    Local r W θ (tag k p a).body ↔ Tag r W k (θ p) (θ a) := by
  change Local r W θ (existsF (conj (LTF.B.ArithGraph.numeral k (fresh m))
    (orderedPair (u p) (fresh m) (u a)))).body ↔ _
  rw [local_ex]
  apply exists_congr
  intro t
  have inside : r (setAt θ m t.val (fresh m)) W := by rw [read_new]; exact t.property
  rw [local_conj,local_numeral d k (fresh m) inside,localOrdered,read_new,read_old,read_old]

private theorem tagIff {p a : α} (k : Nat) (hp : r p W) (ha : r a W) :
    Tag r W k p a ↔ Tagged r k p a := by
  constructor
  · rintro ⟨t,n,h⟩
    exact ⟨t.val,n,(orderedIff d hp t.property ha).mp h⟩
  · rintro ⟨t,n,h⟩
    have tw := d.rank.numeral n
    exact ⟨⟨t,tw⟩,n,(orderedIff d hp tw ha).mpr h⟩

theorem local_tag (k : Nat) (p a : Fin m) (hp : r (θ p) W) (ha : r (θ a) W) :
    Local r W θ (tag k p a).body ↔ Tagged r k (θ p) (θ a) :=
  (localTag d k p a).trans (tagIff d k hp ha)

private theorem localHead (k : Nat) (p x y : Fin m) :
    Local r W θ (binary k p x y).body ↔ Head r W k (θ p) (θ x) (θ y) := by
  change Local r W θ (existsF (conj (orderedPair (fresh m) (u x) (u y))
    (tag k (u p) (fresh m)))).body ↔ _
  simp only [local_ex,local_conj,localOrdered,localTag d,read_new,read_old,Head]

theorem local_node (k : Nat) (p x y : Fin m)
    (hp : r (θ p) W) (hx : r (θ x) W) (hy : r (θ y) W) :
    Local r W θ (binary k p x y).body ↔ Node r k (θ p) (θ x) (θ y) := by
  apply (localHead d k p x y).trans
  constructor
  · rintro ⟨a,t,h⟩
    exact ⟨a.val,(orderedIff d a.property hx hy).mp t,(tagIff d k hp a.property).mp h⟩
  · rintro ⟨a,t,h⟩
    have aw := d.rank.pair hx hy t
    exact ⟨⟨a,aw⟩,(orderedIff d aw hx hy).mpr t,(tagIff d k hp aw).mpr h⟩

private theorem entriesBelow {s i x : α} (hs : r s W) (h : Entry r s i x) :
    r i W ∧ r x W := by
  obtain ⟨p,ps,pair⟩ := h
  exact d.components (d.rank.closed s hs p ps) pair

private theorem graphIff {s n : α} (hs : r s W) (hn : r n W) :
    Graph r W s n ↔ FunctionOn r s n := by
  constructor
  · rintro ⟨pairs,values⟩
    constructor
    · intro p ps
      have pw := d.rank.closed s hs p ps
      obtain ⟨i,x,hi,h⟩ := pairs ⟨p,pw⟩ ps
      exact ⟨i.val,x.val,hi,(orderedIff d pw i.property x.property).mp h⟩
    · intro i hi
      have iw := d.rank.closed n hn i hi
      obtain ⟨x,h,one⟩ := values ⟨i,iw⟩ hi
      refine ⟨x.val,(hasIff d iw x.property).mp h,fun y e => ?_⟩
      have yw := (entriesBelow d hs e).2
      exact one ⟨y,yw⟩ ((hasIff d iw yw).mpr e)
  · rintro ⟨pairs,values⟩
    constructor
    · intro p ps
      obtain ⟨i,x,hi,h⟩ := pairs p.val ps
      obtain ⟨iw,xw⟩ := d.components p.property h
      exact ⟨⟨i,iw⟩,⟨x,xw⟩,hi,(orderedIff d p.property iw xw).mpr h⟩
    · intro i hi
      obtain ⟨x,h,one⟩ := values i.val hi
      have xw := (entriesBelow d hs h).2
      exact ⟨⟨x,xw⟩,(hasIff d i.property xw).mpr h,
        fun y e => one y.val ((hasIff d i.property y.property).mp e)⟩

theorem local_maps (s n X : Fin m) (hs : r (θ s) W) (hn : r (θ n) W) (hX : θ X = W) :
    Local r W θ (mapsTo s n X).body ↔ Maps r (θ s) (θ n) W := by
  rw [localMaps,graphIff d hs hn,hX]
  exact ⟨fun h => ⟨h.1,fun _ _ e => (entriesBelow d hs e).2⟩,
    fun h => ⟨h.1,fun _ x _ => x.property⟩⟩

#print axioms local_pair
#print axioms local_entry
#print axioms local_tag
#print axioms local_node
#print axioms local_maps
end LTF.TOP2.RangeCut
