import LTF.TOP3.NameEntry
import LTF.TOP3.NameChart
import LTF.H6.FiniteGraph

/-! Build a normalized finite name for the complete graph of a
numerical operation on an arbitrary internal interval. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}

theorem opInj (g : G.OP mem x y z) (f : G.OP mem a b z) : x = a ∧ y = b := by
  have inter {x y : M} (e : G.OP mem x y z) (i : M) :
      (∀ j, mem j z → mem i j) ↔ i = x := by
    obtain ⟨u,v,hu,hv,k⟩ := e
    constructor
    · intro h
      exact ((hu i).mp (h u ((k u).mpr (.inl rfl)))).elim id id
    rintro rfl j hj
    rcases (k j).mp hj with rfl|rfl
    · exact (hu _).mpr (.inl rfl)
    exact (hv _).mpr (.inl rfl)
  have un {x y : M} (e : G.OP mem x y z) (i : M) :
      (∃ j, mem j z ∧ mem i j) ↔ i = x ∨ i = y := by
    obtain ⟨u,v,hu,hv,k⟩ := e
    constructor
    · rintro ⟨w,m,t⟩
      rcases (k w).mp m with rfl|rfl
      · exact .inl (((hu _).mp t).elim id id)
      exact (hv _).mp t
    exact fun h => ⟨v,(k _).mpr (.inr rfl),(hv _).mpr h⟩
  have e : x = a := (inter f x).mp ((inter g x).mpr rfl)
  subst a
  refine ⟨rfl,?_⟩
  rcases (un f y).mp ((un g y).mpr (.inr rfl)) with l|l
  · rcases (un g b).mp ((un f b).mpr (.inr rfl)) with t|t
    · exact l.trans t.symm
    exact t.symm
  exact l

def TableOf (F : M → M) (k c : M) :=
  (∀ i, le i k → G.Reads mem c (beta i) (beta (F i))) ∧
  ∀ w, mem w c → ∃ i, le i k ∧ G.OP mem (beta i) (beta (F i)) w

theorem TableOf.read (g : TableOf F k c) (e : G.Reads mem c (beta i) x) :
    x = beta (F i) := by
  obtain ⟨z,m,f⟩ := e
  obtain ⟨j,_,q⟩ := g.2 z m
  obtain ⟨l,b⟩ := opInj f q
  obtain rfl := (H6.Names.ord_inj l).2
  exact b

theorem pack {Q : M → Prop} (dp : Definable Q)
    (small : ∀ x, Q x → Depth u u x) :
    ∃ z, Depth (S u) (S u) z ∧ ∀ w, mem w z ↔ Q w := by
  obtain ⟨b,h⟩ := depthBound u u
  obtain ⟨s,r,t⟩ := H6.Names.code_of dp b (fun w q => h w (small w q))
  by_cases o : ∃ i k, ∀ x, bit s x ↔ H6.Names.predOf x i k
  · obtain ⟨i,k,a⟩ := o
    have e : ∀ w, mem w (ord i k) ↔ Q w :=
      fun w => H6.Names.mem_ord.trans ((a w).symm.trans (r w))
    have l : Bounded u (ord i k) := fun w p => small w ((e w).mp p)
    obtain rfl := l.finite
    have b : le k (width u) := by
      apply le_of_not_lt
      intro t
      exact fresh u (l _ (H6.Names.comparable.mpr (.inr ⟨rfl,t⟩)))
    exact ⟨_,ordFits _ (zero_lt_succ _) (fits_iff.mpr (lt_of_le_of_lt b (widthNext _))),e⟩
  refine ⟨_,bagDepth (lt_succ_self u) ⟨o,t⟩ ?_,fun w => H6.Names.mem_bag.trans (r w)⟩
  exact fun w p => (small w ((r w).mp p)).mono (le_of_lt (lt_succ_self u)) (le_refl _)

theorem opDepth (a : Depth u u x) (b : Depth u u y) :
    ∃ w, Depth (S (S u)) (S (S u)) w ∧ G.OP mem x y w := by
  obtain ⟨r,hr,f⟩ := pairing a a
  obtain ⟨t,ht,g⟩ := pairing a b
  obtain ⟨w,hw,h⟩ := pairing hr ht
  exact ⟨w,hw,r,t,f,g,h⟩

theorem buildTable (df : Definable₂ (fun i x => x = beta (F i)))
    (upper : Depth u u (beta k))
    (outputs : ∀ i, le i k → Depth u u (beta (F i))) :
    ∃ c, Depth (S (S (S u))) (S (S (S u))) c ∧ TableOf F k c := by
  let U := S (S u)
  let P := fun i x => x = beta (F i)
  let Q := fun z => Depth U U z ∧ ∃ i, le i k ∧ H6.FiniteGraph.Row P i z
  have dr := H6.FiniteGraph.rowDef (P := P) df
  have dd := depthDef U
  have dp : Definable Q := by
    unfold Definable Q le
    exact dp_and (app₂ dd (dt_const U) (dt_var 0))
      (dp_ex (dp_and (dp_or (dp_lt (dt_var 0) (dt_const k)) (dp_eq (dt_var 0) (dt_const k)))
        (app₂ dr (dt_var 0) (dt_var 1))))
  obtain ⟨c,h,e⟩ := pack dp (fun z t => t.1)
  refine ⟨c,h,?_,?_⟩
  · intro i l
    have w := upper.ordBound
    have a : Depth u u (beta i) :=
      ordFits _ w.1 (fits_iff.mpr (lt_of_le_of_lt l (fits_iff.mp w.2)))
    obtain ⟨z,t,row⟩ := opDepth a (outputs i l)
    exact ⟨z,(e z).mpr ⟨t,i,l,_,rfl,row⟩,row⟩
  intro w m
  obtain ⟨_,i,l,y,ey,q⟩ := (e w).mp m
  change y = beta (F i) at ey
  subst y
  exact ⟨i,l,q⟩

#print axioms buildTable
end LTF.TOP3.Command.Names.Recursion
