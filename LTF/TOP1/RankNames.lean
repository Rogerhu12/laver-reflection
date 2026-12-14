import LTF.TOP1.HeightUnique

/-! T1-R: enlarged rank-name syntax.

The ordinal and bag codes are unchanged. The old boundary and graph
tags now have structured parameters: a positive ordinal block and
offset specify an infinite rank cut or its complete rank history.
A graph tag with first component zero specifies the shift graph.
These are a new candidate carrier, not a redefinition of H6.Names
or an assertion that its old selected truth has been transported. -/
namespace LTF.TOP1.RankNames
open Laver.Arith LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag boundary graph)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M]

def stageTag (i k : M) := boundary (pair i k)
def historyTag (i k : M) := graph (pair i k)
def shiftTag (j : M) := graph (pair (num 0) j)

def Seed (x v : M) :=
  (∃ i k, x = ord i k ∧ v = ord i k) ∨
  (∃ i k, lt (num 0) i ∧ x = stageTag i k ∧ v = ord i k) ∨
  (∃ i k, lt (num 0) i ∧ x = historyTag i k ∧ v = ord i (S (S (S k)))) ∨
  (∃ j, lt (num 2) j ∧ x = shiftTag j ∧ v = ord (S j) (num 0))

def Rule (c x : M) :=
  (∃ v, Seed x v) ∨ ∃ s, x = bag s ∧ Names.normal s ∧
    ∀ z, bit s z → bit c z

def Valid (c : M) := ∀ x, bit c x → Rule c x
def Typed (x : M) := ∃ c, bit c x ∧ Valid c

theorem seedDef : Definable₂ (Seed (M := M)) := by
  unfold Seed stageTag historyTag shiftTag Names.ord Names.boundary Names.graph pair S
  definable

theorem normalDef : Definable (Names.normal (M := M)) := by
  let f : Form 1 := Names.Code.normalF (.var 0)
  have e : (fun ρ : Fin 1 → M => Names.normal (ρ 0)) = (fun ρ => sat ρ f) :=
    funext fun ρ => propext (Names.Code.sat_normal ρ (.var 0)).symm
  unfold Definable
  rw [e]
  exact Cutoff.dp_sat f (fun ρ => ρ) dt_var

theorem validDef : Definable (Valid (M := M)) := by
  have ds := seedDef (M := M)
  have dn := normalDef (M := M)
  unfold Valid Rule Names.bag bit pair S
  definable

theorem typedDef : Definable (Typed (M := M)) := by
  have dv := validDef (M := M)
  unfold Typed bit pair S
  definable

theorem ruleMono {c d x : M} (p : Rule c x)
    (inc : ∀ z, bit c z → bit d z) : Rule d x := by
  rcases p with a | ⟨s,e,n,children⟩
  · exact .inl a
  · exact .inr ⟨s,e,n,fun z h => inc z (children z h)⟩

theorem inspect {x : M} (p : Typed x) :
    (∃ v, Seed x v) ∨ ∃ s, x = bag s ∧ Names.normal s ∧
      ∀ z, bit s z → Typed z := by
  obtain ⟨c,m,v⟩ := p
  rcases v x m with e | ⟨s,h,n,children⟩
  · exact .inl e
  · exact .inr ⟨s,h,n,fun z b => ⟨c,children z b,v⟩⟩

theorem seedOrdinal {x v : M} (p : Seed x v) : OrdCode v := by
  rcases p with ⟨i,k,_,e⟩ | ⟨i,k,_,_,e⟩ | ⟨i,k,_,_,e⟩ | ⟨j,_,_,e⟩
  · exact ⟨i,k,e⟩
  · exact ⟨i,k,e⟩
  · exact ⟨i,S (S (S k)),e⟩
  · exact ⟨S j,num 0,e⟩

variable [IsPA M]

theorem seedDisjoint {x v : M} (p : Seed x v) (s : M) : x ≠ bag s := by
  intro eq
  rcases p with ⟨i,k,e,_⟩ | ⟨i,k,_,e,_⟩ | ⟨i,k,_,e,_⟩ | ⟨j,_,e,_⟩
  · exact Names.bag_ne_ord (eq.symm.trans e)
  · exact Names.bound_ne_bag (e.symm.trans eq)
  · exact Names.graph_ne_bag (e.symm.trans eq)
  · exact Names.graph_ne_bag (e.symm.trans eq)

theorem seedUnique {x v w : M} (p : Seed x v) (q : Seed x w) : v = w := by
  rcases p with ⟨i,k,rfl,rfl⟩ | ⟨i,k,pi,rfl,rfl⟩ |
    ⟨i,k,pi,rfl,rfl⟩ | ⟨j,pj,rfl,rfl⟩
  · rcases q with ⟨a,b,e,rfl⟩ | ⟨a,b,_,e,_⟩ |
      ⟨a,b,_,e,_⟩ | ⟨b,_,e,_⟩
    · exact e
    · exact (Names.bound_ne_ord e.symm).elim
    · exact (Names.graph_ne_ord e.symm).elim
    · exact (Names.graph_ne_ord e.symm).elim
  · rcases q with ⟨a,b,e,_⟩ | ⟨a,b,_,e,rfl⟩ |
      ⟨a,b,_,e,_⟩ | ⟨b,_,e,_⟩
    · exact (Names.bound_ne_ord e).elim
    · obtain ⟨rfl,rfl⟩ := pair_inj (Names.boundary_inj e)
      rfl
    · exact (Names.graph_ne_bound e.symm).elim
    · exact (Names.graph_ne_bound e.symm).elim
  · rcases q with ⟨a,b,e,_⟩ | ⟨a,b,_,e,_⟩ |
      ⟨a,b,_,e,rfl⟩ | ⟨b,_,e,_⟩
    · exact (Names.graph_ne_ord e).elim
    · exact (Names.graph_ne_bound e).elim
    · obtain ⟨rfl,rfl⟩ := pair_inj (Names.graph_inj e)
      rfl
    · have zero := (pair_inj (Names.graph_inj e)).1
      exact (lt_irrefl (num 0) (zero ▸ pi)).elim
  · rcases q with ⟨a,b,e,_⟩ | ⟨a,b,_,e,_⟩ |
      ⟨a,b,pa,e,_⟩ | ⟨b,_,e,rfl⟩
    · exact (Names.graph_ne_ord e).elim
    · exact (Names.graph_ne_bound e).elim
    · have zero := (pair_inj (Names.graph_inj e)).1
      exact (lt_irrefl (num 0) (zero.symm ▸ pa)).elim
    · have eq := (pair_inj (Names.graph_inj e)).2
      rw [eq]

theorem typedSeed {x v : M} (s : Seed x v) : Typed x := by
  obtain ⟨c,put,get⟩ := B.HeadCheck.table (P := fun z => z = x)
    (by definable) (S x)
  exact ⟨c,put x (lt_succ_self _) rfl,
    fun y h => (get y h).symm ▸ (.inl ⟨v,s⟩ : Rule c x)⟩

theorem merge {c d : M} (vc : Valid c) (vd : Valid d) :
    ∃ e, Valid e ∧ ∀ z, bit c z ∨ bit d z → bit e z := by
  let P := fun z => bit c z ∨ bit d z
  have dp : Definable P := by
    unfold P bit pair S
    definable
  obtain ⟨e,put,get⟩ := B.HeadCheck.table dp (add c d)
  have inc (z : M) (h : P z) : bit e z := by
    apply put z _ h
    exact h.elim (fun b => lt_of_lt_of_le (Names.bit_lt b) (le_add_right _ _))
      (fun b => lt_of_lt_of_le (Names.bit_lt b) (le_add_left _ _))
  refine ⟨e,?_,inc⟩
  intro x hx
  rcases get x hx with a | b
  · exact ruleMono (vc x a) (fun z hz => inc z (.inl hz))
  · exact ruleMono (vd x b) (fun z hz => inc z (.inr hz))

def Collected (s n : M) :=
  ∃ c, Valid c ∧ ∀ z, lt z n → bit s z → bit c z

private theorem collectDef (s : M) : Definable (Collected s) := by
  have dv := validDef (M := M)
  unfold Collected bit pair S
  definable

theorem collect (s n : M) (ok : ∀ z, bit s z → Typed z) : Collected s n := by
  apply induction_on n (collectDef s)
  · exact ⟨num 0,fun z h => (not_lt_zero z (Names.bit_lt h)).elim,
      fun z l => (not_lt_zero z l).elim⟩
  · intro i ih
    obtain ⟨c,vc,hc⟩ := ih
    by_cases b : bit s i
    · obtain ⟨d,hi,vd⟩ := ok i b
      obtain ⟨e,ve,inc⟩ := merge vc vd
      refine ⟨e,ve,?_⟩
      intro z l bz
      rcases lt_succ.mp l with small | rfl
      · exact inc z (.inl (hc z small bz))
      · exact inc _ (.inr hi)
    · refine ⟨c,vc,?_⟩
      intro z l bz
      rcases lt_succ.mp l with small | rfl
      · exact hc z small bz
      · exact (b bz).elim

theorem typedBag {s : M} (normal : Names.normal s)
    (children : ∀ z, bit s z → Typed z) : Typed (bag s) := by
  obtain ⟨c,vc,hc⟩ := collect s s children
  let P := fun z => bit c z ∨ z = bag s
  have dp : Definable P := by
    unfold P Names.bag bit pair S
    definable
  obtain ⟨d,put,get⟩ := B.HeadCheck.table dp (add c (S (bag s)))
  have keep (z : M) (h : bit c z) : bit d z :=
    put z (lt_of_lt_of_le (Names.bit_lt h) (le_add_right _ _)) (.inl h)
  refine ⟨d,put _ (lt_of_lt_of_le (lt_succ_self _) (le_add_left _ _)) (.inr rfl),?_⟩
  intro x m
  rcases get x m with old | rfl
  · exact ruleMono (vc x old) keep
  · exact .inr ⟨s,rfl,normal,fun z b => keep z (hc z (Names.bit_lt b) b)⟩

theorem recipe : Recipe (Typed (M := M)) Seed where
  domainDef := typedDef
  seedDef := seedDef
  seedOrd := fun _ _ => seedOrdinal
  seedUnique := fun _ _ _ => seedUnique
  disjoint := fun _ _ s p => seedDisjoint p s
  cases := by
    intro x hx
    rcases inspect hx with s | ⟨c,e,_,h⟩
    · exact .inl s
    · exact .inr ⟨c,e,h⟩

theorem rankTotal {x : M} (p : Typed x) : ∃ v, Value Typed Seed x v :=
  valueTotal recipe p

theorem rankUnique {x v w : M} (p : Value Typed Seed x v)
    (q : Value Typed Seed x w) : v = w := valueUnique recipe p q

theorem rankDef : Definable₂ (Value (Typed (M := M)) Seed) := valueDef recipe

#print axioms typedBag
#print axioms recipe
#print axioms rankTotal
#print axioms rankUnique
#print axioms rankDef
end LTF.TOP1.RankNames
