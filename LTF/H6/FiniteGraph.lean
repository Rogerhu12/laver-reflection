import LTF.H6.Semantics
import LTF.H6.Definability

/-!
# Internally finite graphs

The interval below n need not be externally finite. First collect one
certificate containing witnesses over the entire interval, by induction
on n. Then remove all unrelated members and normalize the resulting
set. In particular the empty graph is the empty ordinal.
-/
namespace LTF.H6.FiniteGraph
open Laver.Arith LTF.A.Model
open LTF.H6.Names (ord domain mem closedCert)
open LTF.H6.Names.Code (memF domF ruleF digit)
open LTF.B.ArithGraph (Doubleton Pair Entry)
variable {M : Type} [Ops M] {h n : M} {P : M → M → Prop}

theorem certDef : Definable₂ (closedCert (M := M)) := by
  apply defRel (.all (.imp (digit (.var 2) (.var 0))
    (ruleF (.var 1) (.var 2) (.var 0))))
  intro ρ
  simp only [sat,Names.Code.sat_digit,Names.Code.sat_rule,val]
  <;> rfl

def Col (h : M) (P : M → M → Prop) (n : M) :=
  (∀ i, lt i n → ∃ x, domain x h ∧ P i x) →
  ∃ c, closedCert h c ∧ ∀ i, lt i n → ∃ x, bit c x ∧ P i x

theorem colDef (h : M) (dp : Definable₂ P) : Definable (Col h P) := by
  have dc := certDef (M := M)
  have dd := domainDef (M := M)
  unfold Col bit pair S
  definable

variable [IsPA M]

theorem collect (h n : M) (dp : Definable₂ P) : Col h P n := by
  apply induction_on n (colDef h dp)
  · intro _
    obtain ⟨c,_,hc⟩ := Names.finite_dom (num 0) h
    exact ⟨c,hc,fun i hi => (not_lt_zero i hi).elim⟩
  · intro i ih ok
    obtain ⟨c,hc,hx⟩ := ih (fun j hj => ok j (lt_succ.mpr (.inl hj)))
    obtain ⟨w,⟨s,hw,hs⟩,pw⟩ := ok i (lt_succ_self _)
    obtain ⟨a,ha,inc⟩ := Names.glue (h := h) (s := c) (t := s) hc hs
    refine ⟨a,ha,fun j hj => ?_⟩
    rcases lt_succ.mp hj with small|rfl
    · obtain ⟨v,hv,pv⟩ := hx j small
      exact ⟨v,inc _ (.inl hv),pv⟩
    · exact ⟨w,inc _ (.inr hw),pw⟩

/-- Separation inside an arbitrary closed certificate. -/
theorem restrict {c : M} (dc : closedCert h c) {Q : M → Prop} (dq : Definable Q) :
    ∃ f, domain f h ∧ ∀ w, mem w f ↔ bit c w ∧ Q w := by
  let R := fun w => bit c w ∧ Q w
  have dr : Definable R := by
    unfold R bit pair S
    definable
  obtain ⟨s,hs,tight⟩ := Names.code_of dr c (fun _ hw => Names.bit_lt hw.1)
  by_cases o : ∃ i k, ∀ w, bit s w ↔ Names.predOf w i k
  · obtain ⟨i,k,eq⟩ := o
    obtain rfl := Names.bounded_pred (s := s) (i := i) (k := k)
      (fun z hz => Names.bit_lt ((eq z).mpr hz))
    exact ⟨_,Names.finite_dom k h,
      fun w => Names.mem_ord.trans ((eq w).symm.trans (hs w))⟩
  · exact ⟨Names.bag s,Names.addBag dc ⟨o,tight⟩ (fun w hb => ((hs w).mp hb).1),
      fun w => Names.mem_bag.trans (hs w)⟩

/-- The image contains a witness at every index, and every member
comes from an index in the requested interval. No choice function
outside the model is used. -/
theorem image (dp : Definable₂ P)
    (ok : ∀ i, lt i n → ∃ x, domain x h ∧ P i x) :
    ∃ f, domain f h ∧ (∀ i, lt i n → ∃ w, mem w f ∧ P i w) ∧
      ∀ w, mem w f → ∃ i, lt i n ∧ P i w := by
  obtain ⟨c,hc,t⟩ := collect h n dp ok
  have dq : Definable (fun w => ∃ i, lt i n ∧ P i w) := by definable
  obtain ⟨f,df,read⟩ := restrict hc dq
  refine ⟨f,df,fun i hi => ?_,fun w hw => ((read w).mp hw).2⟩
  obtain ⟨w,hw,pw⟩ := t i hi
  exact ⟨w,(read w).mpr ⟨hw,i,hi,pw⟩,pw⟩

def Row (P : M → M → Prop) (i w : M) :=
  ∃ y, P i y ∧ G.OP mem (ord (num 0) i) y w

omit [IsPA M] in
private theorem rowFor (R : M → M → Prop) (dm : Definable₂ R) (dp : Definable₂ P) :
    Definable₂ (fun i w => ∃ y, P i y ∧ G.OP R (ord (num 0) i) y w) := by
  unfold G.OP G.Double ord pair S
  definable

omit [IsPA M] in
theorem rowDef (dp : Definable₂ P) : Definable₂ (Row P) :=
  rowFor mem memDef dp

theorem graph (dp : Definable₂ P)
    (ok : ∀ i, lt i n → ∃ x, domain x h ∧ P i x) :
    ∃ f, domain f h ∧ (∀ i, lt i n → ∃ w, mem w f ∧ Row P i w) ∧
      ∀ w, mem w f → ∃ i, lt i n ∧ Row P i w := by
  apply image (rowDef dp)
  intro i hi
  obtain ⟨x,dx,px⟩ := ok i hi
  obtain ⟨w,dw,pw⟩ := Names.orderedPair (Names.finite_dom i h) dx
  exact ⟨w,dw,x,px,pw⟩

omit [IsPA M] in
theorem double {x y w : Obj h} (p : G.Double mem x.val y.val w.val) :
    Doubleton rel w x y := by
  intro z
  exact (p z.val).trans (or_congr
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩)

theorem pairOf {x y w : Obj h} (p : G.OP mem x.val y.val w.val) :
    Pair rel w x y := by
  obtain ⟨u,v,hu,hv,hw⟩ := p
  let a : Obj h := ⟨u,Names.initial w.property ((hw u).mpr (.inl rfl))⟩
  let b : Obj h := ⟨v,Names.initial w.property ((hw v).mpr (.inr rfl))⟩
  exact ⟨a,b,double hu,double hv,double hw⟩

/-- An ordered pair has no extra members outside the object domain.
This permits checking its complete raw graph by a PA formula. -/
theorem rawDouble {x y w : Obj h} (p : Doubleton rel w x y) :
    G.Double mem x.val y.val w.val := by
  intro z
  constructor
  · intro e
    let t : Obj h := ⟨z,Names.initial w.property e⟩
    exact ((p t).mp e).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · rintro (rfl|rfl)
    · exact (p x).mpr (.inl rfl)
    · exact (p y).mpr (.inr rfl)

theorem rawPair {x y w : Obj h} (p : Pair rel w x y) :
    G.OP mem x.val y.val w.val := by
  obtain ⟨u,v,hu,hv,hw⟩ := p
  exact ⟨u.val,v.val,rawDouble hu,rawDouble hv,rawDouble hw⟩

theorem read {x y f : Obj h} :
    Entry rel f x y ↔ G.Reads mem f.val x.val y.val := by
  constructor
  · rintro ⟨w,hw,p⟩
    exact ⟨w.val,hw,rawPair p⟩
  · rintro ⟨w,hw,p⟩
    exact ⟨⟨w,Names.initial f.property hw⟩,hw,pairOf p⟩

#print axioms graph
#print axioms read
end LTF.H6.FiniteGraph
