import LTF.H6.Atomic
import LTF.H6.Omega
import LTF.H6.FiniteGraph

/-!
# Equality and membership through the two Tarski tables

The necessity result works at any width, for every two slots of
any source assignment. We also construct the assignments witnessing
the one-name and two-name specializations.
-/
namespace LTF.H6.Atomic
open LTF.B.ArithGraph (Entry Pair Doubleton)
open LTF.H6.FiniteGraph (Maps FunctionOn)
variable {α : Type} {r : α → α → Prop} {n s t i j x y u v e V W F S T : α}

def Single (r : α → α → Prop) (f : α) :=
  ∀ i a b, Entry r f i a → Entry r f i b → a = b

theorem single (f : FunctionOn r s n) : Single r s := by
  intro k a b h g
  obtain ⟨w,hw,p⟩ := h
  obtain ⟨l,c,hl,q⟩ := f.1 w hw
  have eqs := G.op_unique (r := r) (p := w) (x := k) (y := a) (a := l) (b := c) p q
  obtain ⟨d,_,hd⟩ := f.2 l hl
  rw [eqs.1] at p g
  exact (hd a ⟨w,hw,p⟩).symm.trans (hd b g)

theorem evaluate {k : Nat} {P : α → α → Prop} {p : α} (g : Rule r k P n S s)
    (f : Single r s) (hi : r i n) (hj : r j n) (code : Node r k p i j)
    (hx : Entry r s i x) (hy : Entry r s j y) :
    Entry r S p s ↔ P x y := by
  rw [g _ _ _ ⟨hi,hj,code⟩]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    rwa [f _ _ _ ha hx,f _ _ _ hb hy] at h
  · exact fun h => ⟨x,y,hx,hy,h⟩

theorem transport_at (g : Transport r e n s t) (f : Single r s) (q : Single r e)
    (hi : r i n) (hx : Entry r s i x) (hu : Entry r e x u) : Entry r t i u := by
  obtain ⟨a,b,ha,hb,h⟩ := g i hi
  rw [f _ _ _ ha hx] at h
  rwa [q _ _ _ h hu] at hb

/-- Semantic consequences of all four pure-set formulas on the very
same objects. -/
structure Tables (r : α → α → Prop) (e n V W F S T : α) : Prop where
  generated : Generated r n F
  source : Table r n V S
  target : Table r n W T
  agree : Agree r e n V W F S T

theorem from_formulas {m : Nat} {θ : Nat → α} (e n V W F S T : Fin m)
    (lang : B.Fm.Holds r θ (B.EmbeddingFormula.language n F).body)
    (src : B.Fm.Holds r θ (B.EmbeddingFormula.tarski n V F S).body)
    (dst : B.Fm.Holds r θ (B.EmbeddingFormula.tarski n W F T).body)
    (ag : B.Fm.Holds r θ (B.EmbeddingFormula.agreement e n V W F S T).body) :
    Tables r (θ e) (θ n) (θ V) (θ W) (θ F) (θ S) (θ T) :=
  ⟨from_language _ _ lang,from_tarski _ _ _ _ src,from_tarski _ _ _ _ dst,
    (holds_agreement ..).mp ag⟩

theorem transfer (h : Tables r e n V W F S T) (q : Single r e) (f : Maps r s n V)
    (hi : r i n) (hj : r j n) (hx : Entry r s i x) (hy : Entry r s j y)
    (hu : Entry r e x u) (hv : Entry r e y v)
    {p a : α} (eqp : Node r 0 p i j) (mema : Node r 1 a i j) :
    (x = y ↔ u = v) ∧ (r x y ↔ r u v) := by
  obtain ⟨t,g,moved,agree⟩ := h.agree s f
  obtain ⟨eqS,memS⟩ := h.source s f
  obtain ⟨eqT,memT⟩ := h.target t g
  have ss := single f.1
  have tt := single g.1
  have tu := transport_at moved ss q hi hx hu
  have tv := transport_at moved ss q hj hy hv
  have pe := h.generated _ _ _ ⟨hi,hj,.inl eqp⟩
  have pa := h.generated _ _ _ ⟨hi,hj,.inr mema⟩
  exact ⟨(evaluate eqS ss hi hj eqp hx hy).symm.trans
    ((agree p pe).trans (evaluate eqT tt hi hj eqp tu tv)),
    (evaluate memS ss hi hj mema hx hy).symm.trans
    ((agree a pa).trans (evaluate memT tt hi hj mema tu tv))⟩

/-- One construction covers both arities. At arity one, i = j. -/
theorem assignment {p a : α} (D : Doubleton r n i j)
    (hp : Pair r p i x) (ha : Pair r a j y) (g : Doubleton r s p a)
    (same : i = j → x = y) (dx : r x V) (dy : r y V) :
    Maps r s n V ∧ Entry r s i x ∧ Entry r s j y := by
  have first : Entry r s i x := ⟨p,(g _).mpr (.inl rfl),hp⟩
  have last : Entry r s j y := ⟨a,(g _).mpr (.inr rfl),ha⟩
  have get (k b : α) (e : Entry r s k b) : (k = i ∧ b = x) ∨ (k = j ∧ b = y) := by
    obtain ⟨w,hw,pair⟩ := e
    rcases (g w).mp hw with l|l
    · rw [l] at pair
      exact .inl (G.op_unique (r := r) (p := p) pair hp)
    · rw [l] at pair
      exact .inr (G.op_unique (r := r) (p := a) pair ha)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,first,last⟩
  · intro w hw
    rcases (g w).mp hw with l|l
    · rw [l]
      exact ⟨i,x,(D _).mpr (.inl rfl),hp⟩
    · rw [l]
      exact ⟨j,y,(D _).mpr (.inr rfl),ha⟩
  · intro k hk
    rcases (D k).mp hk with l|l
    · rw [l]
      refine ⟨x,first,fun b hb => ?_⟩
      rcases get i b hb with q|q
      · exact q.2.symm
      · exact (same q.1).trans q.2.symm
    · rw [l]
      refine ⟨y,last,fun b hb => ?_⟩
      rcases get j b hb with q|q
      · exact (same q.1.symm).symm.trans q.2.symm
      · exact q.2.symm
  · intro k b hb
    rcases get k b hb with q|q
    · rw [q.2]
      exact dx
    · rw [q.2]
      exact dy

end LTF.H6.Atomic

namespace LTF.H6.Atomic
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair Doubleton)
open LTF.H6.FiniteGraph (Maps)
variable {M : Type} [Ops M] [IsPA M] {h : M}
variable {x y i j u v e n V W F A B' : Obj h}

theorem makePair (x y : Obj h) : ∃ p, Pair rel p x y := by
  obtain ⟨p,d,g⟩ := Names.orderedPair x.property y.property
  exact ⟨⟨p,d⟩,FiniteGraph.pairOf g⟩

theorem makeTwo (x y : Obj h) : ∃ p, Doubleton rel p x y := by
  obtain ⟨p,d,g⟩ := Names.doubleton x.property y.property
  exact ⟨⟨p,d⟩,FiniteGraph.double g⟩

theorem makeNode {k : Nat} (i j : Obj h) {t : Obj h} (ht : B.IsNum rel k t) :
    ∃ p, Node rel k p i j := by
  obtain ⟨d,pd⟩ := makePair i j
  obtain ⟨p,pp⟩ := makePair t d
  exact ⟨p,d,pd,t,ht,pp⟩

theorem oneAt (h : M) : B.IsNum rel 1 (Omega.numeral h (num 1)) := by
  rw [A.Model.numeral 0]
  exact ⟨_,Omega.zero h,Omega.step h (num 0)⟩

theorem singleDomain (h : M) : Doubleton rel (Omega.numeral h (num 1))
    (Omega.numeral h (num 0)) (Omega.numeral h (num 0)) := by
  intro z
  rw [A.Model.numeral 0,Omega.step h (num 0) z]
  constructor
  · rintro (no|eq)
    · exact (Omega.zero h z no).elim
    · exact .inl eq
  · exact fun p => .inr (p.elim id id)

theorem doubleDomain (h : M) : Doubleton rel (Omega.numeral h (num 2))
    (Omega.numeral h (num 0)) (Omega.numeral h (num 1)) := by
  intro z
  rw [A.Model.numeral 1,Omega.step h (num 1) z,singleDomain h z,or_self]

theorem small (d : Tables rel e n V W F A B') (q : Single rel e)
    (D : Doubleton rel n i j) (same : i = j → x = y)
    (dx : rel x V) (dy : rel y V) (hu : Entry rel e x u) (hv : Entry rel e y v) :
    (x = y ↔ u = v) ∧ (rel x y ↔ rel u v) := by
  obtain ⟨p,hp⟩ := makePair i x
  obtain ⟨a,ha⟩ := makePair j y
  obtain ⟨s,hs⟩ := makeTwo p a
  obtain ⟨f,hx,hy⟩ := assignment D hp ha hs same dx dy
  obtain ⟨_,eqp⟩ := makeNode i j (k := 0) (t := Omega.numeral h (num 0)) (Omega.zero h)
  obtain ⟨_,memq⟩ := makeNode i j (oneAt h)
  exact transfer d q f ((D _).mpr (.inl rfl)) ((D _).mpr (.inr rfl))
    hx hy hu hv eqp memq

theorem unary (d : Tables rel e (Omega.numeral h (num 1)) V W F A B')
    (q : Single rel e) (dx : rel x V) (hu : Entry rel e x u) :
    rel x x ↔ rel u u :=
  (small d q (singleDomain h) (fun _ => rfl) dx dx hu hu).2

theorem binary (d : Tables rel e (Omega.numeral h (num 2)) V W F A B')
    (q : Single rel e) (dx : rel x V) (dy : rel y V)
    (hu : Entry rel e x u) (hv : Entry rel e y v) :
    (x = y ↔ u = v) ∧ (rel x y ↔ rel u v) := by
  refine small d q (doubleDomain h) ?_ dx dy hu hv
  intro ne
  have eq : Names.ord (num 0 : M) (num 0) = Names.ord (num 0) (num 1) :=
    congrArg Subtype.val ne
  exact (lt_irrefl _ ((Names.ord_inj eq).2 ▸ (zero_lt_one (M := M)) :
    lt (num 1) (num 1))).elim

#print axioms transfer
#print axioms unary
#print axioms binary
end LTF.H6.Atomic
