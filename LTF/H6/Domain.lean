import LTF.H6.Names
import LTF.B.HeadModel

namespace LTF.H6.Names
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M] {x y i k j l h s t c : M}

theorem rule_mono (d : ∀ x, bit c x → bit t x) (p : rule h c y) :
    rule h t y := by
  rcases p with a|a|⟨r,e,n,v⟩|a
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl ⟨r,e,n,fun z hz => d z (v z hz)⟩))
  · exact .inr (.inr (.inr a))

theorem inspect (d : domain x h) :
    (∃ i k, x = ord i k ∧ lt i (S (S h))) ∨
    (∃ j, x = boundary j ∧ lt j h) ∨
    (∃ s, x = bag s ∧ normal s ∧ ∀ z, bit s z → domain z h) ∨
    (∃ j, x = graph j ∧ lt (S j) h) := by
  obtain ⟨c,hx,g⟩ := d
  rcases g x hx with a|a|⟨r,e,n,v⟩|a
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl ⟨r,e,n,fun z hz => ⟨c,v z hz,g⟩⟩))
  · exact .inr (.inr (.inr a))

variable [IsPA M]

theorem generate (p : ∀ c, rule h c x) : domain x h := by
  obtain ⟨a,put,get⟩ := B.HeadCheck.table (P := fun z => z = x) (by definable) (S x)
  exact ⟨a,put x (lt_succ_self _) rfl,fun y e => (get y e).symm ▸ p a⟩

theorem ord_dom (hi : lt i (S (S h))) : domain (ord i k) h :=
  generate fun _ => .inl ⟨_,_,rfl,hi⟩

theorem bound_dom (hi : lt i h) : domain (boundary i) h :=
  generate fun _ => .inr (.inl ⟨_,rfl,hi⟩)

theorem graph_dom (hi : lt (S i) h) : domain (graph i) h :=
  generate fun _ => .inr (.inr (.inr ⟨_,rfl,hi⟩))

theorem ord_iff : domain (ord i k) h ↔ lt i (S (S h)) := by
  refine ⟨fun p => ?_,ord_dom⟩
  rcases inspect p with ⟨a,b,e,u⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩
  · obtain ⟨rfl,rfl⟩ := ord_inj e
    exact u
  · exact (bound_ne_ord e.symm).elim
  · exact (bag_ne_ord e.symm).elim
  · exact (graph_ne_ord e.symm).elim

theorem bound_iff : domain (boundary i) h ↔ lt i h := by
  refine ⟨fun p => ?_,bound_dom⟩
  rcases inspect p with ⟨_,_,e,_⟩|⟨j,e,u⟩|⟨_,e,_⟩|⟨_,e,_⟩
  · exact (bound_ne_ord e).elim
  · obtain rfl := boundary_inj e
    exact u
  · exact (bound_ne_bag e).elim
  · exact (graph_ne_bound e.symm).elim

theorem finite_dom (k h : M) : domain (ord (num 0) k) h :=
  ord_dom (zero_lt_succ _)

theorem mono (p : domain x i) (q : le i j) : domain x j := by
  obtain ⟨a,hx,g⟩ := p
  refine ⟨a,hx,fun y hy => ?_⟩
  rcases g y hy with ⟨b,k,e,d⟩|⟨k,e,d⟩|d|⟨k,e,d⟩
  · refine .inl ⟨b,k,e,lt_of_lt_of_le d ?_⟩
    exact add_le_add_right (add_le_add_right q _) _
  · exact .inr (.inl ⟨k,e,lt_of_lt_of_le d q⟩)
  · exact .inr (.inr (.inl d))
  · exact .inr (.inr (.inr ⟨k,e,lt_of_lt_of_le d q⟩))

theorem inc (p : domain x h) : domain x (S h) :=
  mono p (.inl (lt_succ_self _))

theorem initial (p : domain y h) (e : mem x y) : domain x h := by
  rcases inspect p with ⟨a,b,rfl,d⟩|⟨a,rfl,d⟩|⟨a,rfl,_,g⟩|⟨a,rfl,d⟩
  · obtain ⟨u,v,rfl,w⟩ := mem_ord.mp e
    exact ord_dom (lt_of_le_of_lt (Or.imp_right (fun z => z.1) w) d)
  · exact mono (mem_bound.mp e) (.inl d)
  · exact g x (mem_bag.mp e)
  · exact mono (mem_graph.mp e).1 (.inl d)

theorem bit_lt (hy : bit s y) : lt y s := by
  obtain ⟨q,_,r,_,e⟩ := hy
  rw [e]
  exact lt_of_lt_of_le (fst_lt_pair _ _) (le_add_right _ _)

theorem least {P : M → Prop} (hp : Definable P) (w : M) (hw : P w) :
    ∃ a, P a ∧ ∀ b, lt b a → ¬ P b := by
  let R := fun z => (∃ a, lt a z ∧ P a) → ∃ a, P a ∧ ∀ b, lt b a → ¬ P b
  have dr : Definable R := by
    unfold R
    definable
  suffices ∀ z, R z from this (S w) ⟨w,lt_succ_self _,hw⟩
  intro z
  apply induction_on z dr
  · rintro ⟨a,d,_⟩
    exact (not_lt_zero a d).elim
  · intro i ih u
    by_cases f : ∃ a, lt a i ∧ P a
    · exact ih f
    obtain ⟨a,d,p⟩ := u
    rcases lt_succ.mp d with v|rfl
    · exact (f ⟨a,v,p⟩).elim
    · exact ⟨_,p,fun b hb pb => f ⟨b,hb,pb⟩⟩

theorem code_of {P : M → Prop} (dp : Definable P) (b : M)
    (small : ∀ x, P x → lt x b) :
    ∃ s, (∀ x, bit s x ↔ P x) ∧ ∀ t, lt t s → ¬ (∀ x, bit t x ↔ bit s x) := by
  obtain ⟨a,put,get⟩ := B.HeadCheck.table dp b
  let R := fun t : M => ∀ x, bit t x ↔ P x
  have dr : Definable R := by
    unfold R bit pair S
    definable
  obtain ⟨s,good,minimal⟩ := least dr a (fun x =>
    ⟨get x,fun p => put x (small _ p) p⟩)
  exact ⟨s,good,fun t ht eq => minimal t ht (fun x => (eq x).trans (good x))⟩

/-- A bounded row in the ordinal family is necessarily finite. -/
theorem bounded_pred (small : ∀ z, predOf z i k → lt z s) : i = num 0 := by
  rcases zero_le i with d|d
  · have z := small (ord (num 0) s) ⟨_,_,rfl,.inl d⟩
    exact (lt_asymm z (snd_lt_pair _ _)).elim
  · exact d.symm

def closedCert (h c : M) := ∀ x, bit c x → rule h c x

theorem glue (u : closedCert h s) (v : closedCert h t) :
    ∃ a, closedCert h a ∧ ∀ z, bit s z ∨ bit t z → bit a z := by
  let P := fun z => bit s z ∨ bit t z
  have dp : Definable P := by
    unfold P bit pair S
    definable
  obtain ⟨a,put,get⟩ := B.HeadCheck.table dp (add s t)
  have allBits (z) (e : P z) : bit a z := by
    refine put z ?_ e
    exact e.elim (fun d => lt_of_lt_of_le (bit_lt d) (le_add_right _ _))
      (fun d => lt_of_lt_of_le (bit_lt d) (le_add_left _ _))
  refine ⟨a,fun x hx => ?_,allBits⟩
  rcases get x hx with d|d
  · exact rule_mono (fun z hz => allBits z (.inl hz)) (u x d)
  · exact rule_mono (fun z hz => allBits z (.inr hz)) (v x d)

theorem addBag (u : closedCert h c) (n : normal s)
    (inside : ∀ z, bit s z → bit c z) : domain (bag s) h := by
  let P := fun z => bit c z ∨ z = bag s
  have dp : Definable P := by
    unfold P bag bit pair S
    definable
  obtain ⟨a,put,get⟩ := B.HeadCheck.table dp (add c (S (bag s)))
  have keep (z) (hz : bit c z) :=
    put z (lt_of_lt_of_le (bit_lt hz) (le_add_right _ _)) (.inl hz)
  refine ⟨a,put _ (lt_of_lt_of_le (lt_succ_self _) (le_add_left _ _)) (.inr rfl),
    fun z hz => ?_⟩
  rcases get z hz with d|d
  · exact rule_mono keep (u z d)
  · exact .inr (.inr (.inl ⟨_,d,n,fun w e => keep w (inside w e)⟩))

theorem codedDouble (dx : domain x h) (dy : domain y h) :
    ∃ z, domain z h ∧ finiteRow x y z := by
  let P := fun w => w = x ∨ w = y
  obtain ⟨a,ha,tight⟩ := code_of (P := P) (by unfold P; definable)
    (S (add x y)) (by
      rintro w (rfl|rfl)
      · exact lt_succ.mpr (le_add_right _ _)
      · exact lt_succ.mpr (le_add_left _ _))
  by_cases o : ∃ i k, ∀ w, bit a w ↔ predOf w i k
  · obtain ⟨i,k,eq⟩ := o
    obtain rfl := bounded_pred (s := a) (i := i) (k := k)
      (fun z hz => bit_lt ((eq z).mpr hz))
    exact ⟨_,finite_dom k h,.inl ⟨k,rfl,fun w => (eq w).symm.trans (ha w)⟩⟩
  · obtain ⟨c,hx,u⟩ := dx
    obtain ⟨d,hy,v⟩ := dy
    obtain ⟨e,g,incBits⟩ := glue (h := h) (s := c) (t := d) u v
    have inside (w) (hw : bit a w) : bit e w := by
      rcases (ha w).mp hw with rfl|rfl
      · exact incBits _ (.inl hx)
      · exact incBits _ (.inr hy)
    exact ⟨bag a,addBag g ⟨o,tight⟩ inside,.inr ⟨a,rfl,ha⟩⟩

theorem unpackDouble (p : finiteRow x y s) : ∀ w, mem w s ↔ w = x ∨ w = y := by
  rcases p with ⟨k,rfl,r⟩|⟨k,rfl,r⟩
  · exact fun w => mem_ord.trans (r w)
  · exact fun w => mem_bag.trans (r w)

theorem doubleton (dx : domain x h) (dy : domain y h) :
    ∃ z, domain z h ∧ ∀ w, mem w z ↔ w = x ∨ w = y := by
  obtain ⟨z,d,p⟩ := codedDouble dx dy
  exact ⟨z,d,unpackDouble p⟩

end LTF.H6.Names
