import LTF.TOP2.LanguageProbes
import LTF.TOP2.TagLevel
import LTF.A.AssignmentAccess

/-!
# Probing a projected child without a recursive reader

The ternary syntax D names the children of a two-element row. A
step reads both components of an ordered pair via three instances
of D and removes the head of a direction word. An internal list of such
steps is evaluated by a single formula on the original eight slots.
Neither the projected child nor the other probe arguments are
restricted to standard numbers.

An address packs a path length, a direction word and an observation. Zero as
terminal observation asks only for a path. Successor indices read
the fixed primitive probes. Prepending a step shifts the first
coordinate, prefixes the direction and preserves the observation.
-/
namespace LTF.TOP2.Path
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA.Coded (sat_read)
open LTF.L1.Rows (rel atRel)
open LTF.H6.Names.Code (alt sat_alt)
open LabelProfiles (Same)
open TagLevel (reader)

variable {M : Type} [Ops M]

/-- The third, second and first front slots are z,x,y respectively. -/
def ternary (k : Nat) (D : Form 11) (z x y : Fin (8+k)) : Form (8+k) :=
  D.sub (Fin.cases (.var y) (Fin.cases (.var x)
    (Fin.cases (.var z) (fun j => .var (param k j)))))

theorem atTernary (k : Nat) (σ : Fin (8+k) → M) (D : Form 11) (z x y : Fin (8+k)) :
    sat σ (ternary k D z x y) ↔ sat (ext (σ y) (ext (σ x) (ext (σ z)
      (L1.Rows.env k σ)))) D := by
  rw [ternary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun τ => sat τ D)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun l => ?_) j
  · rfl
  refine Fin.cases ?_ (fun a => ?_) l <;> rfl

def ordered (D : Form 11) : Form 11 :=
  .ex (.ex (.and (ternary 5 D 4 1 0)
    (.and (ternary 5 D 1 3 3) (ternary 5 D 0 3 2))))

def Ordered (D : Form 11) (ρ : Fin 8 → M) (z x y : M) :=
  sat (ext y (ext x (ext z ρ))) (ordered D)

theorem ordered_iff (D : Form 11) (ρ : Fin 8 → M) (z x y : M) :
    Ordered D ρ z x y ↔ ∃ u v, sat (ext v (ext u (ext z ρ))) D ∧
      sat (ext x (ext x (ext u ρ))) D ∧ sat (ext y (ext x (ext v ρ))) D := by
  simp only [Ordered,ordered,sat_ex,sat_and,atTernary 5] <;> rfl

/-- The current state is a pair of direction word and node. After
binding c,t,z,x,y the old state is in slot 6 and the new one in 5. -/
def project (D : Form 11) : Form 10 :=
  .ex (.ex (.ex (.ex (.ex
    (.and (.eq (.var 6) (G.UnitPA.pack (G.UnitPA.pack (.var 4) (.var 3)) (.var 2)))
      (.and (ternary 7 (ordered D) 2 1 0)
        (.and (.imp (.eq (.var 4) (.num 0))
          (.eq (.var 5) (G.UnitPA.pack (.var 3) (.var 1))))
          (.imp (.neg (.eq (.var 4) (.num 0)))
            (.eq (.var 5) (G.UnitPA.pack (.var 3) (.var 0)))))))))))

def Step (D : Form 11) (ρ : Fin 8 → M) (a b : M) :=
  sat (ext b (ext a ρ)) (project D)

theorem step_iff (D : Form 11) (ρ : Fin 8 → M) (a b : M) :
    Step D ρ a b ↔ ∃ c t z x y, a = pair (pair c t) z ∧ Ordered D ρ z x y ∧
      (c = num 0 → b = pair t x) ∧ (c ≠ num 0 → b = pair t y) := by
  simp only [Step,project,sat_ex,sat_and,sat,atTernary 7] <;> rfl

def Functional (D : Form 11) (ρ : Fin 8 → M) :=
  ∀ z x y a b, Ordered D ρ z x y → Ordered D ρ z a b → x = a ∧ y = b

theorem deterministic [IsPA M] (D : Form 11) (ρ : Fin 8 → M)
    (det : Functional D ρ) (z a b : M) (ha : Step D ρ z a) (hb : Step D ρ z b) : a = b := by
  obtain ⟨c,t,v,x,y,rfl,h,p,q⟩ := (step_iff D ρ z a).mp ha
  obtain ⟨i,s,u,w,d,e,g,l,r⟩ := (step_iff D ρ _ b).mp hb
  obtain ⟨first,same⟩ := pair_inj e
  obtain ⟨left,right⟩ := pair_inj first
  subst i s u
  obtain ⟨rfl,rfl⟩ := det _ _ _ _ _ h g
  by_cases eq : c = num 0
  · exact (p eq).trans (l eq).symm
  · exact (q eq).trans (r eq).symm

def Run (D : Form 11) (ρ : Fin 8 → M) (k z w : M) :=
  ∃ s, Gets s (num 0) z ∧ Gets s k w ∧
    ∀ i, lt i k → ∃ a b, Gets s i a ∧ Gets s (S i) b ∧ Step D ρ a b

/-- Slots w,z,k. The list is first bound at slot 0. Inside the
step test the front slots are b,a,i,s,w,z,k. -/
def walk (D : Form 11) : Form 11 :=
  .ex (.and (I.Trial.read (.var 0) (.num 0) (.var 2))
    (.and (I.Trial.read (.var 0) (.var 3) (.var 1))
      (.all (.imp (.lt (.var 0) (.var 4))
        (.ex (.ex (.and (I.Trial.read (.var 3) (.var 2) (.var 1))
          (.and (I.Trial.read (.var 3) (Laver.Arith.next (.var 2)) (.var 0))
            (rel 7 (project D) 0 1)))))))))

variable [IsPA M]

theorem atWalk (D : Form 11) (ρ : Fin 8 → M) (k z w : M) :
    sat (ext w (ext z (ext k ρ))) (walk D) ↔ Run D ρ k z w := by
  simp only [walk,sat_ex,sat_and,sat,sat_read,atRel 7] <;> rfl

private theorem getTail {z s i x : M} (h : Gets (pair z s) (S i) x) : Gets s i x := by
  obtain ⟨t,_,drop⟩ := h
  have rest := drops_cons_iff.mp drop
  exact ⟨t,lt_of_lt_of_le (snd_lt_pair x t) (lt_succ.mp rest.2.1),rest⟩

theorem zero (D : Form 11) (ρ : Fin 8 → M) (z w : M) :
    Run D ρ (num 0) z w ↔ z = w := by
  constructor
  · rintro ⟨_,h,g,_⟩
    exact gets_unique h g
  · intro eq
    subst w
    exact ⟨pair z (num 0),gets_first _ _,gets_first _ _,fun i hi => (not_lt_zero i hi).elim⟩

theorem shift (D : Form 11) (ρ : Fin 8 → M) (k z w : M) :
    Run D ρ (S k) z w ↔ ∃ x, Step D ρ z x ∧ Run D ρ k x w := by
  constructor
  · rintro ⟨s,first,last,steps⟩
    obtain ⟨t,_,drop⟩ := first
    obtain rfl := drops_zero.mp drop
    obtain ⟨a,x,ha,hx,e⟩ := steps (num 0) (zero_lt_succ k)
    have eq := gets_unique ha (gets_first z t)
    subst a
    refine ⟨x,e,t,getTail hx,getTail last,?_⟩
    intro i hi
    obtain ⟨u,v,hu,hv,hop⟩ := steps (S i) (succ_lt_succ hi)
    exact ⟨u,v,getTail hu,getTail hv,hop⟩
  · rintro ⟨x,e,s,first,last,steps⟩
    refine ⟨pair z s,gets_first _ _,gets_next z last,?_⟩
    intro i hi
    rcases zero_or_succ i with rfl|⟨j,rfl⟩
    · exact ⟨z,x,gets_first _ _,gets_next z first,e⟩
    · obtain ⟨u,v,hu,hv,hop⟩ :=
        steps j (lt_of_lt_of_le (lt_succ_self _) (lt_succ.mp hi))
      exact ⟨u,v,gets_next z hu,gets_next z hv,hop⟩

/-- The induction predicate quantifies over the start and both
ends of arbitrary internally coded paths. -/
private theorem uniqueDef (D : Form 11) (ρ : Fin 8 → M) :
    Definable (fun k => ∀ z x y, Run D ρ k z x → Run D ρ k z y → x = y) := by
  let check : Form 9 := .all (.all (.all (.imp (ternary 4 (walk D) 3 2 1)
    (.imp (ternary 4 (walk D) 3 2 0) (.eq (.var 1) (.var 0))))))
  have eq : (fun k => ∀ z x y, Run D ρ k z x → Run D ρ k z y → x = y) =
      (fun k => sat (ext k ρ) check) := by
    funext k
    apply propext
    simp only [check,sat,atTernary 4,atWalk] <;> rfl
  rw [eq]
  exact I.Translate.PAInd.definableAt ρ check

theorem unique (D : Form 11) (ρ : Fin 8 → M)
    (det : ∀ z a b, Step D ρ z a → Step D ρ z b → a = b)
    (k : M) : ∀ z x y, Run D ρ k z x → Run D ρ k z y → x = y := by
  apply induction_on k (uniqueDef D ρ)
  · intro z x y a b
    exact ((zero D ρ z x).mp a).symm.trans ((zero D ρ z y).mp b)
  · intro n ih z x y a b
    obtain ⟨u,hu,first⟩ := (shift D ρ n z x).mp a
    obtain ⟨v,hv,last⟩ := (shift D ρ n z y).mp b
    have eq := det z u v hu hv
    subst v
    exact ih u x y first last

/-- Terminal address zero witnesses existence of a path. The other
addresses are primitive observations at the endpoint. -/
def finish (f P : Form 10) : Form 10 :=
  alt (.eq (.var 1) (.num 0))
    (.ex (.and (.eq (.var 2) (Laver.Arith.next (.var 0)))
      (rel 3 (Probes.probe f reader P) 1 0)))

def Terminal (f P : Form 10) (ρ : Fin 8 → M) (j w : M) :=
  j = num 0 ∨ ∃ i, j = S i ∧ sat (ext w (ext i ρ)) (Probes.probe f reader P)

private theorem atFinish (f P : Form 10) (ρ : Fin 8 → M) (j w : M) :
    sat (ext w (ext j ρ)) (finish f P) ↔ Terminal f P ρ j w := by
  simp only [finish,sat_alt,sat_ex,sat_and,atRel 3] <;> rfl

def addr (k t j : M) := pair k (pair t j)

/-- The slots after the six binders contain the final state, initial
state, endpoint, observation, direction word, length, node and address. -/
def probe (f : Form 10) (D : Form 11) (P : Form 10) : Form 10 :=
  .ex (.ex (.ex (.ex (.ex (.ex
    (.and (.eq (.var 7) (G.UnitPA.pack (.var 5) (G.UnitPA.pack (.var 4) (.var 3))))
      (.and (.eq (.var 1) (G.UnitPA.pack (.var 4) (.var 6)))
        (.and (.eq (.var 0) (G.UnitPA.pack (.num 0) (.var 2)))
          (.and (ternary 8 (walk D) 5 1 0) (rel 8 (finish f P) 2 3))))))))))

variable (f : Form 10) (D : Form 11) (P : Form 10) (ρ : Fin 8 → M)

theorem atProbe (z i : M) :
    sat (ext z (ext i ρ)) (probe f D P) ↔
      ∃ k t j w, i = addr k t j ∧
        Run D ρ k (pair t z) (pair (num 0) w) ∧ Terminal f P ρ j w := by
  have decoded : sat (ext z (ext i ρ)) (probe f D P) ↔
      ∃ k t j w a b, i = addr k t j ∧ a = pair t z ∧ b = pair (num 0) w ∧
        Run D ρ k a b ∧ Terminal f P ρ j w := by
    simp only [probe,sat_ex,sat_and,atTernary 8,atRel 8,atWalk,atFinish] <;> rfl
  rw [decoded]
  constructor
  · rintro ⟨k,t,j,w,_,_,eq,rfl,rfl,h⟩
    exact ⟨k,t,j,w,eq,h⟩
  · exact fun ⟨k,t,j,w,eq,h⟩ => ⟨k,t,j,w,_,_,eq,rfl,rfl,h⟩

private theorem atAddress (z k t j : M) :
    sat (ext z (ext (addr k t j) ρ)) (probe f D P) ↔
      ∃ w, Run D ρ k (pair t z) (pair (num 0) w) ∧ Terminal f P ρ j w := by
  rw [atProbe]
  constructor
  · rintro ⟨a,b,c,w,e,h⟩
    obtain ⟨rfl,rest⟩ := pair_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj rest
    exact ⟨w,h⟩
  · exact fun ⟨w,h⟩ => ⟨k,t,j,w,rfl,h⟩

theorem origin (z j : M) :
    sat (ext z (ext (addr (num 0) (num 0) j) ρ)) (probe f D P) ↔ Terminal f P ρ j z := by
  rw [atAddress]
  constructor
  · rintro ⟨w,h,t⟩
    have eq : z = w := (pair_inj ((zero D ρ _ _).mp h)).2
    exact eq.symm ▸ t
  · exact fun t => ⟨z,(zero D ρ _ _).mpr rfl,t⟩

theorem advance (z k c t j : M) :
    sat (ext z (ext (addr (S k) (pair c t) j) ρ)) (probe f D P) ↔
      ∃ x y, Ordered D ρ z x y ∧
        ((c = num 0 ∧ sat (ext x (ext (addr k t j) ρ)) (probe f D P)) ∨
         (c ≠ num 0 ∧ sat (ext y (ext (addr k t j) ρ)) (probe f D P))) := by
  rw [atAddress]
  constructor
  · rintro ⟨w,h,final⟩
    obtain ⟨v,e,run⟩ := (shift D ρ k _ _).mp h
    obtain ⟨i,s,u,x,y,eq,op,l,r⟩ := (step_iff D ρ _ _).mp e
    obtain ⟨tags,nodes⟩ := pair_inj eq
    obtain ⟨head,rest⟩ := pair_inj tags
    subst i s u
    refine ⟨x,y,op,?_⟩
    by_cases left : c = num 0
    · rw [l left] at run
      exact .inl ⟨left,(atAddress f D P ρ _ _ _ _).mpr ⟨w,run,final⟩⟩
    · rw [r left] at run
      exact .inr ⟨left,(atAddress f D P ρ _ _ _ _).mpr ⟨w,run,final⟩⟩
  · rintro ⟨x,y,op,⟨left,h⟩|⟨right,h⟩⟩
    · obtain ⟨w,run,final⟩ := (atAddress f D P ρ _ _ _ _).mp h
      have step := (step_iff D ρ (pair (pair c t) z) (pair t x)).mpr
        ⟨c,t,z,x,y,rfl,op,fun _ => rfl,fun no => (no left).elim⟩
      exact ⟨w,(shift D ρ k _ _).mpr ⟨_,step,run⟩,final⟩
    · obtain ⟨w,run,final⟩ := (atAddress f D P ρ _ _ _ _).mp h
      have step := (step_iff D ρ (pair (pair c t) z) (pair t y)).mpr
        ⟨c,t,z,x,y,rfl,op,fun yes => (right yes).elim,fun _ => rfl⟩
      exact ⟨w,(shift D ρ k _ _).mpr ⟨_,step,run⟩,final⟩

private theorem existsAt (z : M) :
    sat (ext z (ext (addr (S (num 0)) (pair (num 0) (num 0)) (num 0)) ρ))
      (probe f D P) ↔ ∃ x y, Ordered D ρ z x y := by
  rw [advance]
  constructor
  · exact fun ⟨x,y,h,_⟩ => ⟨x,y,h⟩
  · exact fun ⟨x,y,h⟩ => ⟨x,y,h,.inl ⟨rfl,(origin f D P ρ x _).mpr (.inl rfl)⟩⟩

theorem primitiveAt (x j : M) :
    sat (ext x (ext (addr (num 0) (num 0) (S j)) ρ)) (probe f D P) ↔
      sat (ext x (ext j ρ)) (Probes.probe f reader P) := by
  rw [origin]
  constructor
  · rintro (bad|⟨i,e,h⟩)
    · exact (succ_ne_zero _ bad).elim
    · exact (succ_inj e).symm ▸ h
  · exact fun h => .inr ⟨j,rfl,h⟩

/-- This is the address alternation in Probes.probe at one tag. -/
theorem address (ρ : Fin 8 → M) (k : Nat) (A : Form 10) (d x y i : M)
    (hi : lt i d) (same : Same A ρ d x y) :
    let p : Form 10 := .ex (.and
      (.eq (.var 2) (G.UnitPA.pack (.num k) (.var 0))) (rel 3 A 1 0))
    sat (ext x (ext i ρ)) p ↔ sat (ext y (ext i ρ)) p := by
  intro p
  unfold p
  rw [sat_ex,sat_ex]
  apply exists_congr
  intro z
  rw [sat_and,sat_and,atRel 3,atRel 3]
  change (i = pair (num k) z ∧ sat (ext x (ext z ρ)) A) ↔
    (i = pair (num k) z ∧ sat (ext y (ext z ρ)) A)
  have hit (h : i = pair (num k) z) : lt z d :=
    lt_trans (snd_lt_pair (num k) z) (h ▸ hi)
  exact ⟨fun h => ⟨h.1,(same z (hit h.1)).mp h.2⟩,
    fun h => ⟨h.1,(same z (hit h.1)).mpr h.2⟩⟩

/-- Assemble all primitive observations and a replacement for the
independent predicate. Addresses which do not unpack need no probe. -/
theorem ofObserved (Q : Form 10) (d x y : M)
    (basic : Same (Probes.probe f reader P) ρ (Probes.bound d) x y)
    (extra : Same Q ρ d x y) : Same (Probes.probe f reader Q) ρ d x y := by
  have obs := fun z h => Probes.observed f reader P ρ d x y z h basic
  intro i hi
  simp only [Probes.probe,sat_alt]
  exact or_congr (address ρ 0 (.eq (.var 0) (.var 1)) d x y i hi
    (fun z h => (obs z h).1))
    (or_congr (address ρ 1 (Guard.guarded f reader).edge d x y i hi
      (fun z h => (obs z h).2.1))
      (or_congr (address ρ 2 (G.UnitPA.Coded.data f reader).range d x y i hi
        (fun z h => (obs z h).2.2.1))
        (or_congr (address ρ 3 G.UnitPA.numeric d x y i hi
          (fun z h => (obs z h).2.2.2.1)) (address ρ 4 Q d x y i hi extra))))

def window (d : M) : M :=
  let n := Probes.bound d
  addr (S n) (pair (num 2) n) (S n)

variable (det : Functional D ρ)

include det in
private theorem left {z x y : M} (edge : Ordered D ρ z x y) (k t j : M) :
    sat (ext z (ext (addr (S k) (pair (num 0) t) j) ρ)) (probe f D P) ↔
      sat (ext x (ext (addr k t j) ρ)) (probe f D P) := by
  rw [advance]
  constructor
  · rintro ⟨a,b,h,⟨_,e⟩|⟨bad,_⟩⟩
    · exact (det z a b x y h edge).1 ▸ e
    · exact (bad rfl).elim
  · exact fun e => ⟨x,y,edge,.inl ⟨rfl,e⟩⟩

include det in
private theorem right {z x y : M} (edge : Ordered D ρ z x y) (k t j : M) :
    sat (ext z (ext (addr (S k) (pair (num 1) t) j) ρ)) (probe f D P) ↔
      sat (ext y (ext (addr k t j) ρ)) (probe f D P) := by
  have ne : (num 1 : M) ≠ num 0 := fun e => (by decide : (1 : Nat) ≠ 0) (num_inj.mp e)
  rw [advance]
  constructor
  · rintro ⟨a,b,h,⟨bad,_⟩|⟨_,e⟩⟩
    · exact (ne bad).elim
    · exact (det z a b x y h edge).2 ▸ e
  · exact fun e => ⟨x,y,edge,.inr ⟨ne,e⟩⟩

private theorem carry (d x y : M)
    (transfer : ∀ k t j, lt k (Probes.bound d) → lt t (Probes.bound d) →
      lt j (S (Probes.bound d)) →
      (sat (ext x (ext (addr k t j) ρ)) (probe f D P) ↔
        sat (ext y (ext (addr k t j) ρ)) (probe f D P))) :
    Same (Probes.probe f reader (probe f D P)) ρ d x y := by
  have small : lt d (Probes.bound d) := snd_lt_pair _ _
  refine ofObserved f P ρ (probe f D P) d x y ?_ ?_
  · intro i hi
    exact (primitiveAt f D P ρ x i).symm.trans
      ((transfer (num 0) (num 0) (S i) (pair_pos _ _) (pair_pos _ _) (succ_lt_succ hi)).trans
        (primitiveAt f D P ρ y i))
  · intro i hi
    by_cases good : ∃ k t j, i = addr k t j
    · obtain ⟨k,t,j,rfl⟩ := good
      have big := lt_trans hi small
      have rest := lt_trans (snd_lt_pair k (pair t j)) big
      exact transfer k t j (lt_trans (fst_lt_pair _ _) big)
        (lt_trans (fst_lt_pair _ _) rest)
        (lt_trans (lt_trans (snd_lt_pair _ _) rest) (lt_succ_self _))
    · have no (u : M) : ¬ sat (ext u (ext i ρ)) (probe f D P) := by
        intro e
        obtain ⟨k,t,j,_,eq,_⟩ := (atProbe f D P ρ u i).mp e
        exact good ⟨k,t,j,eq⟩
      exact iff_of_false (no x) (no y)

private theorem inside (d c k t j : M) (hc : lt c (num 2))
    (hk : lt k (Probes.bound d)) (ht : lt t (Probes.bound d)) (hj : lt j (S (Probes.bound d))) :
    lt (addr (S k) (pair c t) j) (window d) :=
  pair_lt_pair (succ_lt_succ hk) (pair_lt_pair (pair_lt_pair hc ht) hj)

include det in
/-- The second label decodes as a pair as soon as the first does.
Both projected coordinates preserve the full requested profile.
The probes at a child may themselves inspect arbitrarily long paths. -/
theorem children (d z w x y : M)
    (same : Same (Probes.probe f reader (probe f D P)) ρ
      (Probes.bound (window d)) z w)
    (op : Ordered D ρ z x y) :
    ∃ a b, Ordered D ρ w a b ∧
      Same (Probes.probe f reader (probe f D P)) ρ d x a ∧
      Same (Probes.probe f reader (probe f D P)) ρ d y b := by
  have h := Probes.extra f reader (probe f D P) ρ (window d) z w same
  have hit := (existsAt f D P ρ z).mpr ⟨x,y,op⟩
  have zeroAt : lt (num 0) (Probes.bound d) := pair_pos _ _
  have low := inside d (num 0) (num 0) (num 0) (num 0)
    zero_lt_two zeroAt zeroAt (zero_lt_succ _)
  obtain ⟨a,b,op'⟩ := (existsAt f D P ρ w).mp ((h _ low).mp hit)
  refine ⟨a,b,op',carry f D P ρ d x a ?_,carry f D P ρ d y b ?_⟩
  · intro k t j hk ht hj
    have fits := inside d (num 0) k t j zero_lt_two hk ht hj
    exact (left f D P ρ det op k t j).symm.trans
      ((h _ fits).trans (left f D P ρ det op' k t j))
  · intro k t j hk ht hj
    have fits := inside d (num 1) k t j (num_lt.mpr (by decide)) hk ht hj
    exact (right f D P ρ det op k t j).symm.trans
      ((h _ fits).trans (right f D P ρ det op' k t j))

#print axioms ordered_iff
#print axioms step_iff
#print axioms deterministic
#print axioms atWalk
#print axioms shift
#print axioms unique
#print axioms atProbe
#print axioms advance
#print axioms children
end LTF.TOP2.Path
