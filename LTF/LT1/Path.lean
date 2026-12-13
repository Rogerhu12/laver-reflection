import LTF.Endpoint.Fixed
import LTF.E.InternalFields
import LTF.G.UnitCells
import LTF.E.ActionLaws

/-! The marker is iterated for the internal number of steps m+2.
A simultaneous bound by the current column head keeps each action
inside the unsaturated part of the table. -/
namespace LTF.LT1
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.E.Coded.PAQuery
open LTF.D.Internal.Supply (slots hide Fields chain moved)
open LTF.G.UnitPA.Coded (tests)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {s t p z i j x y : M}

private def TraceAt (s t p z i x y : M) :=
  Digit s z (num 0) x ∧ Digit s z i y ∧
  ∀ k, lt k i → ∃ u v, Digit s z k u ∧ Digit s z (S k) v ∧ Act s t p u v

private theorem keepDigit (hs : lt (num 0) s) (d : Digit s z i x)
    (h : lt i j) (a : M) : Digit s (add (mul (pow s j) a) z) i x := by
  obtain ⟨u,rfl⟩ := lt_iff_add.mp h
  obtain ⟨hx,q,_,r,hr,eq⟩ := d
  let v := add (mul (pow s u) a) q
  have e : add (mul (pow s (add i (S u))) a) z =
      add r (mul (pow s i) (add x (mul s v))) := by
    unfold v
    rw [eq,pow_add,pow_succ,mul_assoc (pow s i) _ a,mul_comm (pow s u) s,
      mul_assoc s (pow s u) a,mul_add s _ q,add_comm x (add _ _),
      add_assoc _ (mul s q) x,add_comm (mul s q) x,
      mul_add (pow s i) _ (add x (mul s q)),← add_assoc,add_comm _ r,add_assoc]
  refine ⟨hx,v,lt_succ.mpr ?_,r,hr,e⟩
  rw [e]
  exact le_trans (le_mul_of_pos_left hs _) (le_trans (le_add_left _ _)
    (le_trans (le_mul_of_pos_left (pow_pos hs _) _) (le_add_left _ _)))

private theorem extendTrace (hs : lt (num 0) s) (hz : lt z (pow s (S i)))
    (g : TraceAt s t p z i x y) {v : M} (hv : lt v s) (a : Act s t p y v) :
    ∃ w, lt w (pow s (S (S i))) ∧ TraceAt s t p w (S i) x v := by
  let w := add (mul (pow s (S i)) v) z
  have last : Digit s w (S i) v := by
    refine ⟨hv,num 0,zero_lt_succ _,z,hz,?_⟩
    rw [mul_zero,add_zero,add_comm]
  refine ⟨w,?_,keepDigit hs g.1 (zero_lt_succ _) v,last,?_⟩
  · unfold w
    rw [pow_succ s (S i)]
    apply lt_of_lt_of_le (add_lt_add_left hz _)
    rw [← mul_succ]
    exact mul_le_mul_left (succ_le_of_lt hv) _
  · intro k hk
    rcases lt_succ.mp hk with l|rfl
    · obtain ⟨b,c,hb,hc,ac⟩ := g.2.2 k l
      exact ⟨b,c,keepDigit hs hb hk v,keepDigit hs hc (succ_lt_succ l) v,ac⟩
    · exact ⟨y,v,keepDigit hs g.2.1 (lt_succ_self _) v,last,a⟩

private theorem traceUnique (L : ActionLaws s t) (hp : lt p (pow (num 2) s))
    {w v : M} (g : TraceAt s t p z i x y) (h : TraceAt s t p w i x v) : y = v := by
  let C := fun j => le j i → ∃ a, Digit s z j a ∧ Digit s w j a
  have dc : Definable C := by unfold C le Digit S; definable
  have allAt : C i := by
    apply induction_on i dc
    · exact fun _ => ⟨x,g.1,h.1⟩
    · intro j ih hj
      have l := lt_of_lt_of_le (lt_succ_self j) hj
      obtain ⟨u,gu,hu⟩ := ih (.inl l)
      obtain ⟨a,b,ga,gb,ab⟩ := g.2.2 j l
      obtain ⟨c,d,hc,hd,cd⟩ := h.2.2 j l
      rw [ga.unique gu] at ab
      rw [hc.unique hu] at cd
      have e := ((L.act_def hp u b).mp ab).2.2.symm.trans ((L.act_def hp u d).mp cd).2.2
      exact ⟨b,gb,e.symm ▸ hd⟩
  obtain ⟨a,ga,ha⟩ := allAt (le_refl _)
  exact (g.2.1.unique ga).trans (ha.unique h.2.1)

set_option maxHeartbeats 800000 in
private theorem buildTrace (L : ActionLaws s t) (hp : lt p (pow (num 2) s))
    {H X n : M} (first : ∃ u, HeadM s H X (num 0) u ∧ lt x u)
    (move : ∀ k, lt k n → ∀ u, HeadM s H X k u →
      ∃ v, HeadM s H X (S k) v ∧ Act s t p u v)
    (pos : lt (num 0) x) (fit : le j n) :
    ∃ y z, TraceAt s t p z j x y ∧ lt (num 0) y := by
  let C := fun i => le i n → ∃ y z u, HeadM s H X i u ∧ lt y u ∧ lt (num 0) y ∧
    lt z (pow s (S i)) ∧ TraceAt s t p z i x y
  have dc : Definable C := by
    unfold C le HeadM TraceAt Digit S
    definable
    all_goals apply dpAct <;> definable
  have allAt : C j := by
    apply induction_on j dc
    · intro _
      obtain ⟨u,hu,hx⟩ := first
      have small := lt_trans hx hu.bound
      have d : Digit s x (num 0) x := by
        refine ⟨small,num 0,zero_lt_succ _,num 0,by rw [pow_zero]; exact zero_lt_one,?_⟩
        rw [mul_zero,add_zero,pow_zero,one_mul,zero_add]
      refine ⟨x,x,u,hu,hx,pos,?_,d,d,fun k hk => (not_lt_zero k hk).elim⟩
      rw [pow_succ,pow_zero,one_mul]
      exact small
    · intro i ih hi
      have l := lt_of_lt_of_le (lt_succ_self i) hi
      obtain ⟨y,z,u,hu,hy,py,hz,g⟩ := ih (.inl l)
      obtain ⟨v,hv,e⟩ := move i l u hu
      have eq := ((L.act_def hp u v).mp e).2.2
      have small := lt_trans hy hu.bound
      have below : lt (L.act p y) s :=
        lt_of_le_of_lt (L.act_mono (q := p) (.inl hy)) (by rw [eq]; exact hv.bound)
      have less := L.act_strict below hy
      rw [eq] at less
      have rise := lt_of_lt_of_le py (L.act_ge (.inl small) p)
      obtain ⟨w,hw,trace⟩ := extendTrace (lt_trans py small) hz g below
        ((L.act_def hp _ _).mpr ⟨small,below,rfl⟩)
      exact ⟨_,w,v,hv,less,rise,hw,trace⟩
  obtain ⟨y,z,_,_,_,h,_,g⟩ := allAt fit
  exact ⟨y,z,g,h⟩

private theorem headMove {n : Nat} (σ : Fin n → M) (f : Fields n)
    (h : sat σ f.checked) (k : M) (hk : lt k (S (val σ f.count)))
    (u : M) (hu : HeadM (val σ f.w.s) (val σ f.w.H) (val σ f.X) k u) :
    ∃ v, HeadM (val σ f.w.s) (val σ f.w.H) (val σ f.X) (S k) v ∧
      Act (val σ f.w.s) (val σ f.w.M) (val σ f.w.P) u v := by
  rw [Fields.checked,sat_and,Fields.common,sat_and] at h
  have facts := h.1.2
  simp only [Fields.facts,sat_and] at facts
  have ch := facts.2.2.2.2.2.2
  rw [chain,sat_below] at ch
  obtain ⟨U,V,hU,hV,row⟩ := (sat_adjacent ..).mp (ch k hk)
  rw [moved,sat_and] at row
  have moves := row.2
  rw [sat_below] at moves
  have e := moves (num 0) (zero_lt_succ _)
  simp only [D.Internal.hitF,sat_ex,sat_and,sat_read,sat_action,
    D.Internal.Supply.radix,Laver.Arith.next,val_lift,val] at hU hV e
  obtain ⟨a,b,ha,hb,ab⟩ := e
  have old : HeadM (val σ f.w.s) (val σ f.w.H) (val σ f.X) k a := ⟨U,hU,ha⟩
  rw [old.unique hu] at ab
  exact ⟨b,⟨V,hV,hb⟩,ab⟩

private theorem initial {n : Nat} (σ : Fin n → M) (f : Fields n) (h : sat σ f.checked) :
    lt (num 0) (val σ f.w.left.p) ∧
      ∃ u, HeadM (val σ f.w.s) (val σ f.w.H) (val σ f.X) (num 0) u ∧
        lt (val σ f.w.left.p) u := by
  rw [Fields.checked,sat_and,Fields.common,sat_and] at h
  have facts := h.1.2
  simp only [Fields.facts,sat_and] at facts
  have start := facts.2.2.1.2.2
  rw [sat_read] at start
  have band := h.2
  simp only [D.Internal.Window.result,D.Internal.Window.cells,D.Internal.Band.cellF,sat_and] at band
  have hd := band.2.2.2.1
  rw [sat_read] at hd
  have l := band.2.1.1
  have inc := l.2.2.1
  simp only [D.Internal.Band.inc,sat_and,sat] at inc
  have span := lt_trans inc.1 (lt_trans inc.2.1
    (lt_trans inc.2.2.1 (lt_trans inc.2.2.2.1 inc.2.2.2.2)))
  exact ⟨lt_of_le_of_lt (zero_le _) l.1,val σ f.w.t,⟨val σ f.w.T,start,hd⟩,
    lt_trans l.2.1 (lt_trans span l.2.2.2.1)⟩

omit [IsPA M] in
private theorem testCons {n : Nat} (ρ : Fin n → M) (p : Form n) (ps : List (Form n)) :
    sat ρ (tests (p :: ps)) ↔ sat ρ p ∧ sat ρ (tests ps) :=
  sat_and ρ p (tests ps)

omit [IsPA M] in
private theorem testNil {n : Nat} (ρ : Fin n → M) : sat ρ (tests []) ↔ True :=
  ⟨fun _ => trivial, fun _ => rfl⟩

omit [IsPA M] in
private theorem atOrbit {n : Nat} (ρ : Fin n → M) (s t p j x y : Term n) :
    sat ρ (G.UnitPA.Coded.orbit s t p j x y) ↔
      ∃ z, TraceAt (val ρ s) (val ρ t) (val ρ p) z (val ρ j) (val ρ x) (val ρ y) := by
  simp only [G.UnitPA.Coded.orbit,sat_ex,testCons,testNil,and_true,sat_read,sat_below,
    sat_adjacent,sat_action,val_lift,val,TraceAt] <;> rfl

private theorem pathAt (ρ : Fin 8 → M) (σ : Fin 33 → M)
    (h : ρ 3 = E.Coded.PAQuery.pack (input σ)) (y : M) :
    sat (ext y ρ) Endpoint.source.path ↔
      ∃ z, TraceAt (val σ slots.w.s) (val σ slots.w.M) (val σ slots.w.P) z
        (add (ρ 0) (num 2)) (val σ slots.w.left.p) y := by
  let d := input σ
  let fields : Fin 8 → M :=
    ext d.s (ext d.H (ext d.M (ext d.B (ext d.P (ext d.X (ext d.left (ext d.right Fin.elim0)))))))
  have get (i : Fin 8) : Gets (ρ 3) (num i.val) (fields i) := by
    rw [h]
    exact gets_pack fields i
  have fst : Gets (fields 6) (num 0) (val σ slots.w.left.p) :=
    gets_first (val σ slots.w.left.p)
      (pair (σ 16) (pair (σ 15) (pair (σ 14) (pair (σ 13) (pair (σ 12) (pair (σ 11) (num 0)))))))
  change sat (ext y ρ) G.UnitPA.Coded.path ↔ _
  simp only [G.UnitPA.Coded.path,hide,sat_ex,testCons,testNil,and_true,G.UnitPA.Coded.sat_read,
    atOrbit,G.UnitPA.Coded.index,val]
  constructor
  · rintro ⟨s,t,p,c,x,hs,ht,hp,hc,hx,hz⟩
    have ec : c = fields 6 := gets_unique hc (get 6)
    subst c
    have es : s = fields 0 := gets_unique hs (get 0)
    have et : t = fields 2 := gets_unique ht (get 2)
    have ep : p = fields 4 := gets_unique hp (get 4)
    have ex : x = val σ slots.w.left.p := gets_unique hx fst
    subst s t p x
    exact hz
  · intro hz
    exact ⟨fields 0,fields 2,fields 4,fields 6,val σ slots.w.left.p,
      get 0,get 2,get 4,get 6,fst,hz⟩

/-- The old marker exists and is positive even for a nonstandard path length.
Only the two table projections are needed after unpacking the trial. -/
theorem pathAtSlots (ρ : Fin 8 → M) (σ : Fin 33 → M)
    (ok : sat σ slots.checked) (code : ρ 3 = E.Coded.PAQuery.pack (input σ))
    (count : ρ 4 = val σ slots.count)
    (L : ActionLaws (val σ slots.w.s) (val σ slots.w.M))
    (hp : lt (val σ slots.w.P) (pow (num 2) (val σ slots.w.s)))
    (fit : le (add (ρ 0) (num 2)) (S (ρ 4))) :
    ∃ p, sat (ext p ρ) (G.UnitPA.first Endpoint.source.path) ∧ lt (num 0) p := by
  obtain ⟨pos,base⟩ := initial σ slots ok
  rw [count] at fit
  obtain ⟨y,z,g,good⟩ := buildTrace L hp base (headMove σ slots ok) pos fit
  refine ⟨y,(G.UnitPA.first_spec Endpoint.source.path ρ y).mpr
    ⟨(pathAt ρ σ code y).mpr ⟨z,g⟩,?_⟩,good⟩
  intro v hv e
  obtain ⟨w,f⟩ := (pathAt ρ σ code v).mp e
  rw [traceUnique L hp g f] at hv
  exact lt_irrefl _ hv

#print axioms pathAtSlots
end LTF.LT1
