import LTF.E.Arrival
import LTF.G.UnitCode

/-! Read the *same* row, two columns and walk in G's visit formula.
The arithmetic lemmas below specialize the private digit and edge
calculations of E.Arrival. No change of path or time is used. -/

namespace LTF.LT1
open LTF.A.Model
open LTF.E.Coded.PAQuery
open LTF.E.Coded.PAQuery.Arrival
open LTF.G.UnitPA.Coded (tests visitTest walk edgeF movedPrefix samePrefix)
open Laver.Arith (Term Form)
open LTF.D.Internal (readF actionF fixesF hitF guardF prefixF witnessesF payload
  fixedRow two)
open LTF.D.Internal.Supply (Fields edge column moved chain usable radix)

set_option maxRecDepth 4096
variable {R : Type} [Ops R] [IsPA R] {s M H B O PO c V w A C Y : R}
variable {n : Nat} {a : ActionLaws s M} {q : R}

private theorem satTest (ρ : Fin n → R) (p : Form n) (ps : List (Form n)) :
    sat ρ (tests (p :: ps)) ↔ sat ρ p ∧ sat ρ (tests ps) :=
  sat_and ρ p (tests ps)

private theorem satNil (ρ : Fin n → R) : sat ρ (tests []) :=
  Eq.refl (num 0 : R)

private theorem sat_dig (ρ : Fin n → R) (b x i y : Term n)
    (hb : lt (num 0) (val ρ b)) :
    sat ρ (readF b x i y) ↔ dig (val ρ b) (val ρ x) (val ρ i) = val ρ y := by
  rw [sat_read]
  exact ⟨dig_eq,fun e => e ▸ digit hb _ _⟩

private theorem sat_adj (ρ : Fin n → R) (b x i : Term n) (p : Form (n+2))
    (hb : lt (num 0) (val ρ b)) :
    sat ρ (D.Internal.Supply.adjacent b x i p) ↔
      sat (ext (dig (val ρ b) (val ρ x) (S (val ρ i)))
        (ext (dig (val ρ b) (val ρ x) (val ρ i)) ρ)) p := by
  rw [sat_adjacent]
  refine ⟨?_,fun z => ⟨_,_,digit hb _ _,digit hb _ _,z⟩⟩
  rintro ⟨_,_,h,k,z⟩
  rwa [dig_eq h,dig_eq k]

private theorem columnOf (ρ : Fin n → R) (h b x : Term n) (hb : lt (num 0) (val ρ b))
    (g : Good (val ρ b) (val ρ h) (dig (val ρ b) (val ρ x))) :
    sat ρ (column h b x) := by
  rw [column,sat_below]
  intro i hi
  rw [sat_adj]
    <;> try simpa only [val_lift] using hb
  simp only [val_lift,val,sat]
  exact g.rise i hi

private theorem sat_hit (ρ : Fin n → R) (b t w u v i : Term n)
    (hb : lt (num 0) (val ρ b)) :
    sat ρ (hitF b t w u v i) ↔
      Act (val ρ b) (val ρ t) (val ρ w) (dig (val ρ b) (val ρ u) (val ρ i))
        (dig (val ρ b) (val ρ v) (val ρ i)) := by
  simp (disch := simpa only [val_lift] using hb) only
    [hitF,sat_ex,sat_and,sat_dig,sat_action,val_lift,val]
  change (∃ x y, dig (val ρ b) (val ρ u) (val ρ i) = x ∧
    dig (val ρ b) (val ρ v) (val ρ i) = y ∧ Act _ _ _ x y) ↔ _
  exact ⟨by rintro ⟨x,y,rfl,rfl,z⟩; exact z,fun z => ⟨_,_,rfl,rfl,z⟩⟩

private theorem sat_guard (ρ : Fin n → R) (b t w v i : Term n)
    (hb : lt (num 0) (val ρ b)) :
    sat ρ (guardF b t w v i) ↔
      ∃ z, Act (val ρ b) (val ρ t) (val ρ w) (dig (val ρ b) (val ρ v) (val ρ i)) z ∧
        le z (dig (val ρ b) (val ρ v) (S (val ρ i))) := by
  simp (disch := simpa only [val_lift] using hb) only
    [guardF,sat_ex,sat_and,sat_dig,sat_action,val_lift,Laver.Arith.next,val,sat]
  change (∃ x y z, dig (val ρ b) (val ρ v) (val ρ i) = x ∧
    dig (val ρ b) (val ρ v) (S (val ρ i)) = y ∧ Act _ _ _ x z ∧ ¬ lt y z) ↔ _
  exact ⟨by rintro ⟨x,y,z,rfl,rfl,k,l⟩; exact ⟨z,k,le_of_not_lt l⟩,
    by rintro ⟨z,k,l⟩; exact ⟨_,_,z,rfl,rfl,k,not_lt_of_le l⟩⟩

private theorem sat_wits (ρ : Fin n → R) (h b t x u v : Term n)
    (hb : lt (num 0) (val ρ b)) :
    sat ρ (witnessesF h b t x u v) ↔
      ∀ i, lt i (val ρ h) → ∃ w, (lt w (pow (num 2) (val ρ b)) ∧
        ∀ j, lt j (val ρ x) → Act (val ρ b) (val ρ t) w j j) ∧
      (∀ j, lt j (S i) → Act (val ρ b) (val ρ t) w
        (dig (val ρ b) (val ρ u) j) (dig (val ρ b) (val ρ v) j)) ∧
      ∃ z, Act (val ρ b) (val ρ t) w (dig (val ρ b) (val ρ v) i) z ∧
        le z (dig (val ρ b) (val ρ v) (S i)) := by
  rw [witnessesF,sat_below]
  apply forall_congr'
  intro i
  apply imp_congr Iff.rfl
  rw [sat_ex]
  apply exists_congr
  intro w
  rw [sat_and,sat_sub]
  have sub : (fun j => val (ext w (ext i ρ)) ((Laver.Arith.Sub.shift n).up j)) =
      ext w ρ := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  rw [sub]
  simp (disch := simpa only [val_lift] using hb) only
    [fixedRow,payload,prefixF,sat_and,sat_fixes,sat_below,sat_hit,sat_guard,sat,two,
      val_lift,val,Laver.Arith.next]
  <;> exact Iff.rfl

private theorem fixed_iff (A : ActionLaws s M) (h : lt q (pow (num 2) s))
    (t : R) (ht : le t s) :
    (∀ i, lt i t → Act s M q i i) ↔ (∀ i, lt i t → A.act q i = i) := by
  refine ⟨fun f i hi => ((A.act_def h i i).mp (f i hi)).2.2,?_⟩
  intro f i hi
  have k := lt_of_lt_of_le hi ht
  exact (A.act_def h i i).mpr ⟨k,k,f _ hi⟩

private theorem sat_edge (ρ : Fin n → R) (h b t u v : Term n)
    (A : ActionLaws (val ρ b) (val ρ t)) (hb : lt (num 0) (val ρ b))
    (f : Good (val ρ b) (val ρ h) (dig (val ρ b) (val ρ u)))
    (g : Good (val ρ b) (val ρ h) (dig (val ρ b) (val ρ v))) :
    sat ρ (edge h b t u v) ↔ Edge A (val ρ h)
      (dig (val ρ b) (val ρ u)) (dig (val ρ b) (val ρ v)) := by
  simp (disch := simpa only [val_lift] using hb) only
    [edge,sat_ex,sat_and,sat_dig,sat_wits,val_lift,val,sat]
  let l := dig (val ρ b) (val ρ u)
  let d := dig (val ρ b) (val ρ v)
  change (∃ x y, l (num 0) = x ∧ l (val ρ h) = y ∧
      (∃ z, d (num 0) = z ∧ lt y z) ∧
      ∀ i, lt i (val ρ h) → ∃ w, (lt w (pow (num 2) (val ρ b)) ∧
        ∀ j, lt j x → Act (val ρ b) (val ρ t) w j j) ∧
        (∀ j, lt j (S i) → Act (val ρ b) (val ρ t) w (l j) (d j)) ∧
        ∃ z, Act (val ρ b) (val ρ t) w (d i) z ∧ le z (d (S i))) ↔ _
  constructor
  · rintro ⟨x,y,rfl,rfl,⟨z,rfl,sep⟩,r⟩
    refine ⟨f,g,sep,?_⟩
    intro i hi
    obtain ⟨w,⟨hw,hf⟩,p,k,hk,kl⟩ := r i hi
    refine ⟨w,hw,(fixed_iff A hw _ (le_of_lt (f.small (zero_le _)))).mp hf,?_,?_⟩
    · intro j hj; exact ((A.act_def hw _ _).mp (p j (lt_succ.mpr hj))).2.2
    · rw [((A.act_def hw _ _).mp hk).2.2]; exact kl
  · intro e
    refine ⟨_,_,rfl,rfl,⟨_,rfl,e.sep⟩,?_⟩
    intro i hi
    obtain ⟨w,p⟩ := e.rows i hi
    refine ⟨w,⟨p.small,(fixed_iff A p.small _ (le_of_lt (f.small (zero_le _)))).mpr p.fix⟩,
      ?_,_,?_,p.guard⟩
    · intro j hj
      have jh := le_trans (lt_succ.mp hj) (le_of_lt hi)
      exact (A.act_def p.small _ _).mpr ⟨f.small jh,g.small jh,p.matchAt _ (lt_succ.mp hj)⟩
    · exact (A.act_def p.small _ _).mpr ⟨g.small (.inl hi),
        lt_of_le_of_lt p.guard (g.small (succ_le_of_lt hi)),rfl⟩

private theorem step_to {U V : R} (ρ : Fin n → R) (h b t u v : Term n)
    (hs : lt (num 0) s) (e : Edge a H (dig s U) (dig s V))
    (hh : val ρ h = H) (hb : val ρ b = s) (ht : val ρ t = M)
    (hu : val ρ u = U) (hv : val ρ v = V) : sat ρ (edgeF b h t u v) := by
  subst s M H U V
  simp only [edgeF,satTest]
  exact ⟨columnOf _ _ _ _ hs e.src,columnOf _ _ _ _ hs e.dst,
    (sat_edge _ _ _ _ _ _ a hs e.src e.dst).mpr e,satNil _⟩

private theorem holdsHits (ρ : Fin n → R) (b t p u v : Term n)
    (a : ActionLaws (val ρ b) (val ρ t)) (hs : lt (num 0) (val ρ b))
    (hp : lt (val ρ p) (pow (num 2) (val ρ b)))
    (h : ∀ i, le i (num 5) →
      a.act (val ρ p) (dig (val ρ b) (val ρ u) i) = dig (val ρ b) (val ρ v) i) :
    sat ρ (movedPrefix b t p u v) := by
  rw [movedPrefix,sat_below]
  intro i hi
  change lt i (num 6) at hi
  rw [show (num 6 : R) = S (num 5) from numeral 5] at hi
  rw [sat_hit]
    <;> try simpa only [val_lift] using hs
  simp only [val_lift,val]
  exact (a.act_def hp _ _).mpr ⟨(digit hs _ _).1,(digit hs _ _).1,h i (lt_succ.mp hi)⟩

private theorem holdsWalk (ρ : Fin n → R) (b h t c v y : Term n)
    (hs : lt (num 0) s) (st : Edge a H (dig s C) (path s H Y (num 0)))
    (chain : ∀ i, lt i (num 144) → Edge a H (path s H Y i) (path s H Y (S i)))
    (last : lt (path s H Y (num 144) H) (dig s V (num 2)))
    (eb : val ρ b = s) (eh : val ρ h = H) (et : val ρ t = M)
    (ec : val ρ c = C) (ev : val ρ v = V) (ey : val ρ y = Y) :
    sat ρ (walk b h t y c v) := by
  let d := pow s (S H)
  have hd := pow_pos hs (S H)
  simp only [walk,satTest]
  refine ⟨?_,?_,?_,satNil _⟩
  · rw [sat_ex]
    refine ⟨dig d Y (num 0),?_⟩
    rw [sat_and,sat_read]
    refine ⟨?_,?_⟩
    · simp only [radix,Laver.Arith.next,val_lift,val,eb,eh,ey]
      exact digit hd Y (num 0)
    · unfold path at st
      refine step_to _ _ _ _ _ _ hs st ?_ ?_ ?_ ?_ ?_ <;>
        simp only [val_lift,val,eb,eh,et,ec] <;> rfl
  · rw [sat_below]
    intro i hi
    rw [sat_adj]
      <;> try simpa only [radix,Laver.Arith.next,S,val_lift,val,eb,eh] using hd
    have row := chain i hi
    unfold path at row
    refine step_to _ _ _ _ _ _ hs row ?_ ?_ ?_ ?_ ?_ <;>
      simp only [radix,Laver.Arith.next,val_lift,val,eb,eh,et,ey] <;> rfl
  · simp only [sat_ex,satTest,sat_read,sat,radix,Laver.Arith.next,val_lift,val,eb,eh,ey,ev]
    exact ⟨dig d Y (num 144),_,_,digit hd _ _,digit hs _ _,digit hs _ _,last,satNil _⟩

theorem seenTest (ρ : Fin n → R) (b h t d l p k v r x u y : Term n)
    (hs : lt (num 0) s) (z : Seen a H B O PO c V w A C Y) (hc : le c s)
    (eb : val ρ b = s) (eh : val ρ h = H) (et : val ρ t = M)
    (ed : val ρ d = B) (el : val ρ l = O) (ep : val ρ p = PO)
    (ek : val ρ k = c) (ev : val ρ v = V) (er : val ρ r = w) (ex : val ρ x = A)
    (eu : val ρ u = C) (ey : val ρ y = Y) :
    sat ρ (visitTest b h t d l p k v r x u y) := by
  subst s M H B O PO c V w A C Y
  simp only [visitTest,satTest]
  refine ⟨z.legal,?_,?_,
    step_to _ _ _ _ _ _ hs z.base rfl rfl rfl rfl rfl,
    step_to _ _ _ _ _ _ hs z.old rfl rfl rfl rfl rfl,
    holdsWalk _ _ _ _ _ _ _ hs z.start z.chain z.last rfl rfl rfl rfl rfl rfl,
    holdsHits _ _ _ _ _ _ a hs z.legal z.left,
    holdsHits _ _ _ _ _ _ a hs z.legal z.right,?_,satNil _⟩
  · simp only [sat_ex,sat_and,sat_read,sat_fixes,Laver.Arith.next,val_lift,val]
    exact ⟨_,digit hs _ _,
      (fixed_iff a z.legal _ (succ_le_of_lt (digit hs _ _).1)).mpr z.baseFix⟩
  · rw [sat_fixes]
    exact (fixed_iff a z.legal _ hc).mpr z.lower
  · rw [samePrefix,sat_below]
    intro i hi
    change lt i (num 2) at hi
    rw [show (num 2 : R) = S (num 1) from numeral 1] at hi
    simp only [sat_ex,sat_and,sat_read,val_lift,val]
    refine ⟨dig (val ρ b) (val ρ x) i,digit hs _ _,?_⟩
    rw [z.head i (lt_succ.mp hi)]
    exact digit hs _ _

#print axioms seenTest
end LTF.LT1
