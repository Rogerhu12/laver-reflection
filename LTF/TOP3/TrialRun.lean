import LTF.TOP3.ActionLocal
import LTF.G.UnitCells

/-!
Arithmetic paths in the actual synchronized row. The path code uses
radix s exactly as in UnitPA.Coded.orbit. It is built by induction on
the internal PA index. No extension of the table is used.
-/
namespace LTF.TOP3.Trial
open Laver.Arith
open LTF.A.Model
open LTF.D.Internal (readF actionF)
open LTF.E.Coded.PAQuery (Digit Act HeadM sat_read sat_action sat_adjacent sat_below)
variable {R : Type} [Ops R] {n : Nat}

def Moves (s t a d j : R) :=
  ∀ i, lt i j → ∃ x y, Digit s d i x ∧ Digit s d (S i) y ∧ Act s t a x y

def Path (s t a x j y : R) :=
  ∃ d, Digit s d (num 0) x ∧ Digit s d j y ∧ Moves s t a d j

private theorem testCons (ρ : Fin n → R) (p : Form n) (ps : List (Form n)) :
    sat ρ (G.UnitPA.Coded.tests (p :: ps)) ↔
      sat ρ p ∧ sat ρ (G.UnitPA.Coded.tests ps) :=
  sat_and ρ p (G.UnitPA.Coded.tests ps)

theorem orbitAt (ρ : Fin n → R) (s t a j x y : Term n) :
    sat ρ (G.UnitPA.Coded.orbit s t a j x y) ↔
      Path (val ρ s) (val ρ t) (val ρ a) (val ρ x) (val ρ j) (val ρ y) := by
  simp only [G.UnitPA.Coded.orbit, sat_ex, testCons, sat_read, sat_below,
    sat_adjacent, sat_action, val_lift, val, ext_zero]
  exact exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
    ⟨And.left,fun h => ⟨h,Eq.refl _⟩⟩)

variable [IsPA R] {s t a d l j x y v i z : R}

private def put (s d i x : R) := add d (mul (pow s i) x)

private theorem keep (pos : lt (num 0) s) (old : Digit s d i x) (b : lt i j) (y : R) :
    Digit s (put s d j y) i x := by
  let ρ := ext y (ext x (ext j (ext i (ext d (ext s Fin.elim0)))))
  have g := sound (D.Internal.Block.ruleProof (n := 6)
    (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) ρ
  simp only [D.Internal.Block.rule,sat,sat_read] at g
  exact g pos old b

private theorem write (bound : lt d (pow s i)) (small : lt x s) :
    lt (put s d i x) (pow s (S i)) ∧ Digit s (put s d i x) i x := by
  constructor
  · rw [pow_succ,put,add_comm]
    apply lt_of_lt_of_le (add_lt_add_left bound _)
    rw [← mul_succ]
    exact mul_le_mul_left (succ_le_of_lt small) _
  · refine ⟨small,num 0,zero_lt_succ _,d,bound,?_⟩
    rw [put,mul_zero,add_zero]

private theorem push (h : Moves s t a d j) (e : Digit s d j x)
    (bound : lt d (pow s (S j))) (k : Act s t a x y) :
    let u := put s d (S j) y
    lt u (pow s (S (S j))) ∧ Digit s u (S j) y ∧ Moves s t a u (S j) := by
  obtain ⟨_,_,small,_⟩ := k.2
  have pos := lt_of_le_of_lt (zero_le _) small
  have w := write bound small
  refine ⟨w.1,w.2,fun i hi => ?_⟩
  rcases lt_succ.mp hi with ltj|rfl
  · obtain ⟨u,v,p,q,r⟩ := h i ltj
    exact ⟨u,v,keep pos p hi _,keep pos q (succ_lt_succ ltj) _,r⟩
  · exact ⟨x,y,keep pos e (lt_succ_self _) _,w.2,k⟩

/-- The actual first column digits form an upper trajectory for all
seven coordinates of the left band. -/
structure Track (s t a H X l : R) : Prop where
  table : Table s t
  small : lt a (pow (num 2) s)
  step : ∀ i, lt i l → ∃ u v,
    HeadM s H X i u ∧ HeadM s H X (S i) v ∧ Act s t a u v

variable {H X : R}

private theorem runDef (s t a H X l x : R) :
    Definable (fun j => le j l → ∃ d y w,
      lt d (pow s (S j)) ∧ Digit s d (num 0) x ∧ Digit s d j y ∧
      Moves s t a d j ∧ HeadM s H X j w ∧ lt y w) := by
  have da : Definable₂ (Act s t a) := by
    unfold Definable₂
    exact E.Coded.PAQuery.dpAct (dt_const a) (dt_var _) (dt_var _)
  have dh : Definable₂ (HeadM s H X) := by
    unfold HeadM Digit
    definable
  unfold le Moves Digit
  definable

theorem Track.run (p : Track s t a H X l) (base : HeadM s H X (num 0) v)
    (lo : lt x v) :
    ∃ d y w, lt d (pow s (S l)) ∧ Digit s d (num 0) x ∧
      Digit s d l y ∧ Moves s t a d l ∧ HeadM s H X l w ∧ lt y w := by
  suffices f : le l l → ∃ d y w, lt d (pow s (S l)) ∧ Digit s d (num 0) x ∧
      Digit s d l y ∧ Moves s t a d l ∧ HeadM s H X l w ∧ lt y w from f (le_refl _)
  apply induction_on l (runDef s t a H X l x)
  · intro _
    have e : lt (num 0 : R) (pow s (num 0)) := by rw [pow_zero]; exact zero_lt_one
    have u := write e (lt_trans lo base.bound)
    exact ⟨_,x,v,u.1,u.2,u.2,fun i hi => (not_lt_zero i hi).elim,base,lo⟩
  · intro j ih hj
    have h := lt_of_lt_of_le (lt_succ_self j) hj
    obtain ⟨d,y,w,b,first,last,f,head,ltw⟩ := ih (le_of_lt h)
    obtain ⟨u,v,e,g,act⟩ := p.step j h
    rw [e.unique head] at act
    obtain ⟨z,a',b'⟩ := lowerAct p.table p.small ltw act
    have k := push f last b a'
    have pos := lt_of_le_of_lt (zero_le _) first.1
    exact ⟨_,z,v,k.1,keep pos first (zero_lt_succ _) _,k.2.1,k.2.2,g,b'⟩

theorem Moves.read (p : Moves s t a d l) (last : Digit s d l y)
    (h : le i l) : ∃ x, Digit s d i x := by
  rcases h with h|rfl
  · obtain ⟨u,_,e,_⟩ := p i h
    exact ⟨u,e⟩
  · exact ⟨_,last⟩

theorem Moves.truncate (p : Moves s t a d l) (h : le i l) : Moves s t a d i :=
  fun j hj => p j (lt_of_lt_of_le hj h)

private theorem sync {e : R} (p : Moves s t a d l) (q : Moves s t a e l)
    (f : Digit s d (num 0) x) (g : Digit s e (num 0) x) (h : le i l) :
    ∀ u v, Digit s d i u → Digit s e i v → u = v := by
  let P (j : R) := le j l → ∀ u v, Digit s d j u → Digit s e j v → u = v
  have dp : Definable P := by unfold P le Digit; definable
  suffices a : P i from a h
  apply induction_on i dp
  · intro _ u v du dv
    exact (du.unique f).trans (dv.unique g).symm
  · intro j ih hj u v du dv
    have jl := lt_of_lt_of_le (lt_succ_self j) hj
    obtain ⟨b,c,db,dc,s1⟩ := p j jl
    obtain ⟨r,w,dr,dw,s2⟩ := q j jl
    have m := ih (le_of_lt jl) b r db dr
    rw [m,dc.unique du] at s1
    rw [dw.unique dv] at s2
    exact uniqueAct s1 s2

theorem Path.unique (p : Path s t a x j y) (q : Path s t a x j v) : y = v := by
  obtain ⟨_,f,u,p⟩ := p
  obtain ⟨_,g,w,q⟩ := q
  exact sync p q f g (le_refl _) _ _ u w

#print axioms Track.run
#print axioms Path.unique
end LTF.TOP3.Trial
