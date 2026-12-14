import LTF.TOP3.OrbitColumns
import LTF.D.WitnessRows

/-! Reading the original witness formula in terms of column edges.
The reverse direction lets the original formula serve as the induction
predicate at nonstandard distances. -/
namespace LTF.TOP3.Command
open Laver.Arith
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table Act Digit ColumnM sat_action sat_read sat_below sat_fixes)
open LTF.D.Internal (hitF guardF actionF witnessesF two)
open LTF.D.Internal.Exact (guardTarget guardOutput rowsEq hasRowAt rowAt)
variable {M : Type} [Ops M] [IsPA M] {R : Nat} {s t h H U V i k u v : M}
variable {C D : M → M}

def Saved (s H U : M) (C : M → M) := ∀ i, le i H → Digit s U i (C i)

noncomputable def read (s U i : M) :=
  open Classical in if e : ∃ x, Digit s U i x then Classical.choose e else num 0

theorem read_eq (d : Digit s U i u) : read s U i = u := by
  have e : ∃ x, Digit s U i x := ⟨u,d⟩
  rw [read,dif_pos e]
  exact (Classical.choose_spec e).unique d

theorem saved (hi : lt (num 0) H) (a : ColumnM H s U) : Saved s H U (read s U) := by
  intro i b
  have existsAt : ∃ x, Digit s U i x := by
    rcases zero_or_succ i with rfl|⟨j,rfl⟩
    · obtain ⟨x,_,e,_⟩ := a (num 0) hi
      exact ⟨_,e⟩
    · obtain ⟨_,x,_,e,_⟩ := a j (lt_of_lt_of_le (lt_succ_self _) b)
      exact ⟨_,e⟩
  obtain ⟨x,e⟩ := existsAt
  rw [read_eq e]
  exact e

private theorem increasing (a : ColumnM H s U) (di : Digit s U i u)
    (lt' : lt i k) (b : le k H) (dk : Digit s U k v) : lt u v := by
  let P (j : M) := le j H → lt i j → ∀ z, Digit s U j z → lt u z
  have d : Definable P := by unfold P le Digit; definable
  suffices step : P k from step b lt' v dk
  apply induction_on k d
  · exact fun _ e => (not_lt_zero _ e).elim
  intro j ih hj g z dz
  have jh := lt_of_lt_of_le (lt_succ_self j) hj
  obtain ⟨x,y,dx,dy,ltxy⟩ := a j jh
  rw [← dy.unique dz]
  rcases lt_succ.mp g with ij|rfl
  · exact lt_trans (ih (le_of_lt jh) ij x dx) ltxy
  · rwa [← di.unique dx] at ltxy

theorem makeFront (a : ColumnM H s U) (c : Saved s H U C) (b : le h (C (num 0))) :
    Front s h H C :=
  ⟨(c _ (le_refl _)).1,fun {_ _} lt' lk =>
    increasing a (c _ (le_trans (le_of_lt lt') lk)) lt' lk (c _ lk),b⟩

private theorem guardAt (ρ : Fin R → M) (s t q V i : Term R) :
    sat ρ (guardF s t q V i) ↔
      ∃ x z y, Digit (val ρ s) (val ρ V) (val ρ i) x ∧
        Digit (val ρ s) (val ρ V) (S (val ρ i)) z ∧
        Act (val ρ s) (val ρ t) (val ρ q) x y ∧ ¬ lt z y := by
  change sat ρ (.ex (guardTarget s.lift t.lift q.lift V.lift i.lift (.var 0))) ↔ _
  simp only [guardTarget,guardOutput,sat_ex,sat_and,sat_read,sat_action,
    Laver.Arith.next,val_lift,sat,val,ext_zero] <;> rfl

private def Raw (s t U V x r q : M) :=
  (lt q (pow (num 2) s) ∧ ∀ j, lt j x → Act s t q j j) ∧
  (∀ i, lt i (S r) → ∃ u v, Digit s U i u ∧ Digit s V i v ∧ Act s t q u v) ∧
  ∃ u v y, Digit s V r u ∧ Digit s V (S r) v ∧ Act s t q u y ∧ ¬ lt v y

private theorem rowsAt (ρ : Fin R → M) (H s t x U V : Term R) :
    sat ρ (witnessesF H s t x U V) ↔
      ∀ r, lt r (val ρ H) → ∃ q,
        Raw (val ρ s) (val ρ t) (val ρ U) (val ρ V) (val ρ x) r q := by
  rw [rowsEq]
  simp only [Raw,sat_below,hasRowAt,sat_ex,rowAt,sat_and,sat_fixes,
    LTF.D.Internal.Coordinates.transport,hitF,sat_action,sat_read,guardAt,
    Laver.Arith.next,two,val_lift,sat,val,ext_zero] <;> rfl

private theorem witnessAt (T : Table s t) (c : Saved s H U C) (d : Saved s H V D)
    (hi : lt i H) (q : M) :
    Raw s t U V (C (num 0)) i q ↔ Witness T i C D q := by
  constructor
  · rintro ⟨⟨small,fix⟩,move,x,z,y,dx,dz,act,le'⟩
    refine ⟨⟨small,fun j hj => ((T.graph small _ _).mp (fix j hj)).2.2⟩,?_,?_⟩
    · intro k hk
      obtain ⟨a,b,da,db,e⟩ := move k (lt_succ.mpr hk)
      have g := le_trans hk (le_of_lt hi)
      rw [da.unique (c k g),db.unique (d k g)] at e
      exact ((T.graph small _ _).mp e).2.2
    · rw [dx.unique (d _ (le_of_lt hi))] at act
      rw [dz.unique (d _ (succ_le_of_lt hi))] at le'
      rw [((T.graph small _ _).mp act).2.2]
      exact le_of_not_lt le'
  · rintro ⟨row,move,guard⟩
    have u := d _ (succ_le_of_lt hi)
    have a := d _ (le_of_lt hi)
    refine ⟨⟨row.small,?_⟩,?_,_,_,_,a,u,(T.graph row.small _ _).mpr
      ⟨a.1,lt_of_le_of_lt guard u.1,rfl⟩,not_lt_of_le guard⟩
    · intro j hj
      have b := lt_trans hj (c _ (zero_le _)).1
      exact (T.graph row.small _ _).mpr ⟨b,b,row.fix _ hj⟩
    · intro j hj
      have g := le_trans (lt_succ.mp hj) (le_of_lt hi)
      exact ⟨_,_,c j g,d j g,(T.graph row.small _ _).mpr
        ⟨(c j g).1,(d j g).1,move j (lt_succ.mp hj)⟩⟩

def edgeData (H s t U V : M) :=
  ∃ x y, Digit s U (num 0) x ∧ Digit s U H y ∧
    (∃ z, Digit s V (num 0) z ∧ lt y z) ∧
    ∀ i, lt i H → ∃ q, Raw s t U V x i q

theorem satEdge (ρ : Fin R → M) (a b e p q : Term R) :
    sat ρ (LTF.D.Internal.Supply.edge a b e p q) ↔
      edgeData (val ρ a) (val ρ b) (val ρ e) (val ρ p) (val ρ q) := by
  simp only [LTF.D.Internal.Supply.edge,sat_ex,sat_and,sat_read,rowsAt,sat,val_lift,val,ext_zero,
    edgeData] <;> rfl

theorem decodeEdge (T : Table s t) (f : Front s h H C)
    (g : Front s h H D) (c : Saved s H U C) (d : Saved s H V D) :
    edgeData H s t U V ↔ Edge T h H C D := by
  unfold edgeData
  constructor
  · rintro ⟨x,y,dx,dy,⟨z,dz,gap⟩,rows⟩
    rw [dx.unique (c _ (zero_le _))] at rows
    rw [dy.unique (c _ (le_refl _)),dz.unique (d _ (zero_le _))] at gap
    refine ⟨f,g,gap,fun i hi => ?_⟩
    obtain ⟨j,w⟩ := rows i hi
    exact ⟨j,(witnessAt T c d hi j).mp w⟩
  · intro w
    refine ⟨_,_,c _ (zero_le _),c _ (le_refl _),⟨_,d _ (zero_le _),w.sep⟩,fun i hi => ?_⟩
    obtain ⟨j,u⟩ := w.atPos i hi
    exact ⟨j,(witnessAt T c d hi j).mpr u⟩


theorem edgeAt (ρ : Fin R → M) (a b e p q : Term R)
    (T : Table (val ρ b) (val ρ e)) (f : Front (val ρ b) h (val ρ a) C)
    (g : Front (val ρ b) h (val ρ a) D) (c : Saved (val ρ b) (val ρ a) (val ρ p) C)
    (d : Saved (val ρ b) (val ρ a) (val ρ q) D) :
    sat ρ (LTF.D.Internal.Supply.edge a b e p q) ↔ Edge T h (val ρ a) C D := by
  exact (satEdge ..).trans (decodeEdge T f g c d)
#print axioms edgeAt
end LTF.TOP3.Command
