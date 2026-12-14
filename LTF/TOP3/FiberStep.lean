import LTF.TOP3.TrialProject

/-! T3-R. Model-level entry rules at an arbitrary row and column of
one fixed finite table. A positive successor value strictly exceeds
its predecessor, whether or not that predecessor is zero. -/
namespace LTF.TOP3.Trial.Binary
open Laver.Arith LTF.A.Model
open LTF.D.Internal (two valueF dividesF valueExists)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C)
open LTF.E.Coded.PAQuery (Digit Entry Act sat_entry sat_action dpAct dpEntry)

section
open LTF.D.Internal
open LTF.D.Internal.Step
variable {n : Nat}

private theorem zeroRule (s c a : Term n) :
    Proof [] (.imp (.and (tableOK s c) (.lt a (two s))) (C (two s) c a (.num 0) (.num 0))) := by
  let h := Proof.here (.and (tableOK s c) (.lt a (two s))) []
  exact .intro (zeroColumn h.fst.snd.snd.snd h.fst.snd.fst h.snd)

private theorem findRule (s c a b : Term n) :
    Proof [] (.imp (.and (tableOK s c) (.and (.lt a (two s)) (.lt b (two s))))
      (.ex (datum (two s.lift) c.lift a.lift b.lift (.var 0)))) := by
  let h := Proof.here (.and (tableOK s c) (.and (.lt a (two s)) (.lt b (two s)))) []
  exact .intro (findEntry h.fst.snd.snd.snd h.fst.snd.fst h.snd.fst h.snd.snd)

private theorem riseRule (s c a b x u : Term n) :
    Proof [] (.imp (.and (tableOK s c) (.and (.lt a (two s)) (.and (.lt b (two s))
      (.and (.lt (Laver.Arith.next b) (two s)) (.and (C (two s) c a b x)
        (C (two s) c a (.num 1) u))))))
      (.ex (.and (.lt (.var 0) (two s.lift))
        (.and (C (two s.lift) c.lift a.lift (Laver.Arith.next b.lift) (.var 0))
          (C (two s.lift) c.lift x.lift u.lift (.var 0)))))) := by
  let d := two s
  let p := Form.and (tableOK s c) (.and (.lt a d) (.and (.lt b d)
    (.and (.lt (Laver.Arith.next b) d) (.and (C d c a b x) (C d c a (.num 1) u)))))
  have h := Proof.here p []
  have f := h.fst.snd.snd.snd
  have one := h.fst.snd.fst
  have r := h.snd.snd.snd
  have col := (firstAt d c b f h.snd.snd.fst).fst.mp r.fst
  have step := (dynamicStep d c a b x u (Laver.Arith.next b)).closed.mp f
  exact .intro ((step.mp (.pair h.snd.fst (.pair h.snd.snd.fst one))).mp (.pair col r.snd))

end

variable {M : Type} [Ops M] [IsPA M] {s c t a b x y i j z w u v k l : M}


theorem find (h : Table s c) (ha : lt a (pow (num 2) s)) (hb : lt b (pow (num 2) s)) :
    ∃ x, lt x (pow (num 2) s) ∧ Entry s c a b x ∧ (x ≠ num 0 → lt a x) := by
  have f := sound (findRule (n := 4) (.var 3) (.var 2) (.var 1) (.var 0))
    (ext b (ext a (ext c (ext s Fin.elim0))))
  simp only [sat,sat_and,sat_ex,tableAt,D.Internal.Step.datum,D.Internal.Step.grows,
    C,sat_entry,val_lift] at f
  exact f ⟨h,ha,hb⟩

theorem value (h : Table s c) (ha : lt a (pow (num 2) s)) (hb : lt b (pow (num 2) s)) :
    ∃ x, lt x (pow (num 2) s) ∧ Entry s c a b x := by
  obtain ⟨x,hx,z,_⟩ := find h ha hb
  exact ⟨x,hx,z⟩

theorem valueLt (h : Table s c) (ha : lt a (pow (num 2) s)) (hb : lt b (pow (num 2) s))
    (g : Entry s c a b x) : lt x (pow (num 2) s) := by
  obtain ⟨r,hr,t⟩ := value h ha hb
  rw [Digit.unique g t]
  exact hr

theorem zero (h : Table s c) (ha : lt a (pow (num 2) s)) :
    Entry s c a (num 0) (num 0) := by
  let ρ := ext a (ext c (ext s Fin.elim0))
  have f := sound (zeroRule (n := 3) (.var 2) (.var 1) (.var 0)) ρ
  simp only [sat,sat_and,tableAt,C,sat_entry] at f
  exact f ⟨h,ha⟩

theorem rise (h : Table s c) (ha : lt a (pow (num 2) s)) (hb : lt (S b) (pow (num 2) s))
    (g : Entry s c a b x) (k : Entry s c a (S b) z) (ne : z ≠ num 0) : lt x z := by
  obtain ⟨u,hu,cu⟩ := value h ha (tableOne h)
  have b0 := lt_trans (lt_succ_self _) hb
  let ρ := ext u (ext x (ext b (ext a (ext c (ext s Fin.elim0)))))
  have f := sound (riseRule (n := 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1)
    (.var 0)) ρ
  simp only [sat,sat_and,sat_ex,tableAt,C,sat_entry,val_lift] at f
  obtain ⟨y,_,cy,r⟩ := f ⟨h,ha,b0,hb,g,cu⟩
  obtain ⟨w,_,cw,t⟩ := find h (valueLt h ha b0 g) hu
  have eq : z = w := (Digit.unique k cy).trans (Digit.unique r cw)
  subst w
  exact t ne

#print axioms value
#print axioms rise
end LTF.TOP3.Trial.Binary
