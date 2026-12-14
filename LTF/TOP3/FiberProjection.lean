import LTF.TOP3.FiberHalf

/-! T3-R. Every unsaturated action of one row transports both bit values
along the corresponding entry of the same row. The level needed in
the proof is extracted from this one table. -/
namespace LTF.TOP3.Trial.Binary
open Laver.Arith LTF.A.Model
open LTF.D.Internal (two valueF dividesF valueExists)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C)
open LTF.E.Coded.PAQuery (Digit Entry Act sat_entry sat_action dpAct dpEntry)


section
open LTF.D.Internal
open LTF.D.Internal.Step (residue residueAtValue)
open LTF.D.Internal.Exact (atLevels powerValue)
open LTF.D.Internal.Projection (environment residueCell)
variable {n : Nat}

private def small (d a b : Term n) := Form.and (.lt b d) (residue d a b)

private theorem descendRule (s c j t a b z x y w : Term n) :
    Proof [] (.imp (.and (tableOK s c) (.and (.lt j s)
      (.and (tableOK (Laver.Arith.next j) t) (.and (.lt a (two s)) (.and (.lt b (two s))
      (.and (small (two (Laver.Arith.next j)) a x)
      (.and (small (two (Laver.Arith.next j)) b y)
      (.and (small (two (Laver.Arith.next j)) z w) (C (two s) c a b z)))))))))
      (C (two (Laver.Arith.next j)) t x y w)) := by
  let d := two (Laver.Arith.next j)
  let p := Form.and (tableOK s c) (.and (.lt j s)
    (.and (tableOK (Laver.Arith.next j) t) (.and (.lt a (two s)) (.and (.lt b (two s))
    (.and (small d a x) (.and (small d b y) (.and (small d z w) (C (two s) c a b z))))))))
  have h := Proof.here p []
  have k := h.snd.snd.snd
  have q := k.snd.snd
  have r := q.snd.snd
  exact .intro (residueCell (t := environment (Laver.Arith.next j) s t c)
    (l := ⟨x,a⟩) (k := ⟨y,b⟩) (w := w) (z := z)
    (atLevels h.snd.fst h.fst h.snd.snd.fst)
    (.pair q.fst.fst (.pair k.fst q.fst.snd))
    (.pair q.snd.fst.fst (.pair k.snd.fst q.snd.fst.snd)) r.snd r.fst.fst r.fst.snd)

private theorem midpointRule (s j z : Term n) :
    Proof [] (.imp (valueF s j z) (residue (two (Laver.Arith.next j)) z (two j))) :=
  .intro (residueAtValue (.here _ _))

private theorem topRule (j : Term n) :
    Proof [] (valueF (Laver.Arith.next j) j (two j)) :=
  powerValue (selfNext j)

end

variable {M : Type} [Ops M] [IsPA M] {s c t a b x y i j z w u v k l : M}


theorem descend (h : Table s c) (g : Table (S j) t) (l : lt j s)
    (ha : lt a (pow (num 2) s)) (hb : lt b (pow (num 2) s))
    (ra : Rem (S j) a x) (rb : Rem (S j) b y) (rz : Rem (S j) z w)
    (e : Entry s c a b z) : Entry (S j) t x y w := by
  let ρ := ext w (ext y (ext x (ext z (ext b (ext a (ext t (ext j (ext c (ext s Fin.elim0)))))))))
  have f := sound (descendRule (n := 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5)
    (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) ρ
  simp only [sat,sat_and,sat_ex,tableAt,C,sat_entry,small,D.Internal.Step.residue,
    val_lift] at f
  exact f ⟨h,l,g,ha,hb,ra,rb,rz,e⟩

theorem midpoint (h : Table s c) (g : Table (S j) t)
    (ha : lt a (pow (num 2) s)) (r : Rem (S j) a x) (f : Act s c a i j) :
    Act (S j) t x i j ∧ Entry (S j) t x (pow (num 2) i) (pow (num 2) j) := by
  have ib := lt_succ.mpr (weak h ha f)
  obtain ⟨ht,z,e,jb,v⟩ := f
  have p := sound (midpointRule (n := 3) (.var 2) (.var 1) (.var 0))
    (ext z (ext j (ext s Fin.elim0)))
  simp only [sat,sat_ex,sat_and,D.Internal.Step.residue,valueF,dividesF,val_lift] at p
  have rz : Rem (S j) z (pow (num 2) j) :=
    ⟨pow_lt_pow_two (lt_succ_self j),p ⟨jb,v⟩⟩
  have ri : Rem (S j) (pow (num 2) i) (pow (num 2) i) :=
    ⟨pow_lt_pow_two ib,num 0,by rw [mul_zero,add_zero]⟩
  have mid := descend h g jb ha (pow_lt_pow_two ht) r ri rz e
  have k := sound (topRule (n := 1) (.var 0)) (ext j Fin.elim0)
  simp only [sat,sat_ex,sat_and,valueF,dividesF,val_lift] at k
  exact ⟨⟨ib,_,mid,k⟩,mid⟩

/-- Both bit values are preserved, at every image position. No claim
is made about positions in the gaps of the action. -/
theorem bitTransport (h : Table s c) (ha : lt a (pow (num 2) s))
    (hb : lt b (pow (num 2) s)) (f : Act s c a i j) (e : Entry s c a b z) :
    bit b i ↔ bit z j := by
  obtain ⟨_,_,jb,_⟩ := f.2
  obtain ⟨t,g⟩ := tableBelow h jb
  obtain ⟨x,ra⟩ := remainder (S j) a
  obtain ⟨y,rb⟩ := remainder (S j) b
  obtain ⟨w,rz⟩ := remainder (S j) z
  obtain ⟨q,p⟩ := midpoint h g ha ra f
  have k := descend h g jb ha hb ra rb rz e
  exact (rb.keeps q.1).trans ((halves g ra.1 q p rb.1 k).trans
    (rz.keeps (lt_succ_self _)).symm)

#print axioms descend
#print axioms midpoint
#print axioms bitTransport
end LTF.TOP3.Trial.Binary
