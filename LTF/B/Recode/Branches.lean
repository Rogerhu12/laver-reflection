import LTF.B.Recode.Horn

namespace LTF.B.Recode
open Laver.Arith (Term)
open LTF.A.Model
open Internal
variable {M : Type} [Ops M] {n : Nat}

def arrow (a b : M) := pair (num 3) (pair a (pair b (num 0)))

def Reads (P Has : M → Prop) := ∀ d w l q,
  P (pair (num 0) (pair d (pair w (pair l (pair q (num 0)))))) → Has q

def Scan (Has : M → Prop) := ∀ {m} (ρ : Fin m → M) (d q : Term m),
  sat ρ ((Raw.verify embedding).graph (pairT d q) (.num 1)) → Has (val ρ q)

def Modus (Has : M → Prop) := ∀ {a b}, Has (arrow a b) → Has a → Has b

variable [IsPA M] {P Has : M → Prop} {cs : List Clause}

theorem fromRecord (hP : Definable P) (zero : P (num 0))
    (ok : ∀ C ∈ cs, StableOn P C) (read : Reads P Has)
    (ρ : Fin n → M) (p : RecT n) (q : Term n)
    (h : sat ρ (Horn.prov cs (verified p q))) : Has (val ρ q) :=
  read (val ρ p.tape) (val ρ p.span) (val ρ p.len) (val ρ q)
    (hornElim hP zero ok ρ _ h)

theorem fromFixed (hP : Definable P) (zero : P (num 0))
    (ok : ∀ C ∈ cs, StableOn P C) (read : Reads P Has)
    (ρ : Fin n → M) (d q : Term n) (h : sat ρ (accepts cs d q)) : Has (val ρ q) := by
  let p : RecT (n+2) := ⟨d.lift.lift,.var 1,.var 0,q.lift.lift⟩
  change sat ρ (.ex (.ex (Horn.prov cs (verified p q.lift.lift)))) at h
  rw [sat_ex] at h
  obtain ⟨w,hw⟩ := h
  rw [sat_ex] at hw
  obtain ⟨l,hl⟩ := hw
  have r := fromRecord hP zero ok read (ext l (ext w ρ)) p q.lift.lift hl
  rw [val_lift,val_lift] at r
  exact r

/-- The middle certificate contains the full raw check. The left and
right certificates are two different applications of Horn elimination. -/
theorem fromBody (hP : Definable P) (zero : P (num 0))
    (ok : ∀ C ∈ cs, StableOn P C) (read : Reads P Has) (scan : Scan Has) (mp : Modus Has)
    (ρ : Fin n → M) (d q : Term n) (p u v : RecT n) (a b : Term n)
    (h : sat ρ (Splice.body cs d q p u v a b)) : Has (val ρ q) := by
  simp only [Splice.body,Raw.checked,sat_and] at h
  obtain ⟨hp,⟨hu,_⟩,hv,_⟩ := h
  have left := fromRecord hP zero ok read ρ p (nodeT 3 [a,nodeT 3 [b,q]]) hp
  have middle := scan ρ u.tape a hu
  have right := fromRecord hP zero ok read ρ v b hv
  have t := @mp (val ρ a) (arrow (val ρ b) (val ρ q)) left middle
  exact @mp (val ρ b) (val ρ q) t right

theorem fromSplice (hP : Definable P) (zero : P (num 0))
    (ok : ∀ C ∈ cs, StableOn P C) (read : Reads P Has) (scan : Scan Has) (mp : Modus Has)
    (ρ : Fin n → M) (d q : Term n) (h : sat ρ (splice cs d q)) : Has (val ρ q) := by
  unfold splice at h
  obtain ⟨v,hv⟩ := satBlockEx (w := 14) ρ _ h
  unfold Splice.block at hv
  have r := fromBody hP zero ok read scan mp (A.Model.join ρ v)
    (upN 14 d) (upN 14 q) _ _ _ _ _ hv
  rw [valUp] at r
  exact r

/-- All three disjuncts of prfAt yield the very same requested conclusion.
The ordinary simulation and the invariant for the fixed rules are separate. -/
theorem fromPrfAt (hP : Definable P) (zero : P (num 0))
    (ok : ∀ C ∈ Replay.fixedRules, StableOn P C) (read : Reads P Has)
    (scan : Scan Has) (mp : Modus Has) (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ (prfAt d q)) : Has (val ρ q) := by
  unfold prfAt Raw.unionF at h
  by_cases hn : sat ρ ((Raw.verify embedding).graph (pairT d q) (.num 1))
  · exact scan ρ d q hn
  by_cases hf : sat ρ (accepts Replay.fixedRules d q)
  · exact fromFixed hP zero ok read ρ d q hf
  exact fromSplice hP zero ok read scan mp ρ d q (h hn hf)

end LTF.B.Recode
