import LTF.TOP2.LanguageDispatchBook
import LTF.TOP2.BranchTicket

/-!
# Signed set formulas on one priced orbit point

The command principles are the original flip equation, sign clash,
implication clash and the two specializations of Reject.now to the
negative antecedent and the positive consequent. The universal uses
the actual column change and the counterexample installed before the
two common steps. Only its queried instances are required to be in
the decision prefix.
-/
namespace LTF.TOP2.Branch.Raw
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.LA2.Checker (opposite arrow)
open Slots (Columns Layout Offers)
open Price (Book Persists Exclusive)
variable {M W : Type} [Ops M] {ps : List Fm} {p : Fm}
    {step : M → W → W → Prop} {pos neg : M → W → Prop}
    {P : W → Prop} {k n d u : M} {R : Layout M W} {ρ : Fin 8 → M}
    {x y : W}

theorem coversList (hp : p ∈ ps) : ∀ q ∈ tree p, q ∈ ps.flatMap tree :=
  fun _ h => List.mem_flatMap.mpr ⟨p,hp,h⟩

theorem closedList (ps : List Fm) : ClosedInputs (ps.flatMap tree) := by
  intro i p h
  obtain ⟨q,hq,m⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨q,hq,containsTree q m⟩

structure Rules (step : M → W → W → Prop) (pos neg : M → W → Prop) (d : M) : Prop where
  clash : Exclusive pos neg d
  flip : ∀ {a}, lt (opposite a) d → ∀ w, pos (opposite a) w ↔ neg a w
  block : ∀ {a b}, lt (arrow a b) d → ∀ {w}, pos a w ∧ neg b w → pos (arrow a b) w → False
  left : ∀ {a b}, lt (arrow a b) d →
    (∀ {w}, neg a w → pos a w ∧ neg b w → False) →
    ∀ {x y}, step (num 1) x y → neg a x → pos (arrow a b) y
  right : ∀ {a b}, lt (arrow a b) d →
    (∀ {w}, pos b w → pos a w ∧ neg b w → False) →
    ∀ {x y}, step (num 1) x y → pos b x → pos (arrow a b) y

variable [IsPA M]

theorem scanned (C : Columns R pos neg) (room : R.width = Demand.depth ps ρ k)
    (full : ClosedInputs ps) (offer : Offers R ps k P pos neg step)
    (laws : Rules step pos neg R.width)
    (xy : step (num 1) x y)
    (s : Price.Signed (positive ps pos) (negative ps neg) (request ps neg) x y k u)
    (p : Fm) (all : ∀ q ∈ tree p, q ∈ ps) : Signed k (bit u) p := by
  have depth : le (Demand.depth ps ρ k) R.width := by rw [room]; exact le_refl _
  have low {q : Fm} (hq : q ∈ ps) (θ : Nat → M) (h : lt (address q θ) k) :
      lt (run q θ) R.width :=
    lt_of_lt_of_le ((cmd hq θ).low (ext k ρ) (.var 0) h) depth
  induction p with
  | eq i j | mem i j => exact trivial
  | neg p ih =>
    have parent := all _ (root (.neg p))
    have sub : ∀ q ∈ tree p, q ∈ ps := fun _ h => all _ (.tail _ h)
    have child := sub _ (root p)
    refine ⟨ih sub,?_⟩
    intro θ
    change lt (address (.neg p) θ) k → lt (address p θ) k →
      (bit u (address (.neg p) θ) ↔ ¬ bit u (address p θ))
    intro hc ha
    refine s.flip hc ha ?_
    rw [positiveAt pos (cmd parent θ),negativeAt neg (cmd child θ)]
    exact laws.flip (a := run p θ) (low parent θ hc) y
  | imp p q ih jh =>
    have parent := all _ (root (.imp p q))
    have first : ∀ t ∈ tree p, t ∈ ps := fun _ h =>
      all _ (.tail _ (List.mem_append.mpr (.inl h)))
    have second : ∀ t ∈ tree q, t ∈ ps := fun _ h =>
      all _ (.tail _ (List.mem_append.mpr (.inr h)))
    have l := first _ (root p)
    have r := second _ (root q)
    refine ⟨ih first,jh second,?_⟩
    intro θ
    change lt (address (.imp p q) θ) k → lt (address p θ) k → lt (address q θ) k →
      (bit u (address (.imp p q) θ) ↔ (bit u (address p θ) → bit u (address q θ)))
    intro hc ha hb
    have size : lt (arrow (run p θ) (run q θ)) R.width := low parent θ hc
    refine s.arrow ha hb hc xy (exclusive ρ depth laws.clash) ?_ ?_ ?_
    · rw [positiveAt pos (cmd l θ),negativeAt neg (cmd r θ),positiveAt pos (cmd parent θ)]
      exact laws.block size
    · rw [negativeAt neg (cmd l θ),positiveAt pos (cmd l θ),negativeAt neg (cmd r θ),
        positiveAt pos (cmd parent θ)]
      exact fun exclude => laws.left size exclude
    · rw [positiveAt pos (cmd r θ),positiveAt pos (cmd l θ),negativeAt neg (cmd r θ),
        positiveAt pos (cmd parent θ)]
      exact fun exclude => laws.right size exclude
  | all i p ih =>
    have parent := all _ (root (.all i p))
    have sub : ∀ q ∈ tree p, q ∈ ps := fun _ h => all _ (.tail _ h)
    have child := sub _ (root p)
    refine ⟨ih sub,?_⟩
    intro θ
    let a := address (.all i p) θ
    let subAt := fun j => address p (setAt θ i j)
    change lt a k → (∀ j, lt (subAt j) k → bit u a → bit u (subAt j)) ∧
      (lt (subAt (counter a)) k → ¬ bit u a → ¬ bit u (subAt (counter a)))
    intro hc
    refine s.universal hc (fun j => address p (setAt θ i j)) (counter (address (.all i p) θ))
      ?_ ?_
    · intro j hj
      change negative ps neg (address p (setAt θ i j)) y →
        positive ps pos (address (.all i p) θ) y → False
      rw [negativeAt neg (cmd child (setAt θ i j)),positiveAt pos (cmd parent θ)]
      exact fun bad hit => offer.veto parent hc (C.counterAt room full parent hc hj bad) hit
    · intro _
      let j := counter (address (.all i p) θ)
      change request ps neg (address (.all i p) θ) y →
        negative ps neg (address p (setAt θ i j)) y
      rw [requestAt neg (inst parent θ),negativeAt neg (cmd child (setAt θ i j))]
      exact id

/-- One realization, including its two common steps, for every formula
whose tree is in ps. The point y and bit vector u precede all choices
of formulas, assignments and queried addresses. -/
theorem settle (b : Book step P pos neg R.width)
    (C : Columns R pos neg) (room : R.width = Demand.depth ps ρ k)
    (full : ClosedInputs ps) (offer : Offers R ps k P pos neg step)
    (laws : Rules step pos neg R.width)
    (split : ∀ {m w v}, step (add (num 1) m) w v →
      ∃ t, step (num 1) w t ∧ step m t v)
    (keep : Persists step P)
    (keepPos : ∀ c, lt c R.width → Persists step (pos c))
    (keepNeg : ∀ c, lt c R.width → Persists step (neg c))
    (start : ∃ w v, step (Price.cost k n) w v ∧ P w) :
    ∃ w x y v z u, step (num 1) w x ∧ step (num 1) x y ∧ step n y v ∧ P y ∧
      b.window n z ∧ b.code y z ∧ lt u (pow (num 2) k) ∧
      Price.Signed (positive ps pos) (negative ps neg) (request ps neg) x y k u ∧
      (∀ p, (∀ q ∈ tree p, q ∈ ps) → Signed k (bit u) p) ∧
      (∀ i c, lt i k → Cmd ps i c → (bit u i ↔ b.pos c z) ∧ (¬ bit u i ↔ b.neg c z)) ∧
      ∀ i c, lt i k → Inst ps i c → (¬ bit u i ↔ b.neg c z) := by
  have depth : le (Demand.depth ps ρ k) R.width := by rw [room]; exact le_refl _
  obtain ⟨w,x,y,v,z,u,wx,xy,yv,ok,window,atY,bound,s,ordinary,special⟩ :=
    pay b ρ depth full (C.tickets room full offer) split keep keepPos keepNeg laws.clash
      (C.exclude room full offer laws.clash) (C.recover room full offer keepNeg) start
  exact ⟨w,x,y,v,z,u,wx,xy,yv,ok,window,atY,bound,s,
    scanned C room full offer laws xy s,ordinary,special⟩

#print axioms settle
#print axioms closedList
#print axioms scanned
end LTF.TOP2.Branch.Raw
