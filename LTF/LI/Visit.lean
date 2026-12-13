import LTF.LI.Inclusion
import LTF.D.Mark

/-! Changing a visit's marker and last coordinate preserves the very
same walk, row, columns, time, trial and fixed test coordinate. The
fresh label must stay out of the reserved descriptor branch. -/
namespace LTF.LI
open Laver.Arith LTF.A.Model
open LTF.Endpoint (q source)
open LTF.G.UnitPA.Coded (visit tests parameters visitTest walk edgeF samePrefix movedPrefix
  code truthTag reading sat_read)
open LTF.D.Internal (below fixesF fixBody two upTerm consT)
open LTF.D.Internal.Block (readSub)
open LTF.D.Internal.Coordinates (actionSub familySub hitSub)
open LTF.D.Internal.Supply (hide column adjacent radix)

set_option maxRecDepth 4096
variable {n m : Nat}

/- The support calculation follows LT3.Visit. Its public visitChange
changes only y. Here both the cell and the enclosing label change. -/
private theorem edgeSub (s H T U V : Term n) (f : Laver.Arith.Sub n m) :
    (edgeF s H T U V).sub f = edgeF (s.sub f) (H.sub f) (T.sub f) (U.sub f) (V.sub f) := by
  simp only [edgeF, tests, List.foldr, column, adjacent, D.Internal.Supply.edge,
    below, Form.and, Form.ex, Form.sub, familySub, readSub, Laver.Arith.next,
    Term.sub, upTerm] <;> rfl

private theorem walkSub (s H T X C A : Term n) (f : Laver.Arith.Sub n m) :
    (walk s H T X C A).sub f = walk (s.sub f) (H.sub f) (T.sub f) (X.sub f)
      (C.sub f) (A.sub f) := by
  simp only [walk, tests, List.foldr, adjacent, below, Form.and, Form.ex, Form.sub,
    edgeSub, readSub, radix, Laver.Arith.next, Term.sub, upTerm] <;> rfl

private theorem testSub (s H T B O P c R w A C X : Term n) (f : Laver.Arith.Sub n m) :
    (visitTest s H T B O P c R w A C X).sub f = visitTest (s.sub f) (H.sub f)
      (T.sub f) (B.sub f) (O.sub f) (P.sub f) (c.sub f) (R.sub f) (w.sub f)
      (A.sub f) (C.sub f) (X.sub f) := by
  simp only [visitTest, tests, List.foldr, samePrefix, movedPrefix, fixesF, fixBody, two,
    below, Form.and, Form.ex, Form.sub, edgeSub, walkSub, readSub, actionSub, hitSub,
    Laver.Arith.next, Term.sub, upTerm] <;> rfl

private def tailTest : Form 28 :=
  tests [D.Internal.readF (radix (.var 14) (.var 13)) (.var 9) (.var 15) (.var 6),
    visitTest (.var 14) (.var 13) (.var 12) (.var 11) (.var 8) (.var 7)
      (.var 4) (.var 6) (.var 3) (.var 2) (.var 1) (.var 0)]

private def clear : Laver.Arith.Sub 28 28 :=
  fun i => if i.val = 5 ∨ i.val = 19 then .num 0 else .var i

private theorem support : tailTest.sub clear = tailTest := by
  simp only [tailTest,tests,List.foldr,Form.and,Form.sub,testSub,readSub,radix,Term.sub] <;> rfl

variable {M : Type} [Ops M]

private theorem sameTail (σ τ : Fin 28 → M)
    (e : (fun i => val σ (clear i)) = (fun i => val τ (clear i))) :
    sat σ tailTest ↔ sat τ tailTest := by
  rw [← support,sat_sub,sat_sub,e]

private def agree (k : Nat) (σ τ : Fin n → M) :=
  ∀ i : Fin n, ¬ (i.val + k = 5 ∨ i.val + k = 19) → σ i = τ i

omit [Ops M] in
private theorem step {k : Nat} {σ τ : Fin n → M} {x y : M}
    (h : k = 5 ∨ k = 19 ∨ x = y) (t : agree (k+1) σ τ) :
    agree k (ext x σ) (ext y τ) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro no
    have ne : ¬ (k = 5 ∨ k = 19) := by simpa using no
    rcases h with e|e|e
    · exact (ne (.inl e)).elim
    · exact (ne (.inr e)).elim
    · exact e
  · intro no
    exact t j (by simpa only [Fin.val_succ,Nat.succ_add,Nat.add_succ] using no)

private theorem agreeTail {σ τ : Fin 28 → M} (h : agree 0 σ τ) :
    sat σ tailTest ↔ sat τ tailTest := by
  apply sameTail
  funext i
  unfold clear
  split
  · rfl
  · rename_i no
    exact h i no

private theorem testCons (σ : Fin n → M) (b : Form n) (bs : List (Form n)) :
    sat σ (tests (b :: bs)) ↔ sat σ b ∧ sat σ (tests bs) :=
  sat_and σ b (tests bs)

private theorem readRecord (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) E.Coded.readAt) :
    sat (ext z ρ) q.record := by
  change sat _ E.Coded.record
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub]
  simp only [E.Coded.readAt, E.Coded.usingZ, E.Coded.lookup,
    E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at h ⊢
  obtain ⟨s,H,N,B,P,X,L,R,trial,desc,_⟩ := h
  exact ⟨s,H,N,B,P,X,L,R,trial,desc⟩

def input (ρ : Fin 8 → M) (z y : M) :=
  ext y (ext (val ρ G.UnitPA.Data.zero) (ext (val ρ source.start) (ext z ρ)))

def activeAt (ρ : Fin 8 → M) (z : M) :=
  let σ := input ρ z (num 0)
  sat (ext (val σ source.query.answer) σ) source.visit

theorem atInput (ρ : Fin 8 → M) (z y : M) (no : ¬ sat (ext z ρ) q.record) :
    sat (ext (val (input ρ z y) source.query.answer) (input ρ z y)) source.visit ↔
      (sat (ext z ρ) truthTag ∧
        sat (ext (val (input ρ z (num 0)) source.query.answer) (input ρ z (num 0))) visit) := by
  let k := val ρ source.start
  let x := val ρ G.UnitPA.Data.zero
  let t := val (input ρ z (num 0)) source.query.answer
  change sat (ext t (ext y (ext x (ext k (ext z ρ))))) (reading E.Coded.readAt) ↔ _
  simp only [reading,sat_and,sat,sat_lift]
  have same := LT3.visitChange (ext x (ext k (ext z ρ))) t y (num 0)
  constructor
  · intro h
    have tag : sat (ext z ρ) truthTag := Classical.byContradiction fun neg =>
      no (readRecord ρ z k x y t (h.2 neg))
    exact ⟨tag,same.mp (h.1 tag)⟩
  · exact fun h => ⟨fun _ => same.mpr h.2,fun neg => (neg h.1).elim⟩

/-- The only field required of the replacement cell is the original
fixed coordinate at index 1. -/
theorem replaceCell [IsPA M] (ρ : Fin 8 → M) (z : M) (no : ¬ sat (ext z ρ) q.record)
    (h : activeAt ρ z) :
    ∃ c b, ∀ D, Gets D (num 1) c → ¬ sat (ext (pair D b) ρ) q.record →
      activeAt ρ (pair D b) := by
  have v := ((atInput ρ z (num 0) no).mp h).2
  simp only [visit,hide,sat_ex,testCons,sat_read] at v
  obtain ⟨s,H,N,B,P,X,U,V,T,C,c,w,A,F,S,par,_,_,hr,ht,he⟩ := v
  let payload := pair (ρ 3) (pair U (pair V P))
  let b := pair (num 0) payload
  let time := val (input ρ z (num 0)) source.query.answer
  let σ (D Z : M) : Fin 28 → M :=
    ext S (ext F (ext A (ext w (ext c (ext D (ext T (ext V (ext U (ext X
      (ext P (ext B (ext N (ext H (ext s
        (ext time (input ρ Z (num 0)))))))))))))))))
  have old : sat (σ C z) tailTest := by
    simp only [tailTest,testCons]
    exact ⟨hr,ht,he⟩
  refine ⟨c,b,?_⟩
  intro D digit fresh
  apply (atInput ρ (pair D b) (num 0) fresh).mpr
  constructor
  · simp only [truthTag,sat_ex]
    exact ⟨D,payload,Eq.refl _⟩
  · have eq : agree 0 (σ C z) (σ D (pair D b)) := by
      dsimp only [σ,input]
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inl rfl) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inr rfl)) ?_
      refine step (.inr (.inl rfl)) ?_
      exact fun _ _ => rfl
    have repl := (agreeTail eq).mp old
    simp only [tailTest,testCons] at repl
    simp only [visit,hide,sat_ex,testCons,sat_read]
    refine ⟨s,H,N,B,P,X,U,V,T,D,c,w,A,F,S,?_,Eq.refl _,digit,repl⟩
    simp only [parameters,testCons,sat_read] at par ⊢
    exact par

end LTF.LI
