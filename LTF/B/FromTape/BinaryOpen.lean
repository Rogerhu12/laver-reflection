import LTF.B.FromTape.BinaryView

/-! Open the output slot, then the left and right operands. The
operands use common names above the context and above the output.
Both original graph codes are below the output temporary. -/
namespace LTF.B.FromTape.Witness.Walk.Binary
open LTF.A.Model
open Source (equal negS impS allS andS exS)
open Translate (high loc opAt)
open Translate.Graph (binaryValue)
open Change (Result diff)
open Fresh (Shift)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] [IsPA M] {d z j y f g p q x t i a b c r s u v w C : M}
variable {src : M → M → M → M → M} {dst : B.ArithGraph.Ternary}

private theorem firstSlot (ne : y ≠ x) (silent : Stable x g)
    (tail : Result x t a b)
    (h : Shift x t (exS y (andS f (andS g a))) s) :
    ∃ m, s = exS y (andS m (andS g b)) ∧ Shift x t f m := by
  obtain ⟨_,rfl,opened⟩ := Change.pullEx (i := y)
    (a := andS f (andS g a)) ne h
  obtain ⟨m,n,rfl,hm,hn⟩ := Change.pullConj (a := f) (c := andS g a) opened
  have e := ((silent t).conj tail) n hn
  subst n
  exact ⟨m,rfl,hm⟩

private theorem secondSlot (silent : Stable y f) (tail : Result y t a b)
    (h : Shift y t (andS f (andS g a)) s) :
    ∃ m, s = andS f (andS m b) ∧ Shift y t g m := by
  obtain ⟨r,_,rfl,hr,rest⟩ := Change.pullConj (a := f) (c := andS g a) h
  obtain ⟨m,n,rfl,hm,hn⟩ := Change.pullConj (a := g) (c := a) rest
  have e := silent t r hr
  have k := tail n hn
  subst r n
  exact ⟨m,rfl,hm⟩

private def Released (C z y f p : M) := ∀ t a b,
  lt C t → lt (num 7) t → lt (high y) t →
    Shift z t f a → Shift (high y) t p b → Output C t a b

private theorem release (h : NaturalValue d z y f p) (run : Run d f p C a b) :
    Released C z y a b := fun t i j fc small bound hs hu =>
  ⟨(h.1.2.2.2.2 C a b run).2.2 t i j hs hu,h.2 C a b run t i j fc small bound hs hu⟩

private theorem twoSlots (law : Law src dst)
    (formed : Formed f ∧ Formed p) (formed' : Formed g ∧ Formed q)
    (sa : Stable (S (S z)) f) (sm : Stable (high (S j)) p)
    (sb : Stable (S z) g) (sn : Stable (high j) q)
    (first : Released C (S z) j f p) (second : Released C (S (S z)) (S j) g q)
    (old : lt (src (S z) (S (S z)) z (S (S (S z)))) t)
    (code : lt (Slots.code dst) t) (small : lt (num 7) t)
    (ls : lt (S (S z)) t) (lt' : lt (high (S j)) t) :
    Output C t
      (row (S z) (S (S z)) f g (src (S z) (S (S z)) t (S (S (S z)))))
      (row (high j) (high (S j)) p q (placed dst (high j) (high (S j)) t)) := by
  have ws := Syntax.ex (S (S z)) (Syntax.conj formed.1 (Syntax.conj formed'.1
    (law.formed (S z) (S (S z)) t (S (S (S z))))))
  have wt := Syntax.ex (high (S j)) (Syntax.conj formed.2 (Syntax.conj formed'.2
    (formedPlaced dst (high j) (high (S j)) t)))
  obtain ⟨l,hl⟩ := Fresh.openAt (num 2) (Syntax.code (dst (j := 3) 0 1 2).body) code
  refine close (x := S z) (y := high j) (pair t l) ws wt ?_
  intro x r w fc low hs hu
  have tx := lt_trans (fst_lt_pair _ _) low
  obtain ⟨l',hl'⟩ := Fresh.openAt (num 0) hl.view.2.2.1 (lt_trans (snd_lt_pair _ _) low)
  have ns := lt_succ_self (S z)
  have nt := Bounded.highLt (lt_succ_self j)
  have h₁ := law.move (lt_trans ns (lt_succ_self _)) (moveName (S z) x)
    (fixName x (diff ns).symm) (fixName x (diff (lt_trans ns ls)).symm)
  have h₂ := movePlaced dst (Slots.outside j) (moveName (high j) x)
    (fixName x (diff nt).symm) (fixName x (diff (lt_trans nt lt')).symm)
  obtain ⟨a,rfl,ha⟩ := firstSlot (diff ns).symm sb h₁ hs
  obtain ⟨m,rfl,hm⟩ := firstSlot (diff nt).symm sn h₂ hu
  have left := first x a m fc (lt_trans small tx) (lt_trans nt (lt_trans lt' tx)) ha hm
  have sa' := sa.after (diff (lt_trans ls tx)) ha
  have sm' := sm.after (diff (lt_trans lt' tx)) hm
  have isrc := Syntax.conj ha.view.2.2.1
    (Syntax.conj formed'.1 (law.formed x (S (S z)) t (S (S (S z)))))
  have idst := Syntax.conj hm.view.2.2.1
    (Syntax.conj formed'.2 (formedPlaced dst x (high (S j)) t))
  refine close (x := S (S z)) (y := high (S j)) (pair x l') isrc idst ?_
  intro y r w fc bound hs hu
  have xy := lt_trans (fst_lt_pair _ _) bound
  obtain ⟨l'',hl''⟩ := Fresh.openAt (num 1) hl'.view.2.2.1 (lt_trans (snd_lt_pair _ _) bound)
  have k₁ := law.move (lt_succ_self (S (S z))) (fixName y (diff (lt_trans ls tx)).symm)
    (moveName (S (S z)) y) (fixName y (diff ls).symm)
  have k₂ := movePlaced dst (Slots.outside (S j)) (fixName y (diff (lt_trans lt' tx)).symm)
    (moveName (high (S j)) y) (fixName y (diff lt').symm)
  obtain ⟨b,rfl,hb⟩ := secondSlot sa' k₁ hs
  obtain ⟨n,rfl,hn⟩ := secondSlot sm' k₂ hu
  have ty := lt_trans tx xy
  have right := second y b n fc (lt_trans small ty) (lt_trans lt' ty) hb hn
  exact operands left right (law.compare z t x y l l' l'' old code small tx xy hl hl' hl'')

private theorem right (h : lt (andS a b) t) : lt b t := by
  have m : lt (impS a (negS b)) t := lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h
  have n : lt (negS b) t :=
    lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) m
  exact lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) n

private theorem push {k : Nat} (h : lt (num k) a) (e : lt a b) : lt (num (k+1)) b := by
  rw [numeral k]
  exact lt_of_le_of_lt (succ_le_of_lt h) e

private theorem plusTwo {k : Nat} (h : lt (num k) a) : lt (num (k+2)) (negS a) :=
  push (push h (fst_lt_pair a (num 0))) (snd_lt_pair (num 2) _)

private theorem plusThree {k : Nat} (x : M) (h : lt (num k) a) : lt (num (k+3)) (allS x a) :=
  push (push (push h (fst_lt_pair a (num 0))) (snd_lt_pair x _)) (snd_lt_pair (num 4) _)

private theorem bounds (h : lt (row x y f g a) t) :
    lt (num 7) t ∧ lt y t ∧ lt a t := by
  have base : lt (num 0) (andS f (andS g a)) := pair_pos _ _
  have low : lt (num 7) (exS y (andS f (andS g a))) :=
    plusTwo (plusThree y (plusTwo base))
  have cap : lt (exS y (andS f (andS g a))) t := (exSmall h).2
  exact ⟨lt_trans low cap,(exSmall cap).1,right (right (exSmall cap).2)⟩

private theorem codeBound (h : lt (placed dst x y z) t) : lt (Slots.code dst) t := by
  have step {k : Nat} {i a : M} (h : lt (loc k i a) t) : lt a t := right (exSmall h).2
  exact step (k := 2) (step (k := 1) (step (k := 0) h))

theorem opened (law : Law src dst) (room : Paired.Room d z j y)
    (left : NaturalValue d (S z) j f p) (right : NaturalValue d (S (S z)) (S j) g q)
    (hf : Run d f p C a u) (hg : Run d g q C b v)
    (sa : Stable (S (S z)) a) (sm : Stable (high (S j)) u)
    (hs : Shift z t (binaryValue src z a b) r)
    (hu : Shift (high y) t (opAt dst j (high y) u v) w) : Output C t r w := by
  obtain ⟨small,ls,old⟩ := bounds (x := S z) (y := S (S z)) (f := a) (g := b)
    (a := src (S z) (S (S z)) z (S (S (S z)))) hs.view.1
  obtain ⟨_,lt',raw⟩ := bounds (x := high j) (y := high (S j)) (f := u) (g := v)
    (a := placed dst (high j) (high (S j)) (high y)) hu.view.1
  have code := codeBound raw
  obtain ⟨lf,lp,_⟩ := left.1.2.2.2.2 _ _ _ hf
  obtain ⟨rg,rq,_⟩ := right.1.2.2.2.2 _ _ _ hg
  have l₁ := lt_succ_self z
  have l₂ := lt_trans l₁ (lt_succ_self _)
  have r₁ := room.2.2
  have r₂ := lt_trans r₁ (lt_succ_self _)
  have ns := (diff l₁).symm
  have ms := (diff l₂).symm
  have nt := highNe (diff r₁).symm
  have mt := highNe (diff r₂).symm
  have moveS := law.move (lt_trans l₂ (lt_succ_self _)) (fixName t ns) (fixName t ms) (moveName z t)
  have moveT := movePlaced dst (Slots.outside y) (fixName t nt) (fixName t mt) (moveName (high y) t)
  have er := Result.ex ns (Result.ex ms ((lf z t room.1 l₁).conj
    ((rg z t room.1 l₂).conj moveS))) r hs
  have ew := Result.ex nt (Result.ex mt ((lp y t room.2.1 r₁).conj
    ((rq y t room.2.1 r₂).conj moveT))) w hu
  subst r w
  have below : ¬ lt (S z) d := fun h => room.1 (lt_trans l₁ h)
  have beforeJ : ¬ lt j d := fun h => room.2.1 (lt_trans r₁ h)
  exact twoSlots law (hf.forms left.1.1 left.1.2.1) (hg.forms right.1.1 right.1.2.1)
    sa sm (fun k => rg _ k below (lt_succ_self _))
    (fun k => rq _ k beforeJ (lt_succ_self _))
    (release left hf) (release right hg) old code small ls lt'

#check opened
#print axioms opened
end LTF.B.FromTape.Witness.Walk.Binary
