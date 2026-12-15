import LTF.A.TapeJoin
import LTF.B.FromTape.GuardLift

/-! Syntax certificates at arbitrary internal names. The compiler
writes just rows 0, 1 and 2 of the original six-rule checker. -/
namespace LTF.B.FromTape.Change
open LTF.A.Model
open Source (equal member negS impS allS andS exS orS iffS)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {x y a b c d i j u v : M}

def rule (P : M → Prop) (r : M) :=
  ∀ R : H.Prior M, (∀ k xs, P (H.pack k xs) → R k xs) → Source.Step R r

private theorem mono : Sequence.Monotone (rule (M := M)) :=
  by
    intro P Q h z p R f
    exact p R (fun k xs e => f k xs (h _ e))

abbrev ticket (k : Nat) (xs : List M) := Sequence.Prov rule (H.pack k xs)

def Build (p : M) := Formed p ∧ ∀ z, lt p z → ticket 0 [p,z]

/-- Source and result formation, with the old name absent from
the result. The replacement ticket uses exactly x and y. -/
structure Shift (x y p q : M) : Prop where
  src : Build p
  dst : Build q
  absent : ticket 1 [q,x]
  replace : ticket 2 [p,x,y,q]

def Name (x y i j : M) := Source.Change x y i j ∧ j ≠ x

theorem Name.here (h : x ≠ y) : Name x y x y := ⟨.inl ⟨rfl,rfl⟩,Ne.symm h⟩
theorem Name.keep (h : i ≠ x) : Name x y i i := ⟨.inr ⟨h,rfl⟩,h⟩

variable [IsPA M]

private theorem checked {B l c : M} (h : Sequence.Good rule B l c) :
    Source.Checked B c l := by
  intro j hj
  obtain ⟨r,d,s⟩ := h.2.2 j hj
  exact ⟨r,d,s (H.Seen B c j) (fun _ _ e => e)⟩

private theorem join {k m : Nat} {xs ys : List M} (h : ticket k xs) (g : ticket m ys) :
    ∃ B c l, Source.Checked B c l ∧ H.Seen B c l k xs ∧ H.Seen B c l m ys := by
  obtain ⟨B,l,c,h,i,hi,_,rx⟩ := h
  obtain ⟨C,n,d,g,j,hj,_,ry⟩ := g
  obtain ⟨u,p,f⟩ := h.rebase mono (le_add_right B C)
  obtain ⟨v,q,t⟩ := g.rebase mono (le_add_left B C)
  obtain ⟨w,r,left,right⟩ := p.join q mono
  exact ⟨add B C,w,add l n,checked r,left (H.pack k xs) (f _ ⟨i,hi,rx⟩),
    right (H.pack m ys) (t _ ⟨j,hj,ry⟩)⟩

theorem Shift.rename (h : Shift x y a b) : Rename x y a b := by
  obtain ⟨_,_,_,ok,seen,cert⟩ := join (h.src.2 _ (lt_succ_self a)) h.replace
  exact ⟨Absence.safe ok ⟨_,seen⟩ cert,Replacement.certified ok cert⟩

theorem Shift.fresh (h : Shift x y a b) : FreshFor x b := by
  obtain ⟨_,_,_,ok,seen,cert⟩ := join (h.dst.2 _ (lt_succ_self b)) h.absent
  exact Absence.free ok ⟨_,seen⟩ cert

theorem Shift.free (h : Shift x y a b) (z : M) : FreshFor x (allS z b) := by
  have t : ticket 1 [allS z b,x] := by
    apply Sequence.emitOne mono h.absent
    intro R p
    exact .inr (.inl ⟨allS z b,x,rfl,.inr (.inr (.inr ⟨z,b,rfl,.inr (p 1 [b,x] rfl)⟩))⟩)
  have w : ticket 0 [allS z b,S (allS z b)] := by
    have hz : lt z (allS z b) := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
    have hb : lt b (allS z b) :=
      lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))
    apply Sequence.emitOne mono (h.dst.2 _ (lt_trans hb (lt_succ_self _)))
    intro R p
    exact .inl ⟨allS z b,S (allS z b),rfl,.inr (.inr (.inr ⟨z,b,rfl,lt_trans hz (lt_succ_self _),p 0 [b,S (allS z b)] rfl⟩))⟩
  obtain ⟨_,_,_,ok,seen,cert⟩ := join w t
  exact Absence.free ok ⟨_,seen⟩ cert

private theorem buildAtom (w : Formed a) (h : Source.IsAtom a i j) : Build a := by
  refine ⟨w,?_⟩
  intro z hz
  have b : lt i z ∧ lt j z := by
    rcases h with rfl|rfl
    all_goals
      exact ⟨lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) hz,
        lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) hz⟩
  apply Sequence.emit mono
  intro R _
  exact .inl ⟨a,z,rfl,.inl ⟨i,j,h,b⟩⟩

private theorem atom (p : Name x y i j) (q : Name x y u v)
    (wa : Formed a) (wb : Formed b)
    (e : (a = equal i u ∧ b = equal j v) ∨ (a = member i u ∧ b = member j v)) :
    Shift x y a b := by
  have src : Source.IsAtom a i u := e.imp And.left And.left
  have dst : Source.IsAtom b j v := e.imp And.right And.right
  refine ⟨buildAtom wa src,buildAtom wb dst,?_,?_⟩
  · apply Sequence.emit mono
    intro R _
    exact .inr (.inl ⟨b,x,rfl,.inl ⟨j,v,dst,p.2,q.2⟩⟩)
  · apply Sequence.emit mono
    intro R _
    exact .inr (.inr (.inl ⟨a,x,y,b,rfl,.inr (.inl ⟨i,u,j,v,p.1,q.1,e⟩)⟩))

theorem Shift.eqF (p : Name x y i j) (q : Name x y u v) : Shift x y (equal i u) (equal j v) :=
  atom p q (Syntax.eqF _ _) (Syntax.eqF _ _) (.inl ⟨rfl,rfl⟩)

theorem Shift.mem (p : Name x y i j) (q : Name x y u v) : Shift x y (member i u) (member j v) :=
  atom p q (Syntax.memF _ _) (Syntax.memF _ _) (.inr ⟨rfl,rfl⟩)

private theorem buildNeg (w : Build a) : Build (negS a) := by
  refine ⟨Syntax.neg w.1,?_⟩
  intro z hz
  have h : lt a (negS a) := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
  apply Sequence.emitOne mono (w.2 z (lt_trans h hz))
  intro R p
  exact .inl ⟨negS a,z,rfl,.inr (.inl ⟨a,rfl,p 0 [a,z] rfl⟩)⟩

theorem Shift.neg (s : Shift x y a b) : Shift x y (negS a) (negS b) := by
  refine ⟨buildNeg s.src,buildNeg s.dst,?_,?_⟩
  · apply Sequence.emitOne mono s.absent
    intro R p
    exact .inr (.inl ⟨negS b,x,rfl,.inr (.inl ⟨b,rfl,p 1 [b,x] rfl⟩)⟩)
  · apply Sequence.emitOne mono s.replace
    intro R p
    exact .inr (.inr (.inl ⟨negS a,x,y,negS b,rfl,.inr (.inr (.inl ⟨a,b,rfl,rfl,p 2 [a,x,y,b] rfl⟩))⟩))

private theorem buildImp (w : Build a) (z : Build b) : Build (impS a b) := by
  refine ⟨Syntax.imp w.1 z.1,?_⟩
  intro v hv
  have ha : lt a (impS a b) := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
  have hb : lt b (impS a b) :=
    lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))
  apply Sequence.emitTwo mono (w.2 v (lt_trans ha hv)) (z.2 v (lt_trans hb hv))
  intro R p
  exact .inl ⟨impS a b,v,rfl,.inr (.inr (.inl ⟨a,b,rfl,p 0 [a,v] (.inl rfl),p 0 [b,v] (.inr rfl)⟩))⟩

theorem Shift.imp (s : Shift x y a b) (t : Shift x y c d) :
    Shift x y (impS a c) (impS b d) := by
  refine ⟨buildImp s.src t.src,buildImp s.dst t.dst,?_,?_⟩
  · apply Sequence.emitTwo mono s.absent t.absent
    intro R p
    exact .inr (.inl ⟨impS b d,x,rfl,.inr (.inr (.inl ⟨b,d,rfl,p 1 [b,x] (.inl rfl),p 1 [d,x] (.inr rfl)⟩))⟩)
  · apply Sequence.emitTwo mono s.replace t.replace
    intro R p
    exact .inr (.inr (.inl ⟨impS a c,x,y,impS b d,rfl,.inr (.inr (.inr (.inl
      ⟨a,c,b,d,rfl,rfl,p 2 [a,x,y,b] (.inl rfl),p 2 [c,x,y,d] (.inr rfl)⟩)))⟩))

private theorem buildAll (i : M) (w : Build a) : Build (allS i a) := by
  refine ⟨Syntax.all _ w.1,?_⟩
  intro z hz
  have hi : lt i (allS i a) := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
  have ha : lt a (allS i a) :=
    lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))
  apply Sequence.emitOne mono (w.2 z (lt_trans ha hz))
  intro R p
  exact .inl ⟨allS i a,z,rfl,.inr (.inr (.inr ⟨i,a,rfl,lt_trans hi hz,p 0 [a,z] rfl⟩))⟩

theorem Shift.all (hi : i ≠ x) (hj : i ≠ y) (s : Shift x y a b) :
    Shift x y (allS i a) (allS i b) := by
  refine ⟨buildAll i s.src,buildAll i s.dst,?_,?_⟩
  · apply Sequence.emitOne mono s.absent
    intro R p
    exact .inr (.inl ⟨allS i b,x,rfl,.inr (.inr (.inr ⟨i,b,rfl,.inr (p 1 [b,x] rfl)⟩))⟩)
  · apply Sequence.emitOne mono s.replace
    intro R p
    exact .inr (.inr (.inl ⟨allS i a,x,y,allS i b,rfl,.inr (.inr (.inr (.inr
      ⟨i,a,b,rfl,rfl,hi,hj,p 2 [a,x,y,b] rfl⟩)))⟩))

theorem Shift.conj (s : Shift x y a b) (t : Shift x y c d) :
    Shift x y (andS a c) (andS b d) := (s.imp t.neg).neg

theorem Shift.equiv (s : Shift x y a b) (t : Shift x y c d) :
    Shift x y (iffS a c) (iffS b d) := (s.imp t).conj (t.imp s)

theorem Shift.disj (s : Shift x y a b) (t : Shift x y c d) :
    Shift x y (orS a c) (orS b d) := s.neg.imp t

theorem Shift.ex (hi : i ≠ x) (hj : i ≠ y) (s : Shift x y a b) :
    Shift x y (exS i a) (exS i b) := (Shift.all hi hj s.neg).neg

theorem alpha (s : Shift x y a b) (t : Shift y x b a) :
    Pad.Both (allS x a) (allS y b) :=
  ⟨(s.rename.specialize s.src.1 s.dst.1).bindAfter (t.free x),
   (t.rename.specialize t.src.1 t.dst.1).bindAfter (s.free y)⟩

theorem alphaEx (s : Shift x y a b) (t : Shift y x b a) :
    Pad.Both (exS x a) (exS y b) := (alpha s.neg t.neg).neg

end LTF.B.FromTape.Change
