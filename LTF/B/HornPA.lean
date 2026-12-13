import LTF.B.Horn

namespace LTF.B.Internal.Horn
open Laver.Arith
variable {n : Nat} {Γ : Context n} {cs : List Clause} {C : Clause}

theorem lookup (h : C ∈ cs) (s x : Term n) (p : Proof Γ (rules s x cs)) :
    Proof Γ (clause C s x) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rcases List.mem_cons.mp h with rfl | g
    · exact p.fst
    · exact ih g p.snd

theorem atBound (b s x : Term n) (p : Proof Γ (closed cs b s))
    (hx : Proof Γ (Order.le x b)) : Proof Γ (rules s x cs) := by
  have r := p.snd.spec x
  rw [Form.inst,Form.sub,Order.sub_le,sub_rules,plug_term,plug_term] at r
  exact r.mp hx

theorem access (a b s : Term n) (h : Proof Γ (force cs b a))
    (q : Proof Γ (closed cs b s)) : Proof Γ (bit s a) := by
  have u := h.spec s
  rw [Form.inst,Form.sub,sub_closed,Trace.sub_bit,plug_term,plug_term] at u
  exact u.mp q

theorem restrictL (cs : List Clause) (a b s : Term n) :
    Proof [closed cs (.add a b) s] (closed cs a s) := by
  refine .pair (.fst (.here _ _)) (.gen (.intro ?_))
  let Δ := [Order.le (.var 0) a.lift,(closed cs (.add a b) s).lift]
  have p : Proof Δ ((closed cs (.add a b) s).lift) := .hyp (by simp [Δ])
  rw [Form.lift,sub_closed,shift_term,shift_term] at p
  exact atBound _ _ _ p (Order.trans (.here _ _) (Order.left a.lift b.lift))

theorem restrictR (cs : List Clause) (a b s : Term n) :
    Proof [closed cs (.add a b) s] (closed cs b s) := by
  refine .pair (.fst (.here _ _)) (.gen (.intro ?_))
  let Δ := [Order.le (.var 0) b.lift,(closed cs (.add a b) s).lift]
  have p : Proof Δ ((closed cs (.add a b) s).lift) := .hyp (by simp [Δ])
  rw [Form.lift,sub_closed,shift_term,shift_term] at p
  exact atBound _ _ _ p (Order.trans (.here _ _) (Order.right a.lift b.lift))

theorem useClause (h : C ∈ cs) (v : Vec C.arity n) (s : Term n)
    (r : Proof Γ (rules s (C.head.sub v) cs))
    (p : Proof Γ (bit s (C.lhs.sub v))) (q : Proof Γ (bit s (C.rhs.sub v))) :
    Proof Γ (bit s (C.head.sub v)) := by
  let x := C.head.sub v
  have f := allUse (Γ := Γ) (ids n) v
    (action C (upN C.arity s) (upN C.arity x) (slots n C.arity))
  rw [formIds,sub_action,upper_join,upper_join,slot_join,tId,tId] at f
  exact (((f (lookup h s x r)).mp (.refl _)).mp p).mp q

theorem raw (h : C ∈ cs) (v : Vec C.arity n) (a b : Term n)
    (p : Proof Γ (force cs a (C.lhs.sub v))) (q : Proof Γ (force cs b (C.rhs.sub v)))
    (s : Term n) (c : Proof Γ (closed cs (.add (C.head.sub v) (.add a b)) s)) :
    Proof Γ (bit s (C.head.sub v)) := by
  have t := Proof.mp (Proof.intro (restrictR cs (C.head.sub v) (.add a b) s)).closed c
  have u := Proof.mp (Proof.intro (restrictL cs a b s)).closed t
  have w := Proof.mp (Proof.intro (restrictR cs a b s)).closed t
  exact useClause h v s (atBound _ _ _ c (Order.left _ _)) (access _ _ _ p u)
    (access _ _ _ q w)

theorem force_intro (a b : Term n) (p : Proof Γ (force cs b a)) :
    Proof Γ (prov cs a) := by
  refine Proof.exI b ?_
  rw [Form.inst, sub_force, plug_term]
  exact p

theorem zero (cs : List Clause) : Proof Γ (prov cs (.num 0)) :=
  force_intro _ (.num 0) (.gen (.intro (.fst (.here _ _))))

theorem seqLift (t : Term m) (v : Vec m n) :
    (t.sub v).lift = t.sub (bump v) := by
  rw [← shift_term, seqTerm]
  congr 1
  exact funext fun j => shift_term _

theorem combine (h : C ∈ cs) (v : Vec C.arity n) (a b : Term n) :
    Proof [force cs b (C.rhs.sub v), force cs a (C.lhs.sub v)] (prov cs (C.head.sub v)) := by
  refine force_intro _ (.add (C.head.sub v) (.add a b)) (.gen (.intro ?_))
  simp only [raiseCtx,List.map_cons,List.map_nil,Form.lift,sub_force,shift_term,
    seqLift,Term.lift]
  exact raw h (bump v) a.lift b.lift (.hyp (.tail _ (.tail _ (.head _))))
    (.hyp (.tail _ (.head _))) (.var 0) (.here _ _)

theorem fire (h : C ∈ cs) (v : Vec C.arity n)
    (p : Proof Γ (prov cs (C.lhs.sub v))) (q : Proof Γ (prov cs (C.rhs.sub v))) :
    Proof Γ (prov cs (C.head.sub v)) := by
  have pair := Proof.pair p q
  suffices f : Proof [Form.and (prov cs (C.lhs.sub v)) (prov cs (C.rhs.sub v))]
      (prov cs (C.head.sub v)) from (Proof.intro f).closed.mp pair
  refine Proof.exE (Proof.fst (.here _ _)) ?_
  let l := force cs (.var 0) (C.lhs.sub v).lift
  let g := Form.and (prov cs (C.lhs.sub v)) (prov cs (C.rhs.sub v))
  have y := Proof.snd (Proof.here g.lift [])
  change Proof _ ((prov cs (C.rhs.sub v)).lift) at y
  simp only [Form.lift, sub_prov, shift_term] at y
  refine Proof.exE (y.more l) ?_
  change Proof [_ , l.lift, g.lift.lift] _
  dsimp only [l]
  rw [Form.lift, sub_force, shift_term,shift_term]
  simp only [Form.lift, sub_prov, shift_term, seqLift]
  exact Proof.weak (combine h (bump (bump v)) (.var 1) (.var 0))
    (fun _ hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                    exact hm.imp_right Or.inl)

end LTF.B.Internal.Horn
