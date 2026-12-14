import LTF.RULES.RawAccess

/-! A fold invariant for the original Raw.foldP, with internal indices
and internally coded stacks. -/
namespace LTF.RULES.RawFold
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRun RawAccess

variable {M : Type} [Ops M] [IsPA M]
variable {a : B.Raw.A} {x n y : M}

def Left (n y : M) := Runs B.Raw.A.id.tl.hd n y
def Right (n y : M) := Runs B.Raw.A.id.tl.tl.hd n y

private theorem tailFrom (ha : Runs a x n) (h : Runs B.Raw.A.id.tl n y) :
    Runs a.tl x y := by
  obtain ⟨u,hu,l⟩ := tlIff.mp h
  rw [runId hu] at l
  exact tlIff.mpr ⟨n,ha,l⟩

theorem leftFrom (ha : Runs a x n) (h : Left n y) : Runs a.tl.hd x y := by
  obtain ⟨u,hu,l⟩ := hdIff.mp h
  exact hdIff.mpr ⟨u,tailFrom ha hu,l⟩

theorem rightFrom (ha : Runs a x n) (h : Right n y) : Runs a.tl.tl.hd x y := by
  obtain ⟨u,hu,l⟩ := hdIff.mp h
  obtain ⟨v,hv,k⟩ := tlIff.mp hu
  exact hdIff.mpr ⟨u,tlIff.mpr ⟨v,tailFrom ha hv,k⟩,l⟩

private theorem headZero (ha : Runs a x (num 0)) : Runs a.hd x (num 0) :=
  hdIff.mpr ⟨num 0,ha,.inl ⟨rfl,rfl⟩⟩

private theorem tailZero (ha : Runs a x (num 0)) : Runs a.tl x (num 0) :=
  tlIff.mpr ⟨num 0,ha,.inl ⟨rfl,rfl⟩⟩

theorem leftSmall (ne : n ≠ num 0) (h : Left n y) : lt y n := by
  rcases H.zero_or_pair n with e | ⟨tag,t,rfl⟩
  · exact (ne e).elim
  rcases H.zero_or_pair t with rfl | ⟨l,r,rfl⟩
  · have known : Left (pair tag (num 0)) (num 0) := headZero (tail (show
      Runs B.Raw.A.id (pair tag (num 0)) (pair tag (num 0)) from rfl))
    rw [RawRun.unique h known]
    exact pair_pos _ _
  · have known : Left (pair tag (pair l r)) l := head (tail (show
      Runs B.Raw.A.id (pair tag (pair l r)) (pair tag (pair l r)) from rfl))
    rw [RawRun.unique h known]
    exact lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)

theorem rightSmall (ne : n ≠ num 0) (h : Right n y) : lt y n := by
  rcases H.zero_or_pair n with e | ⟨tag,t,rfl⟩
  · exact (ne e).elim
  rcases H.zero_or_pair t with rfl | ⟨l,r,rfl⟩
  · have known : Right (pair tag (num 0)) (num 0) :=
      headZero (tailZero (tail (show Runs B.Raw.A.id
        (pair tag (num 0)) (pair tag (num 0)) from rfl)))
    rw [RawRun.unique h known]
    exact pair_pos _ _
  rcases H.zero_or_pair r with rfl | ⟨v,w,rfl⟩
  · have known : Right (pair tag (pair l (num 0))) (num 0) :=
      headZero (tail (tail (show Runs B.Raw.A.id
        (pair tag (pair l (num 0))) (pair tag (pair l (num 0))) from rfl)))
    rw [RawRun.unique h known]
    exact pair_pos _ _
  · have known : Right (pair tag (pair l (pair v w))) v :=
      head (tail (tail (show Runs B.Raw.A.id
        (pair tag (pair l (pair v w))) (pair tag (pair l (pair v w))) from rfl)))
    rw [RawRun.unique h known]
    exact lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))

private theorem remainder {j k : M} (h : le j k) : ∃ r, k = add j r := by
  rcases h with low | e
  · obtain ⟨r,hr⟩ := lt_iff_add.mp low
    exact ⟨S r,hr⟩
  · exact ⟨num 0,e.symm.trans (add_zero _).symm⟩

private theorem getTail {x t i y : M} (h : Gets (pair x t) (S i) y) : Gets t i y := by
  obtain ⟨v,_,hd⟩ := h
  have drop := drops_cons_iff.mp hd
  exact ⟨v,lt_of_lt_of_le (snd_lt_pair _ _) (lt_succ.mp drop.2.1),drop⟩

def Stack (P : M → M → Prop) (k t : M) :=
  Drops t (S k) (num 0) ∧ ∀ j r y, k = add j r → Gets t r y → P j y

theorem stack (p f : B.Raw.A) (P : M → M → Prop) (dpP : Definable₂ P)
    (parameter : M) (base : P (num 0) (num 0))
    (step : ∀ n a b u v y, n ≠ num 0 → Left n a → Right n b →
      P a u → P b v → Runs f (pair parameter (pair n (pair u v))) y → P n y)
    {x k t : M} (hp : Runs p x parameter)
    (rec : RawRec.Rec (Runs (B.Raw.A.makeStep p f)) x (pair (num 0) (num 0)) k t) :
    Stack P k t := by
  let dr := RawRec.runDef (M := M) (B.Raw.A.makeStep p f)
  let Q := fun k => ∀ t,
    RawRec.Rec (Runs (B.Raw.A.makeStep p f)) x (pair (num 0) (num 0)) k t → Stack P k t
  have dp : Definable Q := by
    unfold Definable Q RawRec.Rec RawRec.Closed Stack Gets le S
    repeat' first
      | apply app₂ dr
      | apply app₂ dpP
      | apply H.dp_drops
      | apply dp_mark
      | apply dt_pair
      | apply dt_add
      | apply dt_const
      | apply dt_var
      | apply dp_eq
      | apply dp_lt
      | apply dp_or
      | apply dp_and
      | apply dp_imp
      | apply dp_ex
      | apply dp_all
  suffices Q k from this t rec
  apply induction_on k dp
  · intro t rt
    obtain rfl := (RawRec.zero dr (RawRun.regular _).1 (RawRun.regular _).2).mp rt
    refine ⟨drops_next (num 0) (drops_start (num 0)),?_⟩
    intro j r y eq get
    have low : le j (num 0) := by
      rw [eq]
      exact le_add_right j r
    obtain rfl := low.resolve_left (not_lt_zero j)
    rw [zero_add] at eq
    obtain rfl := eq.symm
    rw [gets_unique get (gets_first (num 0) (num 0))]
    exact base
  · intro k ih t rt
    obtain ⟨old,prev,next⟩ :=
      (RawRec.next dr (RawRun.regular _).1 (RawRun.regular _).2).mp rt
    have history := ih old prev
    obtain ⟨a,ha⟩ := RawRun.total B.Raw.A.id.tl.hd (S k)
    obtain ⟨b,hb⟩ := RawRun.total B.Raw.A.id.tl.tl.hd (S k)
    obtain ⟨r,er⟩ := remainder (lt_succ.mp (leftSmall (succ_ne_zero k) ha))
    obtain ⟨s,es⟩ := remainder (lt_succ.mp (rightSmall (succ_ne_zero k) hb))
    have lr : lt r (S k) := lt_succ.mpr (by rw [er]; exact le_add_left _ _)
    have ls : lt s (S k) := lt_succ.mpr (by rw [es]; exact le_add_left _ _)
    obtain ⟨u,hu⟩ := get_of_drop history.1 lr
    obtain ⟨v,hv⟩ := get_of_drop history.1 ls
    have pu := history.2 a r u er hu
    have pv := history.2 b s v es hv
    obtain ⟨w,hw⟩ := RawRun.total f (pair parameter (pair (S k) (pair u v)))
    have pw := step (S k) a b u v w (succ_ne_zero k) ha hb pu pv hw
    let input := pair x (pair k old)
    have root : Runs B.Raw.A.id input input := rfl
    have rx : Runs B.Raw.A.id.hd input x := head root
    have rk : Runs B.Raw.A.id.tl.hd input k := head (tail root)
    have ro : Runs B.Raw.A.id.tl.tl input old := tail (tail root)
    let j := B.Raw.A.add B.Raw.A.id.tl.hd (.lit 1)
    have rj : Runs j input (S k) := addIff.mpr ⟨k,rk,num 1,rfl,rfl⟩
    have ra : Runs (B.Raw.A.sub B.Raw.A.id.tl.hd j.child) input r :=
      subIff.mpr ⟨k,rk,a,leftFrom rj ha,.inl ((add_comm _ _).trans er.symm)⟩
    have rb : Runs (B.Raw.A.sub B.Raw.A.id.tl.hd j.tl.child) input s :=
      subIff.mpr ⟨k,rk,b,rightFrom rj hb,.inl ((add_comm _ _).trans es.symm)⟩
    have ru := RawAccess.access ro ra hu
    have rv := RawAccess.access ro rb hv
    have run : Runs (B.Raw.A.makeStep p f) input (pair w old) :=
      pack (compose (pack (compose rx hp) (pack rj (pack ru rv))) hw) ro
    rw [RawRun.unique next run]
    refine ⟨drops_next w history.1,?_⟩
    intro i q z e get
    rcases zero_or_succ q with rfl | ⟨q,rfl⟩
    · rw [add_zero] at e
      rw [← e,gets_unique get (gets_first w old)]
      exact pw
    · rw [add_succ] at e
      exact history.2 i q z (succ_inj e) (getTail get)

theorem invariant (p a f : B.Raw.A) (P : M → M → Prop) (dpP : Definable₂ P)
    (parameter : M) (base : P (num 0) (num 0))
    (step : ∀ n a b u v y, n ≠ num 0 → Left n a → Right n b →
      P a u → P b v → Runs f (pair parameter (pair n (pair u v))) y → P n y)
    {x n y : M} (hp : Runs p x parameter) (ha : Runs a x n)
    (h : Runs (B.Raw.A.foldP p a f) x y) : P n y := by
  obtain ⟨t,rt,_⟩ := hdIff.mp h
  obtain ⟨b,hb,k,hk,rec⟩ :=
    (RawRec.runPrim (.lit (B.cons 0 0)) a (B.Raw.A.makeStep p f) x t).mp rt
  rw [runLit hb,B.HeadCheck.numCons,RawRun.unique hk ha] at rec
  have hs := stack p f P dpP parameter base step hp rec
  obtain ⟨v,get⟩ := get_of_drop hs.1 (zero_lt_succ n)
  have pv := hs.2 n (num 0) v (add_zero n).symm get
  obtain ⟨r,_,drop⟩ := get
  rw [← drops_zero.mp drop] at rt
  have eq : y = v := RawRun.unique h (head rt)
  rw [eq]
  exact pv

#print axioms leftSmall
#print axioms rightSmall
#print axioms stack
#print axioms invariant
end LTF.RULES.RawFold
