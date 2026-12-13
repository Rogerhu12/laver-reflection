import LTF.A.SubSupport
import LTF.A.TermValue
import LTF.A.HoldsCollection
import LTF.A.SubInterpret

/-!
# Totality of the simultaneous substitution graph

The argument for numeral production uses model induction with a formula
quantifying over both output and support. The remaining inductions are on
fixed external syntax. The depth increases only in the body of a binder.
-/
namespace LTF.A.Model.Inst
variable {M : Type} [Ops M] {r d : Nat}

variable [IsPA M]

theorem valid_def (a : M) : Definable (Valid a) := by
  let f (e : Fin 1 → M) := ext a e
  let formula := SG.validG (.var 0 : Tm 2) (.var 1)
  have h : DP (fun e => sat (f e) formula.out) := by
    apply Cutoff.dp_sat
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact dt_const _
    · exact dt_var j
  have e : (fun e => sat (f e) formula.out) = (fun e : Fin 1 → M => Valid a (e 0)) :=
    funext fun e => propext (test_valid (f e) (.var 0) (.var 1))
  rw [e] at h
  exact h

theorem numeral_def (a i : M) : Definable (fun x => ∃ y, Cert a (num 0) x i y) := by
  unfold Definable Cert
  apply dp_ex
  apply dp_ex
  apply dp_and
  · exact app₁ (valid_def a) (dt_var 0)
  · unfold Has key
    apply dp_bit
    · exact dt_var _
    · repeat' first | apply dt_pair | apply dt_var | apply dt_const


theorem numeral_total (a i x : M) : ∃ y, Cert a (num 0) x i y := by
  apply induction_on x (numeral_def a i)
  · exact ⟨node 1 (num 0) (num 0),emit (leaf a) (.inl ⟨rfl,.inl ⟨rfl,rfl⟩⟩)⟩
  · rintro t ⟨y,s,hs,h⟩
    exact ⟨node 2 y (num 0), emit hs (.inl ⟨rfl,.inr ⟨t,y,rfl,rfl,h⟩⟩)⟩

theorem var_total (e : Fin r → M) (i : Fin (r+d)) :
    ∃ y, Cert (pack e) (num 1) (num (Tm.var i).code) (num d) y := by
  rw [Tm.code,num_pair,num_pair]
  by_cases h : i.val < d
  · exact ⟨_,emit (leaf _) (.inr (.inl ⟨rfl,.inl ⟨num i.val,rfl,.inl ⟨num_lt.mpr h,rfl⟩⟩⟩))⟩
  · let j : Fin r := ⟨i.val-d,by omega⟩
    have eq : (num i.val : M) = add (num d) (num j.val) := by
      rw [← num_add]
      exact congrArg num (by dsimp [j]; omega)
    obtain ⟨y,s,hs,hz⟩ := numeral_total (pack e) (num d) (e j)
    exact ⟨y,emit hs (.inr (.inl ⟨rfl,.inl ⟨num i.val,rfl,
      .inr ⟨num j.val,e j,eq,gets_pack e j,hz⟩⟩⟩))⟩

theorem term_total (e : Fin r → M) (t : Tm (r+d)) :
    ∃ y, Cert (pack e) (num 1) (num t.code) (num d) y := by
  induction t with
  | var i => exact var_total e i
  | zero =>
    rw [Tm.code,num_pair,num_pair]
    exact ⟨_,emit (leaf _) (.inr (.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩))⟩
  | succ t ih =>
    rw [Tm.code,num_pair,num_pair]
    obtain ⟨v,s,hs,h⟩ := ih
    exact ⟨_,emit hs (.inr (.inl ⟨rfl,.inr (.inr (.inl ⟨_,v,rfl,rfl,h⟩))⟩))⟩
  | add t v ih jh =>
    rw [Tm.code,num_pair,num_pair]
    obtain ⟨_,l⟩ := ih
    obtain ⟨_,g⟩ := jh
    refine ⟨_,emitTwo (k:=3) (j:=0) (r:=1) l (by rw [add_zero]; exact g) ?_⟩
    exact fun _ z => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inl z)))⟩)
  | mul t v ih jh =>
    rw [Tm.code,num_pair,num_pair]
    obtain ⟨_,l⟩ := ih
    obtain ⟨_,g⟩ := jh
    refine ⟨_,emitTwo (k:=4) (j:=0) (r:=1) l (by rw [add_zero]; exact g) ?_⟩
    exact fun _ z => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inl z))))⟩)
  | pow t v ih jh =>
    rw [Tm.code,num_pair,num_pair]
    obtain ⟨_,l⟩ := ih
    obtain ⟨_,g⟩ := jh
    refine ⟨_,emitTwo (k:=5) (j:=0) (r:=1) l (by rw [add_zero]; exact g) ?_⟩
    exact fun _ z => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inr (z)))))⟩)

theorem bd_total {n : Nat} (e : Fin r → M) (p : Bd n) (hd : n = r+d) :
    ∃ y, Cert (pack e) (num 2) (num p.code) (num d) y := by
  induction p generalizing d with
  | bot =>
    rw [Bd.code,num_pair,num_pair]
    exact ⟨_,emit (leaf _) (.inr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩))⟩
  | eq p q =>
    cases hd
    rw [Bd.code,num_pair,num_pair]
    obtain ⟨_,l⟩ := term_total e p
    obtain ⟨_,g⟩ := term_total e q
    refine ⟨_,emitTwo (k:=6) (j:=0) (r:=1) l (by rw [add_zero]; exact g) ?_⟩
    exact fun _ z => .inr (.inr ⟨rfl,.inr (.inl z)⟩)
  | lt p q =>
    cases hd
    rw [Bd.code,num_pair,num_pair]
    obtain ⟨_,l⟩ := term_total e p
    obtain ⟨_,g⟩ := term_total e q
    refine ⟨_,emitTwo (k:=7) (j:=0) (r:=1) l (by rw [add_zero]; exact g) ?_⟩
    exact fun _ z => .inr (.inr ⟨rfl,.inr (.inr (.inl z))⟩)
  | imp p q ih jh =>
    cases hd
    rw [Bd.code,num_pair,num_pair]
    obtain ⟨_,l⟩ := ih (d:=d) rfl
    obtain ⟨_,g⟩ := jh (d:=d) rfl
    refine ⟨_,emitTwo (k:=8) (j:=0) (r:=2) l (by rw [add_zero]; exact g) ?_⟩
    exact fun _ z => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inl z)))⟩)
  | conj p q ih jh =>
    cases hd
    rw [Bd.code,num_pair,num_pair]
    obtain ⟨_,l⟩ := ih (d:=d) rfl
    obtain ⟨_,g⟩ := jh (d:=d) rfl
    refine ⟨_,emitTwo (k:=9) (j:=0) (r:=2) l (by rw [add_zero]; exact g) ?_⟩
    exact fun _ z => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inl z))))⟩)
  | all p q jh =>
    cases hd
    rw [Bd.code,num_pair,num_pair]
    obtain ⟨_,l⟩ := term_total e p
    obtain ⟨_,g⟩ := jh (d:=d+1) rfl
    refine ⟨_,emitTwo (k:=11) (j:=1) (r:=2) l (by rw [← num_add]; exact g) ?_⟩
    exact fun _ z => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl z)))))⟩)
  | ex p q jh =>
    cases hd
    rw [Bd.code,num_pair,num_pair]
    obtain ⟨_,l⟩ := term_total e p
    obtain ⟨_,g⟩ := jh (d:=d+1) rfl
    refine ⟨_,emitTwo (k:=12) (j:=1) (r:=2) l (by rw [← num_add]; exact g) ?_⟩
    exact fun _ z => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (z))))))⟩)

end LTF.A.Model.Inst
