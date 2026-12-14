import LTF.TOP3.Retag
import LTF.TOP3.Padded

/-! T3-R. Append an older scanned tape with no standardness hypothesis.
The old tape is recovered by the very same bit-cut used by Segment.
The new tape, not merely a related shorter proof, passes the verifier. -/
namespace LTF.TOP3.Retape
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.I.References
variable {M : Type} [Ops M] [IsPA M] {d p s z q : M}

private theorem tailClean (h : Clean (pair z p)) : Clean p :=
  fun _ _ drop => h _ _ (drops_next z drop)

private theorem addCell (head : Good (pair z p)) (h : Clean p) : Clean (pair z p) := by
  intro i u dn ne
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · rw [drops_zero.mp dn]
    exact head
  · exact h _ _ (drops_cons_iff.mp dn) ne

def Tight (d w : M) := Span d w ∧ le w (S (mul (num 2) d))

private theorem two (x : M) : add x (num 2) = S (S x) := by
  rw [numeral 1,numeral 0,add_succ,add_succ,add_zero]

private theorem smaller {w v : M} (tight : Tight d w) (span : Span d v) : le w v := by
  obtain ⟨⟨e,rfl,_⟩,small⟩ := tight
  obtain ⟨f,rfl,hi⟩ := span
  apply pow_le_pow_two
  apply le_of_not_lt
  intro h
  have start := pow_le_pow_two (succ_le_of_lt h)
  rw [pow_succ,mul_comm] at start
  have gap := mul_le_mul_left (succ_le_of_lt hi) (num 2)
  rw [mul_succ,two] at gap
  exact not_lt_of_le (le_trans (le_trans gap start) small) (lt_succ_self _)

theorem Tight.unique {w v : M} (h : Tight d w) (g : Tight d v) : w = v :=
  le_antisymm (smaller h g.1) (smaller g h.1)

private theorem pushWidth {w : M} (z : M) (h : Tight p w) :
    Tight (pair z p) (shift z w) := by
  obtain ⟨⟨e,he,big⟩,small⟩ := h
  refine ⟨⟨add (S z) e,by rw [shift,he,pow_add],?_⟩,?_⟩
  · unfold shift pair
    rw [pow_succ,mul_assoc]
    apply mul_lt_mul_of_pos_left _ (two_pow_pos _)
    have g := mul_le_mul_left (succ_le_of_lt big) (num 2)
    rw [mul_succ,two] at g
    exact lt_of_lt_of_le (lt_succ_self _) g
  · apply le_trans _ (le_of_lt (lt_succ_self _))
    rw [shift,pow_succ,mul_comm (pow (num 2) z),mul_assoc,pair]
    exact mul_le_mul_left (mul_le_mul_left small _) _

private theorem cleanDef : Definable (Clean (M := M)) := by
  unfold Definable Clean
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply H.dp_drops <;> apply dt_var
  apply dp_imp
  · apply dp_not
    apply dp_eq (dt_var _) (dt_const _)
  exact app₂ (runsDef (Raw.TapeAux.good Raw.wf (Raw.ax embedding))) (dt_var 0) (dt_const (num 1))

private theorem spreadDef (t : M) :
    Definable (fun b => ∀ d, lt d b → Clean d →
      ∃ w, Tight d w ∧ Clean (joinTape d w t) ∧ ∃ i, Drops (joinTape d w t) i t) := by
  unfold Definable
  apply dp_all
  apply dp_imp (dp_lt (dt_var _) (dt_var _))
  apply dp_imp (app₁ cleanDef (dt_var _))
  apply dp_ex
  apply dp_and
  · unfold Tight Span le S
    definable
  · apply dp_and
    · apply app₁ cleanDef
      unfold joinTape
      definable
    · apply dp_ex
      unfold joinTape
      apply H.dp_drops <;> definable

theorem appendClean (h : Clean d) (g : Clean p) :
    ∃ w, Tight d w ∧ Clean (joinTape d w p) ∧ ∃ i, Drops (joinTape d w p) i p := by
  let P := fun b => ∀ d, lt d b → Clean d →
    ∃ w, Tight d w ∧ Clean (joinTape d w p) ∧ ∃ i, Drops (joinTape d w p) i p
  suffices hit : P (S d) from hit d (lt_succ_self d) h
  apply induction_on (S d) (spreadDef p)
  · exact fun _ ht => (not_lt_zero _ ht).elim
  intro n ih a ha good
  by_cases zero : a = num 0
  · subst a
    refine ⟨num 1,⟨⟨num 0,(pow_zero _).symm,zero_lt_one⟩,?_⟩,?_⟩
    · rw [mul_zero,← numeral 0]
      exact le_refl _
    · rw [joinTape,one_mul,zero_add]
      exact ⟨g,_,drops_start _⟩
  obtain ⟨z,t,rfl⟩ := cell zero (good _ _ (drops_start _) zero)
  have less := lt_of_lt_of_le (snd_lt_pair z t) (lt_succ.mp ha)
  have old := tailClean good
  obtain ⟨w,hw,clean,i,dropped⟩ := ih t less old
  have cut : Cut (joinTape t w p) t := ⟨w,p,hw.1,rfl⟩
  refine ⟨_,pushWidth z hw,?_⟩
  rw [pushJoin]
  exact ⟨addCell (liftRow cut old (good _ _ (drops_start _) zero)) clean,_,drops_next z dropped⟩

theorem directExtend (h : Direct d q) (c : Clean s) (cut : Cut s d) : Direct s q := by
  have ne : d ≠ num 0 := by
    unfold Direct Raw.verify Raw.raw at h
    obtain ⟨_,_,fst,lit,⟨_,no⟩|⟨ne,_⟩⟩ := runIf h
    · exact (oneNe (runLit no)).elim
    rw [fstOf fst,runLit lit] at ne
    exact ne
  obtain ⟨clean,out⟩ := scanOut h
  obtain ⟨z,p,rfl⟩ := cell ne (clean _ _ (drops_start _) ne)
  obtain ⟨v,rfl,_⟩ := cut.peel
  exact scanIn (nonzero _ _) c ((headKept z p v).child out)

theorem appendDirect (h : Direct d q) (g : Clean p) :
    ∃ w, Tight d w ∧ Direct (joinTape d w p) q ∧ ∃ i, Drops (joinTape d w p) i p := by
  obtain ⟨w,hw,ok,row⟩ := appendClean (scanOut h).1 g
  exact ⟨w,hw,directExtend h ok ⟨w,p,hw.1,rfl⟩,row⟩

theorem appendAt {w : M} (h : Direct d q) (width : Tight d w) (g : Clean p) :
    Direct (joinTape d w p) q ∧ ∃ i, Drops (joinTape d w p) i p := by
  obtain ⟨v,hv,rest⟩ := appendDirect h g
  rw [width.unique hv]
  exact rest


private theorem replay {w t : M} (h : Clean d) (width : Tight d w) (i : M) :
    ∀ u, Drops (joinTape d w t) i u →
      (∃ j, Drops t j u) ∨ ∃ p v, Drops d i p ∧ Tight p v ∧ u = joinTape p v t := by
  let P := fun k => ∀ u, Drops (joinTape d w t) k u →
    (∃ j, Drops t j u) ∨ ∃ p v, Drops d k p ∧ Tight p v ∧ u = joinTape p v t
  have dd := drops_def d
  have dt := drops_def t
  have ds := drops_def (joinTape d w t)
  have dp : Definable P := by
    unfold P Tight Span le S
    unfold joinTape at ds ⊢
    definable
  change P i
  apply induction_on i dp
  · exact fun u g => .inr ⟨d,w,drops_start _,width,drops_zero.mp g⟩
  intro k ih u g
  obtain ⟨x,_,_,_,_,prev⟩ := drops_pair.mp g
  have pop := drops_next x (drops_start u)
  rcases ih _ prev with ⟨j,e⟩|⟨p,v,e,b,eq⟩
  · exact .inl ⟨_,chainDrops e pop⟩
  by_cases zero : p = num 0
  · subst p
    have tight : Tight (num 0 : M) (num 1) :=
      ⟨⟨num 0,(pow_zero _).symm,zero_lt_one⟩,by rw [mul_zero,← numeral 0]; exact le_refl _⟩
    rw [b.unique tight,joinTape,one_mul,zero_add] at eq
    rw [← eq]
    exact .inl ⟨_,pop⟩
  have hp : Clean p := fun _ _ d' => h _ _ (chainDrops e d')
  obtain ⟨a,r,rfl⟩ := cell zero (h _ _ e zero)
  have clean := tailClean hp
  obtain ⟨l,hl,_⟩ := appendClean clean clean
  rw [b.unique (pushWidth a hl),pushJoin] at eq
  have drop := chainDrops e (drops_next a (drops_start r))
  rw [add_succ,add_zero] at drop
  exact .inr ⟨r,l,drop,hl,(pair_inj eq).2⟩

/-- A displayed row on the longer tape really came from one of the
two tapes. The position is unchanged when it came from the newer one. -/
theorem splitRow {w t i x u : M} (h : Clean d) (width : Tight d w)
    (row : Drops (joinTape d w t) i (pair x u)) :
    (∃ j, Drops t j (pair x u)) ∨ ∃ p, Drops d i (pair x p) := by
  rcases replay h width i (pair x u) row with old|⟨p,v,e,b,eq⟩
  · exact .inl old
  by_cases zero : p = num 0
  · subst p
    have tight : Tight (num 0 : M) (num 1) :=
      ⟨⟨num 0,(pow_zero _).symm,zero_lt_one⟩,by rw [mul_zero,← numeral 0]; exact le_refl _⟩
    rw [b.unique tight,joinTape,one_mul,zero_add] at eq
    exact .inl ⟨_,drops_zero.mpr eq⟩
  obtain ⟨a,r,rfl⟩ := cell zero (h _ _ e zero)
  have g : Cut (pair x u) (pair a r) := ⟨_,_,b.1,eq⟩
  obtain ⟨v,hit,_⟩ := g.peel
  rw [(pair_inj hit).1]
  exact .inr ⟨r,e⟩

#print axioms splitRow
#print axioms appendDirect
end LTF.TOP3.Retape
