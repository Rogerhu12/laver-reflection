import LTF.LA34.Agreement
import LTF.LA34.Fold

/-! Internal formation of the MP antecedent. Invert the five
reconstruction tests of Raw.wf and read the two computed offsets
in the same stack. A positive stack entry carries a finite syntax
certificate, with no reference to signs or assignments. -/
namespace LTF.LA34
open LTF.A.Model LTF.B.HeadCheck
open LTF.LA34.Fold (Value Stack)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {M : Type} [Ops M]

private def entry (w c : M) : Prop :=
  (∃ i j, c = binaryCode 0 i j) ∨
  (∃ i j, c = binaryCode 1 i j) ∨
  (∃ x, c = negCode x ∧ bit w x) ∨
  (∃ x y, c = binaryCode 3 x y ∧ bit w x ∧ bit w y) ∨
  (∃ i y, c = binaryCode 4 i y ∧ bit w y)

private theorem entry_iff (w c : M) : entry w c ↔ Node (bit w) c := by
  constructor
  · rintro (⟨i,j,rfl⟩|⟨i,j,rfl⟩|⟨x,rfl,hx⟩|⟨x,y,rfl,hx,hy⟩|⟨i,y,rfl,hy⟩)
    · exact .eq i j
    · exact .mem i j
    · exact .neg x hx
    · exact .imp x y hx hy
    · exact .all i y hy
  · intro h
    cases h with
    | eq i j => exact .inl ⟨i,j,rfl⟩
    | mem i j => exact .inr (.inl ⟨i,j,rfl⟩)
    | neg x hx => exact .inr (.inr (.inl ⟨x,rfl,hx⟩))
    | imp x y hx hy => exact .inr (.inr (.inr (.inl ⟨x,y,rfl,hx,hy⟩)))
    | all i y hy => exact .inr (.inr (.inr (.inr ⟨i,y,rfl,hy⟩)))

theorem formed_def : Definable (Formed : M → Prop) := by
  have e : (Formed : M → Prop) = fun c => ∃ w, bit w c ∧ ∀ z, bit w z → entry w z := by
    funext c
    simp only [Formed,entry_iff]
  rw [e]
  unfold entry binaryCode negCode bit pair S
  definable

variable [IsPA M]

private theorem nodeMap {P Q : M → Prop} {c : M} (h : Node P c)
    (f : ∀ x, lt x c → P x → Q x) : Node Q c := by
  cases h with
  | eq i j => exact .eq i j
  | mem i j => exact .mem i j
  | neg x hx => exact .neg x (f x (negSmall x) hx)
  | imp x y hx hy => exact .imp x y (f x (leftSmall 3 x y) hx) (f y (rightSmall 3 x y) hy)
  | all i y hy => exact .all i y (f y (rightSmall 4 i y) hy)

/-- Reassemble child certificates even when the codes and certificate
sizes are nonstandard. Only nodes through c are put in the new mask. -/
theorem formNode {c : M} (h : Node Formed c) : Formed c := by
  have d := formed_def (M := M)
  have hp : Definable (fun z => z = c ∨ Formed z) := by
    unfold Definable
    exact dp_or (dp_eq (dt_var 0) (dt_const c)) (app₁ d (dt_var 0))
  obtain ⟨w,bound,hm⟩ := comprehension hp (S c)
  have put : bit w c := (hm c (lt_succ_self _)).mpr (.inl rfl)
  refine ⟨w,put,?_⟩
  intro z hz
  have small : lt z (S c) := by
    obtain ⟨q,_,r,_,e⟩ := hz
    have low : le (pow (num 2) z) w := by
      rw [e]
      exact le_trans (le_mul_of_pos_right _ (zero_lt_succ (mul (num 2) q)))
        (le_add_right (pair z q) r)
    apply Classical.byContradiction
    intro bad
    exact not_lt_of_le (le_trans (pow_le_pow_two (le_of_not_lt bad)) low) bound
  have node : Node Formed z := by
    rcases (hm z small).mp hz with rfl|⟨u,hu,close⟩
    · exact h
    · exact nodeMap (close z hu) (fun _ _ hx => ⟨u,hx,close⟩)
  exact nodeMap node (fun x hx hx' => (hm x (lt_trans hx small)).mpr (.inr hx'))

namespace Formation

private def choose (k : Nat) (a b : B.Raw.A) : B.Raw.A :=
  let n := B.Raw.A.id.hd
  .ite n (.tag k [n.tl.hd,n.tl.tl.hd]) a b

private def single (a b : B.Raw.A) : B.Raw.A :=
  let n := B.Raw.A.id.hd
  .ite n (.tag 2 [n.tl.hd]) a b

/-- The private step of B.Raw.wf, by definitional equality. -/
private def inspectNode : B.Raw.A :=
  let p := B.Raw.A.id.tl.hd
  let q := B.Raw.A.id.tl.tl
  choose 0 (.lit 1) (choose 1 (.lit 1)
    (single p (choose 3 (B.Raw.TapeAux.both p q) (choose 4 q (.lit 0)))))

private theorem binaryTest {k : Nat} {a b : B.Raw.A} {n r t : M}
    (h : Runs (choose k a b) (pair n r) t) :
    (∃ x y, n = binaryCode k x y ∧ Runs a (pair n r) t) ∨ Runs b (pair n r) t := by
  obtain ⟨u,v,hu,hv,⟨e,ok⟩|⟨_,no⟩⟩ := runIf h
  · obtain ⟨j,s,hj,hs,hv⟩ := runPair hv
    obtain ⟨x,l,_,hl,hs⟩ := runPair hs
    obtain ⟨y,z,_,hz,hl⟩ := runPair hl
    exact .inl ⟨x,y,by rw [← fstOf hu,e,hv,hs,hl,runLit hj,runLit hz] <;> rfl,ok⟩
  · exact .inr no

private theorem unaryTest {a b : B.Raw.A} {n r t : M}
    (h : Runs (single a b) (pair n r) t) :
    (∃ x, n = negCode x ∧ Runs a (pair n r) t) ∨ Runs b (pair n r) t := by
  obtain ⟨u,v,hu,hv,⟨e,ok⟩|⟨_,no⟩⟩ := runIf h
  · obtain ⟨j,s,hj,hs,hv⟩ := runPair hv
    obtain ⟨x,z,_,hz,hs⟩ := runPair hs
    exact .inl ⟨x,by rw [← fstOf hu,e,hv,hs,runLit hj,runLit hz] <;> rfl,ok⟩
  · exact .inr no

private theorem output {n p q v : M}
    (left : ∀ (k : Nat) x r, n = pair (num k) (pair x r) → Value Formed x p)
    (right : ∀ (k : Nat) x y, n = binaryCode k x y → Value Formed y q)
    (h : Runs inspectNode (pair n (pair p q)) v) : Value Formed n v := by
  have first : ∀ z, Runs B.Raw.A.id.tl.hd (pair n (pair p q)) z → z = p :=
    fun _ h => hdOf (fun _ hh => sndOf hh) h
  have second : ∀ z, Runs B.Raw.A.id.tl.tl (pair n (pair p q)) z → z = q :=
    fun _ h => tlOf (fun _ hh => sndOf hh) h
  rcases binaryTest h with ⟨i,j,e,h⟩ | h
  · exact .inr ⟨runLit h,e.symm ▸ formNode (.eq i j)⟩
  rcases binaryTest h with ⟨i,j,e,h⟩ | h
  · exact .inr ⟨runLit h,e.symm ▸ formNode (.mem i j)⟩
  rcases unaryTest h with ⟨x,e,h⟩ | h
  · rw [first v h]
    rcases left 2 x (num 0) e with no|⟨yes,hx⟩
    · exact .inl no
    · exact .inr ⟨yes,e.symm ▸ formNode (.neg x hx)⟩
  rcases binaryTest h with ⟨x,y,e,h⟩ | h
  · obtain ⟨a,b,ha,hb,⟨eq,good⟩|⟨_,bad⟩⟩ := runIf h
    · have ep : p = num 1 := (first a ha).symm.trans (eq.trans (runLit hb))
      have hx := left 3 x (pair y (num 0)) e
      rw [ep] at hx
      have fx := (Or.resolve_left hx oneNe).2
      rw [second v good]
      rcases right 3 x y e with no|⟨yes,hy⟩
      · exact .inl no
      · exact .inr ⟨yes,e.symm ▸ formNode (.imp x y fx hy)⟩
    · exact .inl (runLit bad)
  rcases binaryTest h with ⟨i,y,e,h⟩ | h
  · rw [second v h]
    rcases right 4 i y e with no|⟨yes,hy⟩
    · exact .inl no
    · exact .inr ⟨yes,e.symm ▸ formNode (.all i y hy)⟩
  · exact .inl (runLit h)

private def base : B.Raw.A := B.Raw.A.id.tl.tl
private def index : B.Raw.A := B.Raw.A.id.tl.hd
private def successor : B.Raw.A := .add index (.lit 1)

private theorem stage {c i z w : M} (stack : Stack Formed i z)
    (h : Runs (B.Raw.A.makeStep (.lit 0) (.comp inspectNode B.Raw.A.id.tl))
      (pair c (pair i z)) w) :
    ∃ u, w = pair u z ∧ Value Formed (S i) u := by
  let a := pair c (pair i z)
  have old : ∀ v, Runs base a v → v = z :=
    fun _ h => tlOf (fun _ hh => sndOf hh) h
  have time : ∀ v, Runs index a v → v = i :=
    fun _ h => hdOf (fun _ hh => sndOf hh) h
  have nextIndex : ∀ v, Runs successor a v → v = S i := by
    intro v hv
    obtain ⟨j,t,hj,ht,e⟩ := Fold.runAdd hv
    rw [e,time j hj,runLit ht] <;> rfl
  obtain ⟨u,r,hu,hr,e⟩ := runPair h
  refine ⟨u,e.trans (congrArg (pair u) (old r hr)),?_⟩
  obtain ⟨payload,hp,hcalc⟩ := runComp hu
  obtain ⟨d,t,_,ht,ep⟩ := runPair hp
  obtain ⟨n,l,hn,hl,et⟩ := runPair ht
  obtain ⟨p,q,hleft,hright,el⟩ := runPair hl
  obtain ⟨v,hv,result⟩ := runComp hcalc
  rw [ep] at hv
  rw [sndOf hv,et,el,nextIndex n hn] at result
  refine output ?_ ?_ result
  · intro k x tail eq
    have child : ∀ b, Runs successor.child a b → b = x := by
      intro b hb
      refine hdOf (q := tail) ?_ hb
      intro j hj
      exact tlOf (p := num k) (fun d hd => (nextIndex d hd).trans eq) hj
    have small : lt x (S i) := by
      rw [eq]
      exact lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
    exact Fold.access stack old time child small hleft
  · intro k x y eq
    have child : ∀ b, Runs successor.tl.child a b → b = y := by
      intro b hb
      refine hdOf (q := num 0) ?_ hb
      intro j hj
      refine tlOf (p := x) ?_ hj
      intro t ht
      exact tlOf (p := num k) (fun d hd => (nextIndex d hd).trans eq) ht
    have small : lt y (S i) := by rw [eq]; exact rightSmall k x y
    exact Fold.access stack old time child small hright

end Formation

/-- A scan that returns one on the premise supplies exactly the
formation table consumed by LA34.agree. -/
theorem formedOfRun {c : M} (h : Runs B.Raw.wf c (num 1)) : Formed c :=
  Fold.fold (x := c) (f := Formation.inspectNode) formed_def
    (fun _ _ _ stack step => Formation.stage stack step) h

#print axioms formedOfRun
end LTF.LA34
