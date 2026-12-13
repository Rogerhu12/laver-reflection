import LTF.LA34.Syntax
import LTF.LA34.Fold

/-! Internal formation of the MP antecedent. Invert the five
reconstruction tests of Raw.wf and read the two computed offsets
in the same stack. A positive stack entry carries a finite syntax
certificate, with no reference to signs or assignments. -/
namespace LTF.LA34
open LTF.A.Model LTF.B.HeadCheck
open LTF.LA34.Fold (Stack)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {M : Type} [Ops M]

variable [IsPA M]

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
    (left : ∀ (k : Nat) x r, n = pair (num k) (pair x r) → Fold.Value Formed x p)
    (right : ∀ (k : Nat) x y, n = binaryCode k x y → Fold.Value Formed y q)
    (h : Runs inspectNode (pair n (pair p q)) v) : Fold.Value Formed n v := by
  have first : ∀ z, Runs B.Raw.A.id.tl.hd (pair n (pair p q)) z → z = p :=
    fun _ h => hdOf (fun _ hh => sndOf hh) h
  have second : ∀ z, Runs B.Raw.A.id.tl.tl (pair n (pair p q)) z → z = q :=
    fun _ h => tlOf (fun _ hh => sndOf hh) h
  rcases binaryTest h with ⟨i,j,e,h⟩ | h
  · exact .inr ⟨runLit h,e.symm ▸ Formed.intro (.eq i j)⟩
  rcases binaryTest h with ⟨i,j,e,h⟩ | h
  · exact .inr ⟨runLit h,e.symm ▸ Formed.intro (.mem i j)⟩
  rcases unaryTest h with ⟨x,e,h⟩ | h
  · rw [first v h]
    rcases left 2 x (num 0) e with no|⟨yes,hx⟩
    · exact .inl no
    · exact .inr ⟨yes,e.symm ▸ Formed.intro (.neg x hx)⟩
  rcases binaryTest h with ⟨x,y,e,h⟩ | h
  · obtain ⟨a,b,ha,hb,⟨eq,good⟩|⟨_,bad⟩⟩ := runIf h
    · have ep : p = num 1 := (first a ha).symm.trans (eq.trans (runLit hb))
      have hx := left 3 x (pair y (num 0)) e
      rw [ep] at hx
      have fx := (Or.resolve_left hx oneNe).2
      rw [second v good]
      rcases right 3 x y e with no|⟨yes,hy⟩
      · exact .inl no
      · exact .inr ⟨yes,e.symm ▸ Formed.intro (.imp x y fx hy)⟩
    · exact .inl (runLit bad)
  rcases binaryTest h with ⟨i,y,e,h⟩ | h
  · rw [second v h]
    rcases right 4 i y e with no|⟨yes,hy⟩
    · exact .inl no
    · exact .inr ⟨yes,e.symm ▸ Formed.intro (.all i y hy)⟩
  · exact .inl (runLit h)

private def base : B.Raw.A := B.Raw.A.id.tl.tl
private def index : B.Raw.A := B.Raw.A.id.tl.hd
private def successor : B.Raw.A := .add index (.lit 1)

private theorem stage {c i z w : M} (stack : Stack Formed i z)
    (h : Runs (B.Raw.A.makeStep (.lit 0) (.comp inspectNode B.Raw.A.id.tl))
      (pair c (pair i z)) w) :
    ∃ u, w = pair u z ∧ Fold.Value Formed (S i) u := by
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
  Fold.fold (x := c) (f := Formation.inspectNode) formedDef
    (fun _ _ _ stack step => Formation.stage stack step) h

#print axioms formedOfRun
end LTF.LA34
