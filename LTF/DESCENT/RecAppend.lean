import LTF.DESCENT.Initial
import LTF.TOP3.Critical

/-! The graph of an arithmetic recursion grows by one ordered pair.
Only the entries of the graph are required to be natural. No object
collecting all natural numbers is needed. -/
namespace LTF.DESCENT.Ambient
open LTF.A.Model hiding Entry
open LTF.B.ArithGraph

variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {x i j u v : X}
  {b : X → X → Prop} {d : X → X → X → Prop} (a : Ambient w)
include a

private theorem recPair (k t : X) : ∃ p, Pair w.mem p k t := by
  obtain ⟨z,hz⟩ := a.emptyRow
  have two (y r : X) : ∃ c, Doubleton w.mem c y r := by
    obtain ⟨s,hs⟩ := a.insert z y
    obtain ⟨c,hc⟩ := a.insert s r
    exact ⟨c,fun q => by simp only [hc,hs,hz q,false_or]⟩
  obtain ⟨s,hs⟩ := two k k
  obtain ⟨r,hr⟩ := two k t
  obtain ⟨p,hp⟩ := two s r
  exact ⟨p,s,r,hs,hr,hp⟩

private theorem recFresh (j : X) : ¬ w.mem j j := by
  obtain ⟨z,hz⟩ := a.emptyRow
  obtain ⟨s,hs⟩ := a.insert z j
  have hit := (hs j).mpr (Or.inr rfl)
  obtain ⟨y,hy,least⟩ := a.minimal s ⟨j,hit⟩
  have eq := ((hs y).mp hy).resolve_left (hz y)
  subst y
  exact fun loop => least j loop hit

theorem recStart (hx : InOmega w.mem x) (hi : InOmega w.mem i) (hz : B.IsNum w.mem 0 i)
    (hu : InOmega w.mem u) (base : b x u) : RecGraph w.mem b d x i u := by
  obtain ⟨p,hp⟩ := a.recPair i u
  obtain ⟨f,hf⟩ := a.insert i p
  have only (q : X) (hq : w.mem q f) : q = p := ((hf q).mp hq).resolve_left (hz q)
  have init : Entry w.mem f i u := ⟨p,(hf p).mpr (Or.inr rfl),hp⟩
  refine ⟨hx,hi,f,⟨?_,?_⟩,⟨i,u,hz,init,base⟩,?_,init⟩
  · intro q hq
    rw [only q hq]
    exact ⟨i,u,Or.inr rfl,hu,hp⟩
  · intro k hk
    have eq : k = i := Or.resolve_left hk (hz k)
    subst k
    refine ⟨u,init,?_⟩
    rintro t ⟨q,hq,read⟩
    rw [only q hq] at read
    exact (G.op_unique (r := w.mem) (p := p) (x := i) (y := t)
      (a := i) (b := u) read hp).2
  intro k hk
  exact (hz k hk).elim

theorem recAppend (h : RecGraph w.mem b d x i u) (hj : InOmega w.mem j)
    (s : B.IsSucc w.mem i j)
    (stepBound : ∀ k, w.mem k i → ∀ l, B.IsSucc w.mem k l → AtMost w.mem l i)
    (hv : InOmega w.mem v) (step : d x u v) : RecGraph w.mem b d x j v := by
  obtain ⟨hx,_,f,fn,⟨z,t,hz,init,base⟩,steps,last⟩ := h
  obtain ⟨p,hp⟩ := a.recPair j v
  obtain ⟨g,hg⟩ := a.insert f p
  have fresh := a.recFresh j
  have add : Entry w.mem g j v := ⟨p,(hg p).mpr (Or.inr rfl),hp⟩
  have keep (k y : X) (old : Entry w.mem f k y) : Entry w.mem g k y := by
    obtain ⟨q,hq,pair⟩ := old
    exact ⟨q,(hg q).mpr (Or.inl hq),pair⟩
  have read (k y : X) (e : Entry w.mem g k y) : Entry w.mem f k y ∨ k = j ∧ y = v := by
    obtain ⟨q,hq,pair⟩ := e
    rcases (hg q).mp hq with old|eq
    · exact Or.inl ⟨q,old,pair⟩
    rw [eq] at pair
    exact Or.inr (G.op_unique (r := w.mem) (p := p) (x := k) (y := y)
      (a := j) (b := v) pair hp)
  have prior (k y : X) (hk : w.mem k j) (e : Entry w.mem g k y) : Entry w.mem f k y := by
    rcases read k y e with old|⟨eq,_⟩
    · exact old
    exact (fresh (eq ▸ hk)).elim
  have finalValue (y : X) (e : Entry w.mem g j y) : y = v := by
    rcases read j y e with ⟨q,hq,pair⟩|hit
    · obtain ⟨k,r,bound,_,other⟩ := fn.1 q hq
      have eq := (G.op_unique (r := w.mem) (p := q) (x := j) (y := y)
        (a := k) (b := r) pair other).1
      subst k
      exact (fresh ((s j).mpr bound)).elim
    exact hit.2
  refine ⟨hx,hj,g,⟨?_,?_⟩,⟨z,t,hz,keep _ _ init,base⟩,?_,add⟩
  · intro q hq
    rcases (hg q).mp hq with old|eq
    · obtain ⟨k,r,bound,nat,other⟩ := fn.1 q old
      exact ⟨k,r,Or.inl ((s k).mpr bound),nat,other⟩
    rw [eq]
    exact ⟨j,v,Or.inr rfl,hv,hp⟩
  · intro k hk
    rcases hk with low|eq
    · obtain ⟨y,e,unique⟩ := fn.2 k ((s k).mp low)
      exact ⟨y,keep _ _ e,fun r hr => unique r (prior k r low hr)⟩
    subst k
    exact ⟨v,add,finalValue⟩
  intro k hk l succ y ey r er
  have py := prior k y hk ey
  rcases (s k).mp hk with low|eq
  · have here := (s l).mpr (stepBound k low l succ)
    exact steps k low l succ y py r (prior l r here er)
  subst k
  have eq : l = j := a.ext l j (fun q => (succ q).trans (s q).symm)
  subst l
  obtain ⟨_,_,unique⟩ := fn.2 i (Or.inr rfl)
  rw [(unique y py).trans (unique u last).symm,finalValue r er]
  exact step

#print axioms recStart
#print axioms recAppend
end LTF.DESCENT.Ambient
