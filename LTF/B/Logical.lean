import LTF.B.TreeOps

namespace LTF.B.Raw

namespace LogicCheck

def yes := A.lit 1
def no := A.lit 0
def meet (g h : A) := A.ite g yes h no
def join (g h : A) := A.ite g yes yes h
def test (x y : A) := A.ite x y yes no
def implies (a b : A) := A.tag 3 [a,b]
def forallF (x a : A) := A.tag 4 [x,a]
def isFm (x : A) := A.comp wf x

theorem meet_iff (a b : A) (z : Nat) :
    (meet a b).run z = 1 ↔ a.run z = 1 ∧ b.run z = 1 := by
  simp only [meet, yes, no, A.run_ite, A.run_lit]
  by_cases h : a.run z = 1 <;> simp [h]

theorem join_iff (a b : A) (z : Nat) :
    (join a b).run z = 1 ↔ a.run z = 1 ∨ b.run z = 1 := by
  simp only [join, yes, A.run_ite, A.run_lit]
  by_cases h : a.run z = 1 <;> simp [h]

theorem test_iff (a b : A) (z : Nat) :
    (test a b).run z = 1 ↔ a.run z = b.run z := by
  simp [test, yes, no]

/-- Check the complete annotation and the reconstructed conclusion.
Substitution and generalization side conditions are tested separately. -/
def build (o q a b c : A) : A :=
  let xy := A.pair a (A.pair b c)
  let can := A.comp safe xy
  let inst := A.comp subst xy
  let ab := meet (isFm a) (isFm b)
  let k := meet (test o (A.tag 0 [a,b]))
    (meet ab (test q (implies a (implies b a))))
  let s := meet (test o (A.tag 1 [a,b,c]))
    (meet ab (meet (isFm c) (test q (implies (implies a (implies b c))
      (implies (implies a b) (implies a c))))))
  let contra := meet (test o (A.tag 2 [a,b]))
    (meet ab (test q (implies (implies (A.tag 2 [b]) (A.tag 2 [a])) (implies a b))))
  let spec := meet (test o (A.tag 3 [a,b,c]))
    (meet (isFm c) (meet can (test q (implies (forallF a c) inst))))
  let dist := meet (test o (A.tag 4 [a,b,c]))
    (meet (isFm b) (meet (isFm c)
      (meet (test (A.comp free (A.pair a b)) no)
        (test q (implies (forallF a (implies b c)) (implies b (forallF a c)))))))
  let refl := meet (test o (A.tag 5 [a])) (test q (A.tag 0 [a,a]))
  let repl := meet (test o (A.tag 6 [a,b,c]))
    (meet (isFm c) (meet can (test q (implies (A.tag 0 [a,b]) (implies c inst)))))
  join k (join s (join contra (join spec (join dist (join refl repl)))))

def Matches (o q a b c : Nat) : Prop :=
  (o = node 0 [a,b] ∧ (wf.run a = 1 ∧ wf.run b = 1) ∧ q = node 3 [a,node 3 [b,a]]) ∨
  (o = node 1 [a,b,c] ∧ (wf.run a = 1 ∧ wf.run b = 1) ∧ wf.run c = 1 ∧
    q = node 3 [node 3 [a,node 3 [b,c]],node 3 [node 3 [a,b], node 3 [a,c]]]) ∨
  (o = node 2 [a,b] ∧ (wf.run a = 1 ∧ wf.run b = 1) ∧
    q = node 3 [node 3 [node 2 [b],node 2 [a]],node 3 [a,b]]) ∨
  (o = node 3 [a,b,c] ∧ wf.run c = 1 ∧ safe.run (cons a (cons b c)) = 1 ∧
    q = node 3 [node 4 [a,c],subst.run (cons a (cons b c))]) ∨
  (o = node 4 [a,b,c] ∧ wf.run b = 1 ∧ wf.run c = 1 ∧ free.run (cons a b) = 0 ∧
    q = node 3 [node 4 [a,node 3 [b,c]],node 3 [b,node 4 [a,c]]]) ∨
  (o = node 5 [a] ∧ q = node 0 [a,a]) ∨
  (o = node 6 [a,b,c] ∧ wf.run c = 1 ∧ safe.run (cons a (cons b c)) = 1 ∧
    q = node 3 [node 0 [a,b],node 3 [c,subst.run (cons a (cons b c))]])

theorem build_iff (o q a b c : A) (z : Nat) :
    (build o q a b c).run z = 1 ↔
    Matches (o.run z) (q.run z) (a.run z) (b.run z) (c.run z) := by
  simp only [build, join_iff, meet_iff, test_iff, implies, forallF, isFm, no, A.run_tag,
    List.map_cons, List.map_nil, A.run_pair, A.run_comp, A.run_lit, Matches]

theorem sound {o q x y z : Nat} (h : Matches o q x y z) :
    ∃ v : Origin, ∃ a : Fm, o = v.code ∧ q = a.code ∧ v.read .zf = some a ∧
      (∀ u, v ≠ .zf u) := by
  rcases h with ⟨ho,⟨hx,hy⟩,hq⟩ | ⟨ho,⟨hx,hy⟩,hz,hq⟩ | ⟨ho,⟨hx,hy⟩,hq⟩ |
    ⟨ho,hz,hs,hq⟩ | ⟨ho,hy,hz,hf,hq⟩ | ⟨ho,hq⟩ | ⟨ho,hz,hs,hq⟩
  · obtain ⟨a,rfl⟩ := (wf_iff _).mp hx
    obtain ⟨b,rfl⟩ := (wf_iff _).mp hy
    exact ⟨.k a b, .imp a (.imp b a), ho, hq, rfl, by simp⟩
  · obtain ⟨a,rfl⟩ := (wf_iff _).mp hx
    obtain ⟨b,rfl⟩ := (wf_iff _).mp hy
    obtain ⟨c,rfl⟩ := (wf_iff _).mp hz
    exact ⟨.s a b c, .imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)),
      ho, hq, rfl, by simp⟩
  · obtain ⟨a,rfl⟩ := (wf_iff _).mp hx
    obtain ⟨b,rfl⟩ := (wf_iff _).mp hy
    exact ⟨.contra a b, .imp (.imp (.neg b) (.neg a)) (.imp a b), ho, hq, rfl, by simp⟩
  · obtain ⟨a,rfl⟩ := (wf_iff _).mp hz
    simp [safe_code] at hs
    rw [subst_code] at hq
    exact ⟨.inst x y a, .imp (.all x a) (a.sub x y), ho, hq,
      by simp [Origin.read, hs], by simp⟩
  · obtain ⟨a,rfl⟩ := (wf_iff _).mp hy
    obtain ⟨b,rfl⟩ := (wf_iff _).mp hz
    simp [free_code] at hf
    exact ⟨.dist x a b, .imp (.all x (.imp a b)) (.imp a (.all x b)), ho, hq,
      by simp [Origin.read, hf], by simp⟩
  · exact ⟨.refl x, .eq x x, ho, hq, rfl, by simp⟩
  · obtain ⟨a,rfl⟩ := (wf_iff _).mp hz
    simp [safe_code] at hs
    rw [subst_code] at hq
    exact ⟨.subst x y a, .imp (.eq x y) (.imp a (a.sub x y)), ho, hq,
      by simp [Origin.read, hs], by simp⟩

end LogicCheck

open LogicCheck

def logical : A :=
  let o := A.id.hd
  build o A.id.tl o.tl.hd o.tl.tl.hd o.tl.tl.tl.hd

private theorem eval_logical (o q : Nat) :
    logical.run (cons o q) = 1 ↔
      Matches o q (hd (tl o)) (hd (tl (tl o))) (hd (tl (tl (tl o)))) := by
  simp only [logical, build_iff, A.run_hd, A.run_tl, A.run_id, hd_cons, tl_cons]

private theorem firstArg (k x : Nat) (xs : List Nat) :
    hd (tl (node k (x :: xs))) = x := by simp [node, encList]

private theorem secondArg (k x y : Nat) (xs : List Nat) :
    hd (tl (tl (node k (x :: y :: xs)))) = y := by simp [node, encList]

private theorem thirdArg (k x y z : Nat) (xs : List Nat) :
    hd (tl (tl (tl (node k (x :: y :: z :: xs))))) = z := by simp [node, encList]

private theorem complete {v : Origin} {a : Fm} (h : v.read .zf = some a)
    (hg : ∀ z, v ≠ .zf z) : logical.run (cons v.code a.code) = 1 := by
  rw [eval_logical]
  cases v with
  | zf z => exact False.elim (hg z rfl)
  | scheme _ => contradiction
  | k | s | contra | refl =>
    cases Option.some.inj h
    simp [Origin.code, firstArg, secondArg, thirdArg, Matches, wf_code, Fm.code, node_inj]
  | inst | dist | subst =>
    simp [Origin.read] at h
    obtain ⟨hs,rfl⟩ := h
    simp [Origin.code, firstArg, secondArg, thirdArg, Matches, wf_code, Fm.code, node_inj,
      free_code, safe_code, subst_code, hs]

theorem logical_iff (o q : Nat) :
    logical.run (cons o q) = 1 ↔ ∃ v : Origin, ∃ a : Fm,
      o = v.code ∧ q = a.code ∧ v.read .zf = some a ∧ (∀ z, v ≠ .zf z) := by
  rw [eval_logical]
  constructor
  · exact sound
  · rintro ⟨v,a,rfl,rfl,h,hg⟩
    exact (eval_logical ..).mp (complete h hg)

end LTF.B.Raw
