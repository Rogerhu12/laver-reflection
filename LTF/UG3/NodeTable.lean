import LTF.UG3.Invoke

/-! The five Tarski clauses, each with uniformly renamable parameters. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

def ranging (v r s k c : Nat) := all 57 (imp (Three.switched v k s 57) (query r c 57))

def identityRule (v r : Nat) : Template := fun s a b c _ =>
  imp (maps s 6 v) (imp (conj (mem a 6) (conj (mem b 6) (tag 0 c a b)))
    (iff (query r c s) (equalReads s a b)))

def memberRule (v r : Nat) : Template := fun s a b c _ =>
  imp (maps s 6 v) (imp (conj (mem a 6) (conj (mem b 6) (tag 1 c a b)))
    (iff (query r c s) (Three.reads s a b)))

def arrowRule (v r : Nat) : Template := fun s a b c _ =>
  imp (maps s 6 v) (imp (conj (mem a 7) (conj (mem b 7) (tag 3 c a b)))
    (iff (query r c s) (imp (query r a s) (query r b s))))

def binderRule (v r : Nat) : Template := fun s a b c _ =>
  imp (maps s 6 v) (imp (conj (mem a 6) (conj (mem b 7) (tag 4 c a b)))
    (iff (query r c s) (ranging v r s a b)))

def deniedRule (v r : Nat) : Template := fun s a _ c _ =>
  imp (maps s 6 v) (imp (conj (mem a 7) (unaryTag 2 c a))
    (iff (query r c s) (neg (query r a s))))

theorem identityRuleUniform {v r : Nat} (hv : v < 10) (hr : r < 10) :
    Uniform (identityRule v r) := by
  intro s a b c d x y hx k h
  have h₀ : 20 ≤ x := by omega
  have p : v ≠ x := by omega
  have q : r ≠ x := by omega
  have u : 6 ≠ x := by omega
  have n45 : 45 ≠ x := by omega
  have m45 := h.away 45 (by decide) (by decide)
  have n46 : 46 ≠ x := by omega
  have m46 := h.away 46 (by decide) (by decide)
  constructor
  · simp [identityRule,equalReads,ex,iff,conj,allowed,mapsOk s v x y h,
      tagOk 0 c a b x y h₀ h,queryOk r c s x y h,
      queryOk s a 45 x y h,
      queryOk s b 46 x y h,m45,m46]
  · simp [identityRule,equalReads,ex,iff,conj,change,mapsChange s v x y hx,
      tagChange 0 c a b x y h₀,queryChange r c s x y h₀,
      queryChange s a 45 x y h₀,
      queryChange s b 46 x y h₀,n45,n46,
      substAt,p,q,u]

theorem memberRuleUniform {v r : Nat} (hv : v < 10) (hr : r < 10) :
    Uniform (memberRule v r) := by
  intro s a b c d x y hx k h
  have h₀ : 20 ≤ x := by omega
  have p : v ≠ x := by omega
  have q : r ≠ x := by omega
  have u : 6 ≠ x := by omega
  have n45 : 45 ≠ x := by omega
  have m45 := h.away 45 (by decide) (by decide)
  have n46 : 46 ≠ x := by omega
  have m46 := h.away 46 (by decide) (by decide)
  constructor
  · simp [memberRule,Three.reads,ex,iff,conj,allowed,mapsOk s v x y h,
      tagOk 1 c a b x y h₀ h,queryOk r c s x y h,
      queryOk s a 45 x y h,
      queryOk s b 46 x y h,m45,m46]
  · simp [memberRule,Three.reads,ex,iff,conj,change,mapsChange s v x y hx,
      tagChange 1 c a b x y h₀,queryChange r c s x y h₀,
      queryChange s a 45 x y h₀,
      queryChange s b 46 x y h₀,n45,n46,
      substAt,p,q,u]

theorem arrowRuleUniform {v r : Nat} (hv : v < 10) (hr : r < 10) :
    Uniform (arrowRule v r) := by
  intro s a b c d x y hx k h
  have h₀ : 20 ≤ x := by omega
  have p : v ≠ x := by omega
  have q : r ≠ x := by omega
  have u : 7 ≠ x := by omega
  constructor
  · simp [arrowRule,iff,conj,allowed,mapsOk s v x y h,
      tagOk 3 c a b x y h₀ h,queryOk r c s x y h,
      queryOk r a s x y h,
      queryOk r b s x y h]
  · simp [arrowRule,iff,conj,change,mapsChange s v x y hx,
      tagChange 3 c a b x y h₀,queryChange r c s x y h₀,
      queryChange r a s x y h₀,
      queryChange r b s x y h₀,
      substAt,p,q,u]

theorem binderRuleUniform {v r : Nat} (hv : v < 10) (hr : r < 10) :
    Uniform (binderRule v r) := by
  intro s a b c d x y hx k h
  have h₀ : 20 ≤ x := by omega
  have p : v ≠ x := by omega
  have q : r ≠ x := by omega
  have u : 6 ≠ x := by omega
  have w : 7 ≠ x := by omega
  have n57 : 57 ≠ x := by omega
  have m57 := h.away 57 (by decide) (by decide)
  constructor
  · simp [binderRule,ranging,Three.switched,iff,conj,allowed,mapsOk s v x y h,
      tagOk 4 c a b x y h₀ h,queryOk r c s x y h,
      queryOk r b 57 x y h,
      mapsOk 57 v x y h,offOk a s 57 x y h,m57]
  · simp [binderRule,ranging,Three.switched,iff,conj,change,mapsChange s v x y hx,
      tagChange 4 c a b x y h₀,queryChange r c s x y h₀,
      queryChange r b 57 x y h₀,
      mapsChange 57 v x y hx,offChange a s 57 x y hx k,n57,
      substAt,p,q,u,w]

theorem deniedRuleUniform {v r : Nat} (hv : v < 10) (hr : r < 10) :
    Uniform (deniedRule v r) := by
  intro s a b c d x y hx k h
  have h₀ : 20 ≤ x := by omega
  have p : v ≠ x := by omega
  have q : r ≠ x := by omega
  have u : 7 ≠ x := by omega
  constructor
  · simp [deniedRule,iff,conj,allowed,mapsOk s v x y h,
      unitOk 2 c a x y h₀ h,queryOk r c s x y h,
      queryOk r a s x y h]
  · simp [deniedRule,iff,conj,change,mapsChange s v x y hx,
      unaryChange 2 c a x y h₀,queryChange r c s x y h₀,
      queryChange r a s x y h₀,
      substAt,p,q,u]

private def identityRule3 : Rule (table 3 8) (calls (identityRule 3 8)) := by
  have d : Seq [table 3 8] (table 3 8) := Seq.top
  have m : Seq [maps 10 6 3,table 3 8] (maps 10 6 3) := Seq.top
  have w := (d.first.spec.weak.mp m).spec.spec.spec
  have t := Seq.gen 10 (Seq.gen 50 (Seq.gen 51 (Seq.gen 52
    (Seq.gen 53 w.intro (fresh (by decide))) (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))) (fresh (by decide))
  have z : Seq [table 3 8] (calls (identityRule 3 8)) := alpha t (by decide +kernel)
  exact z.intro.proof

private def memberRule3 : Rule (table 3 8) (calls (memberRule 3 8)) := by
  have d : Seq [table 3 8] (table 3 8) := Seq.top
  have m : Seq [maps 10 6 3,table 3 8] (maps 10 6 3) := Seq.top
  have w := (d.second.first.spec.weak.mp m).first.spec.spec.spec
  have t := Seq.gen 10 (Seq.gen 50 (Seq.gen 51 (Seq.gen 52
    (Seq.gen 53 w.intro (fresh (by decide))) (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))) (fresh (by decide))
  have z : Seq [table 3 8] (calls (memberRule 3 8)) := alpha t (by decide +kernel)
  exact z.intro.proof

private def arrowRule3 : Rule (table 3 8) (calls (arrowRule 3 8)) := by
  have d : Seq [table 3 8] (table 3 8) := Seq.top
  have m : Seq [maps 10 6 3,table 3 8] (maps 10 6 3) := Seq.top
  have w := (d.second.first.spec.weak.mp m).second.first.spec.spec.spec
  have t := Seq.gen 10 (Seq.gen 50 (Seq.gen 51 (Seq.gen 52
    (Seq.gen 53 w.intro (fresh (by decide))) (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))) (fresh (by decide))
  have z : Seq [table 3 8] (calls (arrowRule 3 8)) := alpha t (by decide +kernel)
  exact z.intro.proof

private def binderRule3 : Rule (table 3 8) (calls (binderRule 3 8)) := by
  have d : Seq [table 3 8] (table 3 8) := Seq.top
  have m : Seq [maps 10 6 3,table 3 8] (maps 10 6 3) := Seq.top
  have w := (d.second.first.spec.weak.mp m).second.second.spec.spec.spec
  have t := Seq.gen 10 (Seq.gen 50 (Seq.gen 51 (Seq.gen 52
    (Seq.gen 53 w.intro (fresh (by decide))) (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))) (fresh (by decide))
  have z : Seq [table 3 8] (calls (binderRule 3 8)) := alpha t (by decide +kernel)
  exact z.intro.proof

private def deniedRule3 : Rule (table 3 8) (calls (deniedRule 3 8)) := by
  have d : Seq [table 3 8] (table 3 8) := Seq.top
  have m : Seq [maps 10 6 3,table 3 8] (maps 10 6 3) := Seq.top
  have w := (d.second.second.spec.weak.mp m).spec.spec
  have t := Seq.gen 10 (Seq.gen 51 (Seq.gen 50 (Seq.gen 52
    (Seq.gen 53 w.intro (fresh (by decide))) (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))) (fresh (by decide))
  have z : Seq [table 3 8] (calls (deniedRule 3 8)) := alpha t (by decide +kernel)
  exact z.intro.proof

private def identityRule4 : Rule (table 4 9) (calls (identityRule 4 9)) := by
  have d : Seq [table 4 9] (table 4 9) := Seq.top
  have m : Seq [maps 10 6 4,table 4 9] (maps 10 6 4) := Seq.top
  have w := (d.first.spec.weak.mp m).spec.spec.spec
  have t := Seq.gen 10 (Seq.gen 50 (Seq.gen 51 (Seq.gen 52
    (Seq.gen 53 w.intro (fresh (by decide))) (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))) (fresh (by decide))
  have z : Seq [table 4 9] (calls (identityRule 4 9)) := alpha t (by decide +kernel)
  exact z.intro.proof

private def memberRule4 : Rule (table 4 9) (calls (memberRule 4 9)) := by
  have d : Seq [table 4 9] (table 4 9) := Seq.top
  have m : Seq [maps 10 6 4,table 4 9] (maps 10 6 4) := Seq.top
  have w := (d.second.first.spec.weak.mp m).first.spec.spec.spec
  have t := Seq.gen 10 (Seq.gen 50 (Seq.gen 51 (Seq.gen 52
    (Seq.gen 53 w.intro (fresh (by decide))) (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))) (fresh (by decide))
  have z : Seq [table 4 9] (calls (memberRule 4 9)) := alpha t (by decide +kernel)
  exact z.intro.proof

private def arrowRule4 : Rule (table 4 9) (calls (arrowRule 4 9)) := by
  have d : Seq [table 4 9] (table 4 9) := Seq.top
  have m : Seq [maps 10 6 4,table 4 9] (maps 10 6 4) := Seq.top
  have w := (d.second.first.spec.weak.mp m).second.first.spec.spec.spec
  have t := Seq.gen 10 (Seq.gen 50 (Seq.gen 51 (Seq.gen 52
    (Seq.gen 53 w.intro (fresh (by decide))) (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))) (fresh (by decide))
  have z : Seq [table 4 9] (calls (arrowRule 4 9)) := alpha t (by decide +kernel)
  exact z.intro.proof

private def binderRule4 : Rule (table 4 9) (calls (binderRule 4 9)) := by
  have d : Seq [table 4 9] (table 4 9) := Seq.top
  have m : Seq [maps 10 6 4,table 4 9] (maps 10 6 4) := Seq.top
  have w := (d.second.first.spec.weak.mp m).second.second.spec.spec.spec
  have t := Seq.gen 10 (Seq.gen 50 (Seq.gen 51 (Seq.gen 52
    (Seq.gen 53 w.intro (fresh (by decide))) (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))) (fresh (by decide))
  have z : Seq [table 4 9] (calls (binderRule 4 9)) := alpha t (by decide +kernel)
  exact z.intro.proof

private def deniedRule4 : Rule (table 4 9) (calls (deniedRule 4 9)) := by
  have d : Seq [table 4 9] (table 4 9) := Seq.top
  have m : Seq [maps 10 6 4,table 4 9] (maps 10 6 4) := Seq.top
  have w := (d.second.second.spec.weak.mp m).spec.spec
  have t := Seq.gen 10 (Seq.gen 51 (Seq.gen 50 (Seq.gen 52
    (Seq.gen 53 w.intro (fresh (by decide))) (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))) (fresh (by decide))
  have z : Seq [table 4 9] (calls (deniedRule 4 9)) := alpha t (by decide +kernel)
  exact z.intro.proof

structure Laws (Γ : List Formula) (v r : Nat) where
  hv : v < 10
  hr : r < 10
  identityRuleAt : Seq Γ (calls (identityRule v r))
  memberRuleAt : Seq Γ (calls (memberRule v r))
  arrowRuleAt : Seq Γ (calls (arrowRule v r))
  binderRuleAt : Seq Γ (calls (binderRule v r))
  deniedRuleAt : Seq Γ (calls (deniedRule v r))

def Laws.extend {Γ Δ : List Formula} {v r : Nat} (l : Laws Γ v r) (e : Inclusion Γ Δ) :
    Laws Δ v r := ⟨l.hv, l.hr,
    e.use l.identityRuleAt,
    e.use l.memberRuleAt,
    e.use l.arrowRuleAt,
    e.use l.binderRuleAt,
    e.use l.deniedRuleAt⟩

def laws3 {Γ : List Formula} (h : Seq Γ (table 3 8)) : Laws Γ 3 8 := ⟨by decide, by decide,
    (Seq.mp.liftTree identityRule3).mp h,
    (Seq.mp.liftTree memberRule3).mp h,
    (Seq.mp.liftTree arrowRule3).mp h,
    (Seq.mp.liftTree binderRule3).mp h,
    (Seq.mp.liftTree deniedRule3).mp h⟩

def laws4 {Γ : List Formula} (h : Seq Γ (table 4 9)) : Laws Γ 4 9 := ⟨by decide, by decide,
    (Seq.mp.liftTree identityRule4).mp h,
    (Seq.mp.liftTree memberRule4).mp h,
    (Seq.mp.liftTree arrowRule4).mp h,
    (Seq.mp.liftTree binderRule4).mp h,
    (Seq.mp.liftTree deniedRule4).mp h⟩

end LTF.UG3.Arity
