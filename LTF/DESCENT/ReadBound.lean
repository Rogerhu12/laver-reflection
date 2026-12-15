import LTF.DESCENT.ReadMatrix

/-! For fixed names, compare in a common sufficiently late certificate.
For existence, choose the certificate after fixing the witness address. -/
namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.TOPQUOT LTF.RULES.LongTrial.Number
open LTF.I.Translate.Internal (high)
variable {M X : Type} [Ops M] [IsPA M] {D : Table M} {L : Kit D.raw} {A : D.Arithmetic}
open LTF.I.Translate LTF.I.Translate.Internal
open LTF.I.Translate.PAInd LTF.I.Translate.Source
namespace Bridge
variable (T : Bridge L A)
variable {a b d e p q x y : M}

private theorem oneName (he : Names L A e d) (hx : L.Digit A x)
    (fx : T.Eval a e x) (hy : D.R y x) (b c : M) :
    ∃ n v j, Drops n d (num 0) ∧ Evaluates a n v ∧ lt j v ∧
      (T.F c e ↔ Holds c n) ∧ (T.F b (pair y e) ↔ Holds b (pair j n)) := by
  have dy := T.arith.down _ _ hx hy
  obtain ⟨k,u,hu,⟨n,dn,hn⟩,f,g,t,l,m⟩ :=
    T.pick (T.join (T.actual he) (T.join fx (T.join (T.holds he c)
      (T.join (T.holds (he.extend dy) b) (T.join (T.above y) (T.above x))))))
  obtain ⟨v,hv,ev⟩ := f n hn
  obtain ⟨j,hj⟩ := T.total k u hu y l dy.1
  have low := (T.compare k u hu y x l m dy.1 hx.1 j v hj hv).2.mp hy
  exact ⟨n,v,j,dn,ev,low,g n hn,t _ (extendTuple hn hj)⟩

private theorem someName (he : Names L A e d) (hx : L.Digit A x)
    (fx : T.Eval a e x) (b c t : M) (ht : t = num 3 ∨ t = num 4)
    (hit : ∀ n v, Drops n d (num 0) → Evaluates a n v →
      (T.F c e ↔ Holds c n) → ∃ j, lt j v ∧ Mode t b (pair j n)) :
    ∃ y, D.R y x ∧ ((t = num 3 ∧ T.F b (pair y e)) ∨
      (t = num 4 ∧ ¬ T.F b (pair y e))) := by
  let y := LTF.RULES.LongTrial.Number.witness (LTF.RULES.LongTrial.Number.seek t x b e)
  obtain ⟨k,u,hu,⟨n,dn,hn⟩,f,g,l,m,r,s,o⟩ :=
    T.pick (T.join (T.actual he) (T.join fx (T.join (T.holds he c)
      (T.join (T.above x) (T.join (T.above b) (T.join (T.above e)
        (T.join (T.above y) (T.above (pair y e)))))))))
  obtain ⟨v,hv,ev⟩ := f n hn
  obtain ⟨hy,j,_,hj,h⟩ := T.find k u hu t x b e ht l m r s hx.1 n v hn hv
    (hit n v dn ev (g n hn))
  have hye := he.extend (T.arith.down x y hx hy)
  have eq := T.truth k u hu b (pair y e) m o _ (extendTuple hn hj)
    ⟨S d,hye.1,fun i hi z hz => (hye.2 _ hi _ hz).1⟩
  refine ⟨y,hy,?_⟩
  rw [eq]
  exact h

theorem boundedAll (he : Names L A e d) (hx : L.Digit A x) (fx : T.Eval a e x)
    (r : T.Matrix b (S d) q) :
    T.F (node 11 a b) e ↔ ∀ y, D.R y x → T.F b (pair y e) := by
  constructor
  · intro h y hy
    obtain ⟨n,v,j,dn,ev,low,f,g⟩ := T.oneName he hx fx hy b (node 11 a b)
    have cell := allCell ev (fun i => (r.1 _ (drops_next i dn)).1)
    exact g.mpr (cell.truth.mp (f.mp h) j low)
  · intro h
    apply Classical.byContradiction
    intro no
    have hit (n v : M) (dn : Drops n d (num 0)) (ev : Evaluates a n v)
        (f : T.F (node 11 a b) e ↔ Holds (node 11 a b) n) :
        ∃ j, lt j v ∧ Mode (num 4) b (pair j n) := by
      have cell := allCell ev (fun i => (r.1 _ (drops_next i dn)).1)
      apply Classical.byContradiction
      intro none
      apply no
      apply f.mpr
      apply cell.truth.mpr
      intro j low
      exact Classical.byContradiction fun bad => none ⟨j,low,.inr ⟨rfl,bad⟩⟩
    obtain ⟨y,hy,g⟩ := T.someName he hx fx b (node 11 a b) (num 4) (.inr rfl) hit
    rcases g with ⟨eq,_⟩ | ⟨_,neg⟩
    · exact (by decide : (4 : Nat) ≠ 3) (num_inj.mp eq)
    exact neg (h y hy)

theorem boundedEx (he : Names L A e d) (hx : L.Digit A x) (fx : T.Eval a e x)
    (r : T.Matrix b (S d) q) :
    T.F (node 12 a b) e ↔ ∃ y, D.R y x ∧ T.F b (pair y e) := by
  constructor
  · intro h
    have hit (n v : M) (dn : Drops n d (num 0)) (ev : Evaluates a n v)
        (f : T.F (node 12 a b) e ↔ Holds (node 12 a b) n) :
        ∃ j, lt j v ∧ Mode (num 3) b (pair j n) := by
      have cell := exCell ev (fun i => (r.1 _ (drops_next i dn)).1)
      obtain ⟨j,l,g⟩ := cell.truth.mp (f.mp h)
      exact ⟨j,l,.inl ⟨rfl,g⟩⟩
    obtain ⟨y,hy,g⟩ := T.someName he hx fx b (node 12 a b) (num 3) (.inl rfl) hit
    rcases g with ⟨_,yes⟩ | ⟨eq,_⟩
    · exact ⟨y,hy,yes⟩
    exact ((by decide : (3 : Nat) ≠ 4) (num_inj.mp eq)).elim
  · rintro ⟨y,hy,h⟩
    obtain ⟨n,v,j,dn,ev,low,f,g⟩ := T.oneName he hx fx hy b (node 12 a b)
    have cell := exCell ev (fun i => (r.1 _ (drops_next i dn)).1)
    exact f.mpr (cell.truth.mpr ⟨j,low,g.mp h⟩)

#print axioms boundedAll
#print axioms boundedEx
end Bridge
end LTF.DESCENT.Readout
