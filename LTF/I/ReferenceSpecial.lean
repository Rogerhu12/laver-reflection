import LTF.I.ReferenceFamily
import LTF.A.ArithmeticNum
import LTF.A.DropModel

/-! Standard constant leaves embed as checked suffixes even in nonstandard
models. Fixed-rule generalization uses the literal tail. In the MP cases
the right premise instead occurs with an older tape appended. -/
namespace LTF.I.References
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal
open LTF.B.Internal.Replay
variable {M : Type} [Ops M] [IsPA M]

private theorem rowEq {q r p z s t : M} (e : row q r p = row z s t) :
    q = z ∧ r = s ∧ p = t := by
  have a := pair_inj e
  have b := pair_inj (pair_inj a.1).2
  exact ⟨b.1,(pair_inj b.2).1,a.2⟩

private theorem tripleEq {k l : Nat} {i j a u v b : M} (e : three k i j a = three l u v b) :
    k = l ∧ i = u ∧ j = v ∧ a = b := by
  have h := pair_inj e
  have f := pair_inj h.2
  have g := pair_inj f.2
  exact ⟨num_inj.mp h.1,f.1,g.1,(pair_inj g.2).1⟩

private theorem axTag {k : Nat} {o i j a : M} (e : one 0 o = three k i j a) : 0 = k :=
  num_inj.mp (pair_inj e).1

def Direct (d q : M) := Runs (Raw.verify embedding) (pair d q) (num 1)

private theorem groundDirect {p : Tape} {q : Fm} (ok : check .zf p q = true) :
    Direct (num (tapeCode p) : M) (num q.code) := by
  have ht := sound (Raw.scan_num ((Prf_code TE p q).trans (lift_check embedding ok)))
    (M := M) Fin.elim0
  rw [satGraph] at ht
  exact ht

variable {d q z p i j x a : M}

theorem fixedGen (h : Fixed d q) (e : d = row z (three 2 i x a) p) :
    Direct d q ∨ (q = z ∧ q = allCode x a ∧ ∃ u, Drops p i u ∧ Checked u a) := by
  obtain ⟨w₀,l₀,f⟩ := fixedFamily h
  cases f with
  | ground t f ok => exact .inl (groundDirect ok)
  | ax => have := axTag (rowEq e).2.1; contradiction
  | mp => have := (tripleEq (rowEq e).2.1).1; contradiction
  | gen t w l y b hp =>
    obtain ⟨hz,hr,ht⟩ := rowEq e
    obtain ⟨_,hk,hy,hb⟩ := tripleEq hr
    right
    rw [← ht,← hk,← hy,← hb]
    exact ⟨hz,rfl,t,drops_start _,checkProved _ w l _ hp⟩

theorem spliceNotGen (h : Spliced d q) (e : d = row z (three 2 i x a) p) : False := by
  cases spliceFamily h with
  | splice =>
    have := (tripleEq (rowEq e).2.1).1
    contradiction

theorem fixedMP (h : Fixed d q) (e : d = row z (three 1 i j a) p) :
    Direct d q ∨ (q = z ∧ j = num 0 ∧ ∃ t w l u s,
      p = joinTape u s t ∧ Cert t w l (impCode a q) ∧ Cert u s i a) := by
  obtain ⟨w₀,l₀,f⟩ := fixedFamily h
  cases f with
  | ground t f ok => exact .inl (groundDirect ok)
  | ax => have := axTag (rowEq e).2.1; contradiction
  | gen => have := (tripleEq (rowEq e).2.1).1; contradiction
  | mp t w l u s k b c hp hu =>
    obtain ⟨hz,hr,ht⟩ := rowEq e
    obtain ⟨_,hk,hj,hb⟩ := tripleEq hr
    right
    rw [← hk,← hb]
    exact ⟨hz,hj.symm,t,w,l,u,s,ht.symm,hp,hu⟩

theorem spliceMP (h : Spliced d q) (e : d = row z (three 1 i j a) p) :
    q = z ∧ j = num 0 ∧ ∃ t w l u s k v r b,
      p = joinTape v r (modusTape t u s k b (impCode a q)) ∧
      Cert t w l (impCode b (impCode a q)) ∧ Direct u b ∧
      Runs Raw.meta u (pair s k) ∧ Cert v r i a := by
  cases spliceFamily h with
  | splice t w l u s k v r m b c f hp hu hs hv =>
    obtain ⟨hz,hr,ht⟩ := rowEq e
    obtain ⟨_,hm,hj,hc⟩ := tripleEq hr
    rw [← hm,← hc]
    exact ⟨hz,hj.symm,t,w,l,u,s,k,v,r,b,ht.symm,hp,hu,hs,hv⟩

end LTF.I.References
