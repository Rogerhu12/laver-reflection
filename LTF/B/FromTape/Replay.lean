import LTF.B.FromTape.Dispatch
import LTF.B.FromTape.Prefix
import LTF.B.FromTape.Logical
import LTF.B.FromTape.WellFormed
import LTF.B.FromTape.Scan
import LTF.B.FromTape.Source

namespace LTF.B.FromTape
open LTF.A.Model HeadCheck
open LTF.I.Direct (independent)
open Source (impS negS allS)
open WellFormed (Known ofEarlier transfer unfoldKnown)
variable {M : Type} [Ops M] {B c l i p a b q x : M}

theorem valid_def : Definable (Scan.Valid (M := M)) := by
  unfold Definable Scan.Valid
  apply dp_all
  apply dp_all
  apply dp_imp
  · unfold Drops DropClosed mark bit pair S
    definable
  · apply dp_imp
    · exact dp_not (dp_eq (dt_var 0) (dt_const (num 0)))
    · exact app₂ (dRuns (M := M) (Raw.TapeAux.good Raw.wf (Raw.ax embedding)))
        (dt_var 0) (dt_const (num 1))

theorem has_def : Definable₂ (Scan.Has (M := M)) := by
  unfold Definable₂ Scan.Has
  apply dp_and
  · exact app₂ (dRuns (M := M) Raw.wf) (dt_var 1) (dt_const (num 1))
  · apply dp_ex
    apply dp_ex
    apply dp_ex
    unfold row Drops DropClosed mark bit pair S
    definable

variable [IsPA M]

private theorem pair_eq {a b u v : M} : pair a b = pair u v ↔ a = u ∧ b = v :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem knownImp (ok : Source.Checked B c l) (h : Known B c l (impS a b)) :
    Known B c l a ∧ Known B c l b := by
  obtain ⟨i,k,hi,hk⟩ := unfoldKnown ok h
  simp [Source.WF,Source.IsAtom,Source.equal,Source.member,impS,negS,allS,
    H.pack,pair_eq,num_inj,and_assoc] at hk
  exact ⟨ofEarlier hi hk.1,ofEarlier hi hk.2⟩

theorem knownAll (ok : Source.Checked B c l) (h : Known B c l (allS x a)) :
    Known B c l a := by
  obtain ⟨i,k,hi,hk⟩ := unfoldKnown ok h
  simp [Source.WF,Source.IsAtom,Source.equal,Source.member,impS,negS,allS,
    H.pack,pair_eq,num_inj,and_assoc] at hk
  exact ofEarlier hi hk.2

/-- Side conditions for the two quantified logic rules and replacement.
No proof-tape conclusion occurs in either field. -/
structure Side (B c l : M) : Prop where
  free : ∀ a x, Known B c l a → H.Seen B c l 1 [a,x] →
    Runs Raw.free (pair x a) (num 0)
  replace : ∀ a x y u, Known B c l a → H.Seen B c l 2 [a,x,y,u] →
    Runs Raw.safe (pair x (pair y a)) (num 1) ∧ Runs Raw.subst (pair x (pair y a)) u

theorem logic_origin (ok : Source.Checked B c l) (side : Side B c l)
    (hi : lt i l) (h : Known B c l q) (rule : Source.Logical (H.Seen B c i) q) :
    ∃ o, Scan.Ax o q := by
  rcases rule with ⟨a,b,rfl⟩ | ⟨a,b,d,rfl⟩ | ⟨a,b,rfl⟩ |
      ⟨x,a,b,absent,rfl⟩ | ⟨x,rfl⟩ | ⟨a,x,y,u,sub,eq⟩
  · obtain ⟨ha,hba⟩ := knownImp ok h
    exact ⟨_,Logical.kRule (transfer ok ha) (transfer ok (knownImp ok hba).1)⟩
  · obtain ⟨ha,hbd⟩ := knownImp ok (knownImp ok h).1
    obtain ⟨hb,hd⟩ := knownImp ok hbd
    exact ⟨_,Logical.sRule (transfer ok ha) (transfer ok hb) (transfer ok hd)⟩
  · obtain ⟨ha,hb⟩ := knownImp ok (knownImp ok h).2
    exact ⟨_,Logical.contraRule (transfer ok ha) (transfer ok hb)⟩
  · obtain ⟨ha,hb⟩ := knownImp ok (knownAll ok (knownImp ok h).1)
    obtain ⟨j,hj,dj⟩ := absent
    have f := side.free a x ha ⟨j,lt_trans hj hi,dj⟩
    exact ⟨_,Logical.distRule (transfer ok ha) (transfer ok hb) f⟩
  · exact ⟨_,Logical.reflRule x⟩
  · obtain ⟨j,hj,dj⟩ := sub
    have mem : H.Seen B c l 2 [a,x,y,u] := ⟨j,lt_trans hj hi,dj⟩
    rcases eq with rfl | rfl
    · have ha := knownAll ok (knownImp ok h).1
      obtain ⟨s,t⟩ := side.replace _ _ _ _ ha mem
      exact ⟨_,Logical.specRule (transfer ok ha) s t⟩
    · have ha := (knownImp ok (knownImp ok h).2).1
      obtain ⟨s,t⟩ := side.replace _ _ _ _ ha mem
      exact ⟨_,Logical.replaceRule (transfer ok ha) s t⟩

def Adds (p q : M) : Prop := ∃ t, Extension Scan.Valid Scan.Has p q t ∧ Accepted t q

/-- Stated separately because the two axiom templates need not have
identical codes. Both premises are local to a single source position. -/
structure AxiomSteps (B c l : M) : Prop where
  zf : ∀ i, lt i l → ∀ q, Known B c l q → Source.ZF (H.Seen B c i) q →
    ∀ p, Scan.Valid p → Adds p q
  scheme : ∀ i, lt i l → ∀ m a, H.Seen B c i 4 [m,num 0,a] →
    Known B c l (Source.exS (num 0) (Source.andS a Source.embeddingCode)) →
    ∀ p, Scan.Valid p → Adds p (Source.exS (num 0) (Source.andS a Source.embeddingCode))

theorem append_row (check : Source.Checked B c l) (side : Side B c l)
    (ax : AxiomSteps B c l) (hi : lt i l) (d : H.Digit B c i (H.pack 5 [q]))
    (hp : Scan.Valid p) (keep : Stores Scan.Has B c i p) : Adds p q := by
  obtain ⟨r,dr,step⟩ := check i hi
  rw [H.digit_unique dr d] at step
  obtain ⟨⟨k,hk⟩,rule⟩ := step.proved
  have hq := ofEarlier hi hk
  rcases rule with logic | zf | scheme | ⟨a,ha,hai⟩ | ⟨x,a,ha,rfl⟩
  · obtain ⟨o,ho⟩ := logic_origin check side hi hq logic
    exact Scan.ax hp (transfer check hq) ho
  · exact ax.zf i hi q hq zf p hp
  · obtain ⟨m,a,ha,rfl⟩ := scheme
    exact ax.scheme i hi m a ha hq p hp
  · exact Scan.mp hp (transfer check hq) (keep a ha) (keep _ hai)
  · exact Scan.gen hp (transfer check hq) (keep a ha)

/-- Every occurrence is available as a checked target head. This exports
the raw valid list as well, so a later derivation may still refer to q. -/
theorem import_proof (check : Source.Checked B c l) (side : Side B c l)
    (ax : AxiomSteps B c l) (endRow : H.Seen B c l 5 [q]) :
    ∃ t, Scan.Valid t ∧ Scan.Has t q ∧ Accepted t q := by
  apply replay_to (B := B) (c := c) (l := l) (q := q)
    (finish := fun t w => Scan.Valid t ∧ Scan.Has t w ∧ Accepted t w)
    valid_def has_def Scan.empty _ endRow
  intro i hi a da p hp keep
  obtain ⟨t,ht,accepted⟩ := append_row check side ax hi da hp keep
  exact ⟨t,ht,ht.1,ht.2.1,accepted⟩

end LTF.B.FromTape
