import LTF.B.FromTape.Scan

/-! Standard finite derivations can be inserted as blocks in a tape of
arbitrary internal length. Every introduced row is checked in the model.
The induction on the program here controls its values on numerals only. -/
namespace LTF.B.FromTape.Scan
open LTF.A.Model
open LTF.B.HeadCheck

variable {M : Type} [Ops M] [IsPA M] {a : Raw.A} {x p : M} {z : Nat}

private theorem parts (e : z ≠ 0) :
    (num z : M) = pair (num (B.hd z)) (num (B.tl z)) := by
  rw [← numCons,cons_hd_tl e]

private theorem hdNum (h : Runs a x (num z)) : Runs a.hd x (num (B.hd z)) := by
  by_cases e : z = 0
  · subst z
    rw [B.hd_zero]
    exact hdZero h
  · rw [parts e] at h
    exact hdRun h

private theorem tlNum (h : Runs a x (num z)) : Runs a.tl x (num (B.tl z)) := by
  by_cases e : z = 0
  · subst z
    rw [B.tl_zero]
    exact tlZero h
  · rw [parts e] at h
    exact tlRun h

private theorem reachNum {f : Raw.A}
    (h : ∀ n : Nat, Runs f (num n : M) (num (f.run n))) (u d i : Nat) :
    Reach f (num u : M) (num d) (num i) (num (Raw.recN f u d i)) := by
  induction i with
  | zero => exact fun _ hs => hs.1
  | succ i ih =>
    rw [Raw.recN_succ,numeral i]
    have g := h (cons u (cons i (Raw.recN f u d i)))
    rw [numCons,numCons] at g
    exact ih.step g

theorem runNum (a : Raw.A) (x : Nat) : Runs a (num x : M) (num (a.run x)) := by
  induction a generalizing x with
  | id => exact idRun _
  | lit k => exact litRun k _
  | hd a ha => exact hdNum (ha x)
  | tl a ha => exact tlNum (ha x)
  | pair a b ha hb =>
    rw [Raw.A.run_pair,numCons]
    exact pairRun (ha x) (hb x)
  | add a b ha hb =>
    rw [Raw.A.run_add,num_add]
    exact addRun (ha x) (hb x)
  | sub a b ha hb =>
    rw [Raw.A.run_sub]
    by_cases h : b.run x ≤ a.run x
    · apply subRun (ha x) (hb x)
      rw [← num_add,Nat.sub_add_cancel h]
    · have e := Nat.le_of_lt (Nat.lt_of_not_ge h)
      rw [Nat.sub_eq_zero_of_le e]
      refine subZero (ha x) (hb x) ⟨num (b.run x - a.run x),?_⟩
      rw [← num_add,Nat.add_comm,Nat.sub_add_cancel e]
  | ite a b c d ha hb hc hd =>
    rw [Raw.A.run_ite]
    by_cases h : a.run x = b.run x
    · rw [if_pos h]
      have g := ha x
      rw [h] at g
      exact ifPos g (hb x) (hc x)
    · rw [if_neg h]
      exact ifNeg (ha x) (hb x) (fun e => h (num_inj.mp e)) (hd x)
  | comp f g hf hg => exact compRun (hg x) (hf _)
  | prim a b f ha hb hf =>
    rw [Raw.A.run_prim]
    exact primRun (ha x) (hb x) (reachNum hf x _ _)

theorem wfNum (q : Fm) : WF (num q.code : M) := by
  have h := runNum (M := M) Raw.wf q.code
  rw [Raw.wf_code] at h
  exact h

theorem axNum {o : Origin} {q : Fm} (h : o.read (.te embedding) = some q) :
    Ax (num o.code) (num q.code : M) := by
  have r := runNum (M := M) (Raw.ax embedding) (cons o.code q.code)
  have e := (Raw.ax_iff embedding o.code q.code).mpr ⟨o,q,rfl,rfl,h⟩
  rw [e,numCons] at r
  exact r

theorem impNum (r q : Fm) :
    (num (Fm.imp r q).code : M) = H.pack 3 [num r.code,num q.code] := by
  simp only [Fm.code, B.node, encList, id_eq, numCons] <;> rfl

theorem allNum (i : Nat) (q : Fm) :
    (num (Fm.all i q).code : M) = H.pack 4 [num i,num q.code] := by
  simp only [Fm.code, B.node, encList, id_eq, numCons] <;> rfl

private def Stored (p : M) (d : Tape) :=
  ∀ i q, refAt d i = some q → Has p (num q.code)

private theorem lineNum {d : Tape} {l : Line} (hp : Valid p) (get : Stored p d)
    (ok : l.ok (.te embedding) d = true) :
    ∃ v, (Valid v ∧ Has v (num l.out.code) ∧ ∀ y, Has p y → Has v y) ∧
      Accept v (num l.out.code) := by
  rcases l with ⟨q,r⟩
  change ∃ v, (Valid v ∧ Has v (num q.code) ∧ ∀ y, Has p y → Has v y) ∧
    Accept v (num q.code)
  cases r with
  | ax o =>
    simp only [Line.ok,decide_eq_true_eq] at ok
    exact ax hp (wfNum q) (axNum ok)
  | mp i j b =>
    simp only [Line.ok,decide_eq_true_eq] at ok
    have hi := get i _ ok.1
    rw [impNum] at hi
    exact mp hp (wfNum q) (get j b ok.2) hi
  | gen i k b =>
    simp only [Line.ok,decide_eq_true_eq] at ok
    have hq := wfNum (M := M) q
    rw [ok.2,allNum] at hq ⊢
    exact gen hp hq (get i b ok.1)

private theorem tapeNum {d : Tape} (hp : Valid p) (ok : B.scan (.te embedding) d = true) :
    ∃ v, Valid v ∧ (∀ y, Has p y → Has v y) ∧ Stored v d ∧
      ∀ q, refAt d 0 = some q → Accept v (num q.code) := by
  induction d with
  | nil =>
    refine ⟨p,hp,fun _ h => h,?_,?_⟩
    · intro i q e
      simp [refAt] at e
    · intro q e
      simp [refAt] at e
  | cons l d ih =>
    rw [B.scan,Bool.and_eq_true] at ok
    obtain ⟨u,hu,old,get,_⟩ := ih ok.1
    obtain ⟨v,⟨hv,top,keep⟩,acc⟩ := lineNum hu get ok.2
    refine ⟨v,hv,fun y hy => keep y (old y hy),?_,?_⟩
    · intro i q e
      cases i with
      | zero =>
        simp [refAt] at e
        exact e ▸ top
      | succ j =>
        exact keep _ (get j q (by simpa [refAt] using e))
    · intro q e
      simp [refAt] at e
      exact e ▸ acc

theorem appendNum {d : Tape} {q : Fm} (hp : Valid p)
    (hc : check (.te embedding) d q = true) :
    ∃ v, (Valid v ∧ Has v (num q.code) ∧ ∀ y, Has p y → Has v y) ∧
      Accept v (num q.code) := by
  obtain ⟨ok,head⟩ := check_iff.mp hc
  obtain ⟨v,hv,old,get,acc⟩ := tapeNum hp ok
  exact ⟨v,⟨hv,get 0 q head,old⟩,acc q head⟩

end LTF.B.FromTape.Scan

