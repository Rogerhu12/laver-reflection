import LTF.LA2.AllLanes

/-! Open the variables and body in PA. They are fields of this row,
not external formulas. For a compiled instantiation the two names
coincide and the output body is exactly the original one. -/
namespace LTF.LA2.Guards
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.B.Internal (nodeT pairT)
open Checker (WF Safe Subst Absent arrow quant equal)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M]
variable {x y a u c o : M}

private theorem wrong {k j : Nat} {xs ys : List M}
    (e : H.pack k xs = H.pack j ys) (ne : k ≠ j) : False :=
  ne (num_inj.mp (pair_inj e).1)

private theorem triple {k : Nat} {i j z : M}
    (e : H.pack k [i,j,z] = H.pack k [x,y,a]) : i = x ∧ j = y ∧ z = a := by
  have h := (pair_inj e).2
  have h' := (pair_inj h).2
  exact ⟨(pair_inj h).1,(pair_inj h').1,(pair_inj (pair_inj h').2).1⟩

private theorem replAt (test : Checker.Cases o c) (e : o = H.pack 6 [x,y,a]) :
    WF a ∧ Safe x y a ∧ ∃ u, Subst x y a u ∧ c = arrow (equal x y) (arrow a u) := by
  cases test with
  | repl i j b v wf safe hsub =>
    obtain ⟨rfl,rfl,rfl⟩ := triple e
    exact ⟨wf,safe,v,hsub,rfl⟩
  | _ => exact (wrong e (by decide)).elim

private theorem specAt (test : Checker.Cases o c) (e : o = H.pack 3 [x,y,a]) :
    WF a ∧ Safe x y a ∧ ∃ u, Subst x y a u ∧ c = arrow (quant x a) u := by
  cases test with
  | inst i j b v wf safe hsub =>
    obtain ⟨rfl,rfl,rfl⟩ := triple e
    exact ⟨wf,safe,v,hsub,rfl⟩
  | _ => exact (wrong e (by decide)).elim

private theorem selfAt (test : Catalogue.Built o c) (e : o = H.pack 3 [x,y,a]) :
    x = y ∧ c = arrow (quant x a) a := by
  cases test with
  | selfInst i b =>
    obtain ⟨h,h',hb⟩ := triple e
    exact ⟨h.symm.trans h',by rw [← h,← hb]⟩
  | _ => exact (wrong e (by decide)).elim

private theorem distAt (test : Checker.Cases o c) (e : o = H.pack 4 [x,y,a]) :
    WF y ∧ WF a ∧ Absent x y ∧ c = arrow (quant x (arrow y a)) (arrow y (quant x a)) := by
  cases test with
  | dist i b d wf wg free =>
    obtain ⟨rfl,rfl,rfl⟩ := triple e
    exact ⟨wf,wg,free,rfl⟩
  | _ => exact (wrong e (by decide)).elim

/-- Slots a,y,x,c,t,z,r,i,d,assignment,block. -/
def head (k : Nat) : Form 11 :=
  I.Instruction.starts (.var 4) (nodeT 0 [nodeT k [.var 2,.var 1,.var 0]])

def check : Form 11 := B.prfAt (.var 4) (.var 3)
def direct : Form 11 :=
  (B.Raw.verify B.embedding).graph (pairT (.var 4) (.var 3)) (.num 1)

def args : Term 11 := pairT (.var 2) (pairT (.var 1) (.var 0))

def operated (output : Term 12) : Form 11 :=
  .and (B.Raw.wf.graph (.var 0) (.num 1))
    (.and (B.Raw.safe.graph args (.num 1))
      (.ex (.and (B.Raw.subst.graph args.lift (.var 0)) (.eq (.var 4) output))))

def replaceBody : Form 11 :=
  operated (nodeT 3 [nodeT 0 [.var 3,.var 2],nodeT 3 [.var 1,.var 0]])

def specializeBody : Form 11 :=
  operated (nodeT 3 [nodeT 4 [.var 3,.var 1],.var 0])

def self : Form 11 :=
  .and (.eq (.var 2) (.var 1))
    (.eq (.var 3) (nodeT 3 [nodeT 4 [.var 2,.var 0],.var 0]))

def distribution : Form 11 :=
  .and (B.Raw.wf.graph (.var 1) (.num 1))
    (.and (B.Raw.wf.graph (.var 0) (.num 1))
      (.and (B.Raw.free.graph (pairT (.var 2) (.var 1)) (.num 0))
        (.eq (.var 3) (nodeT 3 [nodeT 4 [.var 2,nodeT 3 [.var 1,.var 0]],
          nodeT 3 [.var 1,nodeT 4 [.var 2,.var 0]]]))))

omit [IsPA M] in
private theorem fields (ρ : Fin 11 → M) (k : Nat) (h : sat ρ (head k)) :
    ∃ q p, ρ 4 = row q (one 0 (H.pack k [ρ 2,ρ 1,ρ 0])) p := by
  simp only [head,I.Instruction.starts,sat_ex,sat] at h
  exact h

omit [IsPA M] in
private theorem pass (ρ : Fin 11 → M) (out : Term 12)
    (wf : WF (ρ 0)) (safe : Safe (ρ 2) (ρ 1) (ρ 0))
    (sub : Subst (ρ 2) (ρ 1) (ρ 0) u) (eq : ρ 3 = val (ext u ρ) out) :
    sat ρ (operated out) := by
  rw [operated,sat_and,satGraph,sat_and,satGraph,sat_ex]
  refine ⟨wf,safe,u,?_⟩
  rw [sat_and,satGraph,val_lift]
  exact ⟨sub,eq⟩

private theorem checked (ρ : Fin 11 → M) (k : Nat) (hk : k < 7)
    (pr : sat ρ check) (ht : sat ρ (head k)) :
    Checker.Cases (H.pack k [ρ 2,ρ 1,ρ 0]) (ρ 3) ∨
      Catalogue.Built (H.pack k [ρ 2,ρ 1,ρ 0]) (ρ 3) := by
  obtain ⟨q,p,e⟩ := fields ρ k ht
  let σ := fun j : Fin 8 => ρ j.succ.succ.succ
  have pr' : sat σ (B.prfAt (.var 1) (.var 0)) :=
    (I.Lines.prf σ (.var 1) (.var 0)).mpr ((I.Lines.prf ρ (.var 4) (.var 3)).mp pr)
  let b := pair (ρ 2) (pair (ρ 1) (pair (ρ 0) (num 0)))
  have h := Catalogue.source σ pr' q p (num k) b (small hk) e
  rcases h.2 with raw|built
  · exact .inl (Checker.splitLogical raw)
  · exact .inr built

private theorem noReplacement (test : Catalogue.Built o c) (e : o = H.pack 6 [x,y,a]) :
    False := by
  cases test <;> exact wrong e (by decide)

theorem replacement : Proof [check,head 6] replaceBody := by
  apply I.consequence
  intro N ops pa ρ g
  rcases checked ρ 6 (by decide) (g _ (.head _)) (g _ (.tail _ (.head _))) with h|h
  · obtain ⟨wf,safe,u,sub,eq⟩ := replAt h rfl
    exact pass ρ (nodeT 3 [nodeT 0 [.var 3,.var 2],nodeT 3 [.var 1,.var 0]]) wf safe sub eq
  · exact (noReplacement h rfl).elim

theorem specialization : Proof [check,head 3] (B.Raw.unionF specializeBody self) := by
  apply I.consequence
  intro N ops pa ρ g
  rw [satUnion]
  rcases checked ρ 3 (by decide) (g _ (.head _)) (g _ (.tail _ (.head _))) with h|h
  · obtain ⟨wf,safe,u,sub,eq⟩ := specAt h rfl
    exact .inl (pass ρ (nodeT 3 [nodeT 4 [.var 3,.var 1],.var 0]) wf safe sub eq)
  · exact .inr ((sat_and ..).mpr (selfAt h rfl))

theorem directDistribution : Proof [direct,head 4] distribution := by
  apply I.consequence
  intro N ops pa ρ g
  obtain ⟨q,p,e⟩ := fields ρ 4 (g _ (.tail _ (.head _)))
  have h : sat ρ direct := g _ (.head _)
  rw [direct,satGraph,valPair] at h
  change Runs (B.Raw.verify B.embedding) (pair (ρ 4) (ρ 3)) (num 1) at h
  rw [e] at h
  let b := pair (ρ 2) (pair (ρ 1) (pair (ρ 0) (num 0)))
  have got := Scan.directCases (q := q) (p := p) (i := num 4) (b := b)
    (small (by decide)) h
  have h' : Checker.Cases (H.pack 4 [ρ 2,ρ 1,ρ 0]) (ρ 3) := got.2
  rw [distribution,sat_and,satGraph,sat_and,satGraph,sat_and,satGraph]
  exact distAt h' rfl

#print axioms replacement
#print axioms specialization
#print axioms directDistribution
end LTF.LA2.Guards
