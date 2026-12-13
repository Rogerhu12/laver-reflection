import LTF.I.ReferenceHorn
import LTF.A.AssignmentAccess

/-! Earlier checked lines in the actual suffix induction. The index on a
rule counts drops from its tail, even on nonstandard proofs. -/
namespace LTF.I.References
open Laver.Arith (Term Form Proof)
open A.Model B.HeadCheck
open B.Internal (pairT nodeT)

def MP : Prop :=
  ∀ {M : Type} [Ops M] [IsPA M] {d q z p i j a : M},
    Checked d q → d = row z (three 1 i j a) p →
    q = z ∧ ∃ u v, Drops p i u ∧ Checked u (impCode a q) ∧ Drops p j v ∧ Checked v a

def Gen : Prop :=
  ∀ {M : Type} [Ops M] [IsPA M] {d q z p i x a : M},
    Checked d q → d = row z (three 2 i x a) p →
    q = z ∧ q = allCode x a ∧ ∃ u, Drops p i u ∧ Checked u a

variable {M : Type} [Ops M] [IsPA M]

/-- Compose two *internal* suffixes. The index bound in drops_step
comes from the fact that the intermediate suffix is nonempty. -/
theorem chainDrops {d k t i u : M} (ht : Drops d k t) (hu : Drops t i u) :
    Drops d (add k i) u := by
  have dd := drops_def d
  have dt := drops_def t
  let P := fun j => ∀ v, Drops t j v → Drops d (add k j) v
  have dp : Definable P := by unfold P; definable
  suffices f : P i from f u hu
  apply induction_on i dp
  · intro v hv
    rw [add_zero,drops_zero.mp hv]
    exact ht
  · intro j ih v hv
    obtain ⟨z,_,_,_,_,h⟩ := drops_pair.mp hv
    have prev := ih _ h
    have hle : le (pair z v) d := lt_succ.mp prev.2.1
    have hj := lt_of_lt_of_le (lt_add_of_pos_right (add k j) (pair_pos z v))
      (drops_budget prev)
    rw [add_succ]
    exact drops_step hj (lt_of_lt_of_le (fst_lt_pair z v) hle)
      (lt_of_lt_of_le (snd_lt_pair z v) hle) hle prev

/-- Only the six ambient slots of the induction are kept when reading q. -/
def readAt (k : Nat) (truth : Form 7) (q : Term (6+k)) : Form (6+k) :=
  truth.sub (Fin.cases q (fun l => .var (param k l)))

/-- Retain both drops, the strict inequality and the original checker.
In a reading also record the result of applying its prior hypothesis. -/
def earlier (k : Nat) (T : Option (Form 7)) (d t p i u q : Term (6+k)) : Form (6+k) :=
  let ok := B.prfAt u q
  .and (A.Outer.suffix p i u) (.and (.lt u t)
    (.and (.ex (A.Outer.suffix d.lift (.var 0) u.lift))
      (match T with
       | none => ok
       | some truth => .and ok (readAt k truth q))))

/-- q,t,z,r,i,d,a,b. Keep every checked q on t. -/
def retain (f : Form 8) : Form 7 :=
  .all (.imp (B.prfAt (.var 1) (.var 0))
    (.and Lines.suffix.lift (.and (B.prfAt (.var 1) (.var 0)) f)))

/-- v,u,p,a,j,i,q,t,z,r,index,d,assignment,block. The two references
use the same a, first in the implication and then as the antecedent. -/
def mpFields (T : Option (Form 7)) : Form 14 :=
  .and (.eq (.var 7) (pairT (nodeT 0 [.var 6, nodeT 1 [.var 5,.var 4,.var 3]]) (.var 2)))
    (.and (earlier 8 T (.var 11) (.var 7) (.var 2) (.var 5) (.var 1) (nodeT 3 [.var 3,.var 6]))
      (earlier 8 T (.var 11) (.var 7) (.var 2) (.var 4) (.var 0) (.var 3)))

def mpResult (T : Option (Form 7)) : Form 7 :=
  retain (.ex (.ex (.ex (.ex (.ex (.ex (mpFields T)))))))

/-- u,p,a,x,i,q,t,z,r,index,d,assignment,block. The same binder x
occurs in both the instruction and the quantified conclusion. -/
def genFields (T : Option (Form 7)) : Form 13 :=
  .and (.eq (.var 6) (pairT (nodeT 0 [.var 5, nodeT 2 [.var 4,.var 3,.var 2]]) (.var 1)))
    (.and (.eq (.var 5) (nodeT 4 [.var 3,.var 2]))
      (earlier 7 T (.var 10) (.var 6) (.var 1) (.var 4) (.var 0) (.var 2)))

def genResult (T : Option (Form 7)) : Form 7 :=
  retain (.ex (.ex (.ex (.ex (.ex (genFields T))))))

def Reads (T : Option (Form 7)) (ρ : Fin 6 → M) (q : M) : Prop :=
  match T with
  | none => True
  | some truth => sat (ext q ρ) truth

def Prior (T : Option (Form 7)) (ρ : Fin 6 → M) (t : M) : Prop :=
  ∀ u q, lt u t → (∃ j, Drops (ρ 3) j u) → Checked u q → Reads T ρ q

theorem prior (r : Lines.Reading) (ρ : Fin 6 → M) (t : M)
    (ctx : SatCtx (ext t ρ) r.context) : Prior (some r.truth) ρ t := by
  intro u q ltU su chk
  have valU := (Lines.below_iff ρ t (Lines.valid r.truth)).mp (ctx _ (.head _)) u ltU
  have hs : sat (ext u ρ) Lines.suffix := by
    obtain ⟨j,hj⟩ := su
    exact (sat_ex ..).mpr ⟨j,(sat_suffix ..).mpr hj⟩
  have hc := (Lines.prf (ext q (ext u ρ)) (.var 1) (.var 0)).mpr chk
  exact (sat_skip ρ u q r.truth).mp (valU hs q hc)

omit [IsPA M] in
theorem satReadAt (k : Nat) (σ : Fin (6+k) → M) (truth : Form 7)
    (q : Term (6+k)) :
    sat σ (readAt k truth q) ↔ sat (ext (val σ q) (fun j : Fin 6 => σ (param k j))) truth := by
  rw [readAt,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun e => sat e truth)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem satEarlier (k : Nat) (σ : Fin (6+k) → M) (T : Option (Form 7))
    (d t p i u q : Term (6+k)) :
    sat σ (earlier k T d t p i u q) ↔
      Drops (val σ p) (val σ i) (val σ u) ∧ lt (val σ u) (val σ t) ∧
      (∃ j, Drops (val σ d) j (val σ u)) ∧ Checked (val σ u) (val σ q) ∧
      Reads T (fun j : Fin 6 => σ (param k j)) (val σ q) := by
  cases T <;>
    simp only [earlier,sat_and,sat_suffix,sat,sat_ex,val_lift,val,ext_zero,
      Lines.prf,Reads,satReadAt,Checked,and_true]

private theorem reference {T : Option (Form 7)} {ρ : Fin 6 → M}
    {t h p i u q : M} (pr : Prior T ρ t) (st : sat (ext t ρ) Lines.suffix)
    (ht : t = pair h p) (hu : Drops p i u) (hc : Checked u q) :
    Drops p i u ∧ lt u t ∧ (∃ j, Drops (ρ 3) j u) ∧ Checked u q ∧ Reads T ρ q := by
  obtain ⟨k,hs⟩ := (sat_ex ..).mp st
  have hk : Drops (ρ 3) k t := (sat_suffix ..).mp hs
  have hd : Drops t (S i) u := by rw [ht]; exact drops_next h hu
  have su : ∃ j, Drops (ρ 3) j u := ⟨_,chainDrops hk hd⟩
  have lu : lt u t := by
    rw [ht]
    exact lt_of_le_of_lt (lt_succ.mp hu.2.1) (snd_lt_pair h p)
  exact ⟨hu,lu,su,hc,pr u q lu su hc⟩

theorem applyMP (T : Option (Form 7)) (ρ : Fin 6 → M) (t : M)
    (mp : ∀ {q z p i j a}, Checked t q → t = row z (three 1 i j a) p →
      q = z ∧ ∃ u v, Drops p i u ∧ Checked u (impCode a q) ∧ Drops p j v ∧ Checked v a)
    (pr : Prior T ρ t) :
    sat (ext t ρ) (.imp (.and Lines.active (Instruction.mp (.var 0))) (mpResult T)) := by
  rw [sat,sat_and]
  rintro ⟨ha,hm⟩
  have hs := ((sat_and ..).mp ha).1
  simp only [Instruction.mp,Instruction.inference,Instruction.starts,sat_ex,sat] at hm
  obtain ⟨i,j,a,z,p,ht⟩ := hm
  change t = row z (three 1 i j a) p at ht
  rw [mpResult,retain,sat]
  intro q
  rw [sat,sat_and,sat_lift,sat_and]
  intro hq
  have hc : Checked t q := (Lines.prf (ext q (ext t ρ)) (.var 1) (.var 0)).mp hq
  obtain ⟨eq,u,v,hu,cu,hv,cv⟩ := mp hc ht
  subst z
  refine ⟨hs,hq,?_⟩
  simp only [sat_ex]
  refine ⟨i,j,a,p,u,v,?_⟩
  rw [mpFields,sat_and,sat_and,satEarlier 8,satEarlier 8]
  unfold row at ht
  exact ⟨ht,reference pr hs ht hu cu,reference pr hs ht hv cv⟩

private theorem applyGen (gen : Gen) (T : Option (Form 7)) (ρ : Fin 6 → M) (t : M)
    (pr : Prior T ρ t) :
    sat (ext t ρ) (.imp (.and Lines.active (Instruction.gen (.var 0))) (genResult T)) := by
  rw [sat,sat_and]
  rintro ⟨ha,hg⟩
  have hs := ((sat_and ..).mp ha).1
  simp only [Instruction.gen,Instruction.inference,Instruction.starts,sat_ex,sat] at hg
  obtain ⟨i,x,a,z,p,ht⟩ := hg
  change t = row z (three 2 i x a) p at ht
  rw [genResult,retain,sat]
  intro q
  rw [sat,sat_and,sat_lift,sat_and]
  intro hq
  have hc : Checked t q := (Lines.prf (ext q (ext t ρ)) (.var 1) (.var 0)).mp hq
  obtain ⟨eq,bindEq,u,hu,cu⟩ := gen hc ht
  subst z
  refine ⟨hs,hq,?_⟩
  simp only [sat_ex]
  refine ⟨i,x,a,p,u,?_⟩
  rw [genFields,sat_and,sat_and,satEarlier 7]
  unfold row at ht
  exact ⟨ht,bindEq,reference pr hs ht hu cu⟩

theorem splitEnv {N : Type} (σ : Fin 7 → N) :
    ∃ (ρ : Fin 6 → N) (t : N), σ = ext t ρ := by
  refine ⟨fun i => σ i.succ,σ 0,?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem mpPA (mp : MP) :
    Proof [] (.imp (.and Lines.active (Instruction.mp (.var 0))) (mpResult none)) := by
  apply consequence
  intro M _ _ σ _
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  exact applyMP none ρ t (fun h e => mp h e) (fun _ _ _ _ _ => True.intro)

theorem genPA (gen : Gen) :
    Proof [] (.imp (.and Lines.active (Instruction.gen (.var 0))) (genResult none)) := by
  apply consequence
  intro M _ _ σ _
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  exact applyGen gen none ρ t (fun _ _ _ _ _ => True.intro)

theorem mpContext (mp : MP) (r : Lines.Reading) :
    Proof r.context (.imp (Lines.table r.truth).mp (mpResult (some r.truth))) := by
  apply consequence
  intro M _ _ σ ctx
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  exact applyMP _ ρ t (fun h e => mp h e) (prior r ρ t ctx)

theorem genContext (gen : Gen) (r : Lines.Reading) :
    Proof r.context (.imp (Lines.table r.truth).gen (genResult (some r.truth))) := by
  apply consequence
  intro M _ _ σ ctx
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  exact applyGen gen _ ρ t (prior r ρ t ctx)


/-- Recover the uniform assertion from the specified sequent. Take the
original proof to be the active suffix itself and use uniqueness of all
five wire fields. -/
theorem ofMPSequent (h : Proof [] (.imp (.and Lines.active (Instruction.mp (.var 0)))
    (mpResult none))) : MP := by
  intro M _ _ t q z p i j a chk e
  let ρ : Fin 6 → M := fun _ => t
  have hs : sat (ext t ρ) Lines.suffix := by
    rw [Lines.suffix,sat_ex]
    exact ⟨num 0,(sat_suffix ..).mpr (drops_start t)⟩
  have hc := (Lines.prf (ext q (ext t ρ)) (.var 1) (.var 0)).mpr chk
  have act : sat (ext t ρ) Lines.active :=
    (sat_and ..).mpr ⟨hs,(sat_ex ..).mpr ⟨q,hc⟩⟩
  have tag : sat (ext t ρ) (Instruction.mp (.var 0)) := by
    simp only [Instruction.mp,Instruction.inference,Instruction.starts,sat_ex,sat]
    exact ⟨i,j,a,z,p,e⟩
  have hh := sound h (ext t ρ) ((sat_and ..).mpr ⟨act,tag⟩) q hc
  simp only [sat_and,sat_ex,mpFields,satEarlier 8] at hh
  obtain ⟨_,_,i',j',a',p',u,v,he,⟨du,_,_,cu,_⟩,dv,_,_,cv,_⟩ := hh
  change t = row q (three 1 i' j' a') p' at he
  have et := pair_inj (he.symm.trans e)
  have ef := pair_inj (pair_inj et.1).2
  have e1 := pair_inj (pair_inj (pair_inj ef.2).1).2
  have e2 := pair_inj e1.2
  rw [← et.2,← e1.1,← e2.1,← (pair_inj e2.2).1]
  exact ⟨ef.1,u,v,du,cu,dv,cv⟩

end LTF.I.References
