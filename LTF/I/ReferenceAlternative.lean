import LTF.I.ReferenceMeta
import LTF.I.ReferenceDirect
import LTF.I.ReferenceWidth
import LTF.I.ReferenceSpecial

/-! Decompose MP without assuming that an appended Horn certificate
can be checked again. Keep the two exact suffixes and use the original
binary predicate on all the component proofs. -/
namespace LTF.I.References
open Laver.Arith (Term Form Proof)
open LTF.A.Model LTF.B LTF.B.HeadCheck
open LTF.B.Internal (nodeT pairT)
variable {M : Type} [Ops M] [IsPA M]

def Place (d t p i u : M) : Prop :=
  Drops p i u ∧ lt u t ∧ ∃ k, Drops d k u

def Available (P : M → Prop) (t u a : M) : Prop :=
  lt u t ∧ Checked u a ∧ P a

def LeftCase (P : M → Prop) (t u q : M) : Prop :=
  Available P t u q ∨
  ∃ f g s k b, u = modusTape f g s k b q ∧ Drops (joinTape g s f) k f ∧
    Runs Raw.meta g (pair s k) ∧ Available P t f (impCode b q) ∧ Available P t g b

def RightCase (P : M → Prop) (t u v a : M) : Prop :=
  Available P t v a ∨
  ∃ c s r z, v = joinTape c s u ∧ v = row a r z ∧ (∃ i, Cert c s i a) ∧ Available P t c a

def DataAt (P : M → Prop) (d t p i j a q : M) : Prop :=
  ∃ u v, Place d t p i u ∧ Place d t p j v ∧
    LeftCase P t u (impCode a q) ∧ RightCase P t u v a

private theorem locate {d t p i u z r : M} (st : ∃ k, Drops d k t) (e : t = row z r p)
    (h : Drops p i u) : Place d t p i u := by
  obtain ⟨k,hk⟩ := st
  rw [e] at hk ⊢
  exact ⟨h,lt_of_le_of_lt (lt_succ.mp h.2.1) (snd_lt_pair _ _),
    _,chainDrops hk (drops_next _ h)⟩

theorem decompose {P : M → Prop} {d t p z i j a q : M}
    (read : ∀ u f, lt u t → Checked u f → P f)
    (st : ∃ k, Drops d k t) (h : Checked t q) (e : t = row z (three 1 i j a) p) :
    q = z ∧ DataAt P d t p i j a q := by
  have givenProof (u f : M) (ltU : lt u t) (ok : Checked u f) : Available P t u f :=
    ⟨ltU,ok,read _ _ ltU ok⟩
  have ordinary (hd : Direct t q) : q = z ∧ DataAt P d t p i j a q := by
    obtain ⟨eq,u,v,hu,cu,hv,cv⟩ := directMP hd e
    have pu := locate st e hu
    have pv := locate st e hv
    exact ⟨eq,u,v,pu,pv,.inl (givenProof _ _ pu.2.1 cu),.inl (givenProof _ _ pv.2.1 cv)⟩
  have appended (u c s : M) (hj : j = num 0) (ep : p = joinTape c s u)
      (hc : Cert c s i a) (f : lt u t → LeftCase P t u (impCode a q)) :
      DataAt P d t p i j a q := by
    have hu : Drops p i u := by rw [ep]; exact certDrops hc u
    have hv : Drops p j p := by rw [hj]; exact drops_start _
    have pu := locate st e hu
    have pv := locate st e hv
    have cl : lt c t := lt_of_le_of_lt
      (show le c p by rw [ep]; exact le_add_right _ _) pv.2.1
    obtain ⟨r,b,he⟩ := certHead hc u
    exact ⟨u,p,pu,pv,f pu.2.1,.inr ⟨c,s,r,b,ep,ep.trans he,⟨i,hc⟩,
      givenProof _ _ cl (checkProved _ s i _ hc)⟩⟩
  rcases formats h with hd|hf|hs
  · exact ordinary hd
  · rcases fixedMP hf e with hd|⟨eq,hj,u,w,l,c,s,ep,hu,hc⟩
    · exact ordinary hd
    exact ⟨eq,appended u c s hj ep hc
      (fun ltU => .inl (givenProof _ _ ltU (checkProved _ w l _ hu)))⟩
  · obtain ⟨eq,hj,f,w,l,g,s,k,c,r,b,ep,hf,hg,hm,hc⟩ := spliceMP hs e
    refine ⟨eq,appended _ c r hj ep hc ?_⟩
    intro ltU
    have hd := metaDrops hm f
    have ltJ : lt (joinTape g s f) t := lt_trans (snd_lt_pair _ _) ltU
    have ltF := lt_of_le_of_lt (lt_succ.mp hd.2.1) ltJ
    have ltG : lt g t := lt_of_le_of_lt (le_add_right _ _) ltJ
    exact .inr ⟨f,g,s,k,b,rfl,hd,hm,givenProof _ _ ltF (checkProved _ w l _ hf),
      givenProof _ _ ltG (directChecked hg)⟩

/-- The original offsets and the physical suffixes are retained in
both alternatives. Slots in the outer fields agree with mpFields. -/
def placeAt {n : Nat} (d t p i u : Term n) : Form n :=
  .and (A.Outer.suffix p i u) (.and (.lt u t)
    (.ex (A.Outer.suffix d.lift (.var 0) u.lift)))

def availableAt (k : Nat) (T : Option (Form 7)) (t u q : Term (6+k)) : Form (6+k) :=
  .and (.lt u t) (match T with
    | none => B.prfAt u q
    | some truth => .and (B.prfAt u q) (readAt k truth q))

/-- b,k,s,g,f,v,u,p,a,j,i,q,t,... -/
def innerParts (T U : Option (Form 7)) : Form 19 :=
  let goal : Term 19 := nodeT 3 [.var 8,.var 11]
  let tail : Term 19 := .add (.var 3) (.mul (.var 2) (.var 4))
  .and (.eq (.var 6)
    (pairT (nodeT 0 [goal,nodeT 1 [.var 1,.num 0,.var 0]]) tail))
    (.and (A.Outer.suffix tail (.var 1) (.var 4))
      (.and (availableAt 13 T (.var 12) (.var 4) (nodeT 3 [.var 0,goal]))
        (availableAt 13 U (.var 12) (.var 3) (.var 0))))

/-- z,r,s,c,v,u,p,a,j,i,q,t,... -/
def appendedAt (T : Option (Form 7)) : Form 18 :=
  .and (.eq (.var 4) (.add (.var 3) (.mul (.var 2) (.var 5))))
    (.and (.eq (.var 4) (pairT (nodeT 0 [.var 7,.var 1]) (.var 0)))
      (availableAt 12 T (.var 11) (.var 3) (.var 7)))

def parts (T U : Option (Form 7)) : Form 14 :=
  .and (.eq (.var 7) (pairT (nodeT 0 [.var 6, nodeT 1 [.var 5,.var 4,.var 3]]) (.var 2)))
    (.and (placeAt (.var 11) (.var 7) (.var 2) (.var 5) (.var 1))
      (.and (placeAt (.var 11) (.var 7) (.var 2) (.var 4) (.var 0))
        (.and (Raw.unionF (availableAt 8 T (.var 7) (.var 1) (nodeT 3 [.var 3,.var 6]))
          (.ex (.ex (.ex (.ex (.ex (innerParts T U)))))))
          (Raw.unionF (availableAt 8 T (.var 7) (.var 0) (.var 3))
            (.ex (.ex (.ex (.ex (appendedAt U)))))))))

def components (T : Option (Form 7)) := parts T T

def decomposedMP (T : Option (Form 7)) : Form 7 :=
  retain (.ex (.ex (.ex (.ex (.ex (.ex (components T)))))))

def reading (T : Option (Form 7)) (ρ : Fin 6 → M) (q : M) : Prop :=
  match T with
  | none => True
  | some truth => sat (ext q ρ) truth

omit [IsPA M] in
theorem satAvailable (k : Nat) (σ : Fin (6+k) → M) (T : Option (Form 7))
    (t u a : Term (6+k)) :
    sat σ (availableAt k T t u a) ↔
    Available (reading T (fun j : Fin 6 => σ (param k j))) (val σ t) (val σ u) (val σ a) := by
  cases T <;>
    simp only [availableAt,sat_and,sat,Lines.prf,satReadAt k,Available,reading,Checked,and_true]

theorem satPlace {n : Nat} (σ : Fin n → M) (d t p i u : Term n) :
    sat σ (placeAt d t p i u) ↔ Place (val σ d) (val σ t) (val σ p) (val σ i) (val σ u) := by
  simp only [placeAt,Place,sat_and,sat_suffix,sat,sat_ex,val_lift,val,ext_zero]

theorem realizeData (ρ : Fin 6 → M) (t q i j a p : M) (T : Option (Form 7))
    (e : t = row q (three 1 i j a) p) (h : DataAt (reading T ρ) (ρ 3) t p i j a q) :
    sat (ext q (ext t ρ)) (.ex (.ex (.ex (.ex (.ex (.ex (components T))))))) := by
  obtain ⟨u,v,pu,pv,hu,hv⟩ := h
  simp only [sat_ex]
  refine ⟨i,j,a,p,u,v,?_⟩
  simp only [components,parts,sat_and,satPlace,satUnion]
  refine ⟨e,pu,pv,?_,?_⟩
  · rcases hu with hl|⟨f,g,s,k,b,he,hd,_,hf,hg⟩
    · left
      rw [satAvailable 8]
      exact hl
    right
    simp only [sat_ex]
    refine ⟨f,g,s,k,b,?_⟩
    simp only [innerParts,sat_and,sat_suffix,satAvailable 13]
    exact ⟨he,hd,hf,hg⟩
  · rcases hv with hr|⟨c,s,r,z,he,eh,_,hc⟩
    · left
      rw [satAvailable 8]
      exact hr
    right
    simp only [sat_ex]
    refine ⟨c,s,r,z,?_⟩
    simp only [appendedAt,sat_and,satAvailable 12]
    exact ⟨he,eh,hc⟩

private theorem replayData (ρ : Fin 6 → M) (t : M) (T : Option (Form 7))
    (read : ∀ u f, lt u t → Checked u f → reading T ρ f) :
    sat (ext t ρ) (.imp (.and Lines.active (Instruction.mp (.var 0))) (decomposedMP T)) := by
  rw [sat,sat_and]
  rintro ⟨ha,hm⟩
  have hs := ((sat_and ..).mp ha).1
  have st : ∃ k, Drops (ρ 3) k t := by
    obtain ⟨k,hk⟩ := (sat_ex ..).mp hs
    exact ⟨k,(sat_suffix ..).mp hk⟩
  simp only [Instruction.mp,Instruction.inference,Instruction.starts,sat_ex,sat] at hm
  obtain ⟨i,j,a,z,p,ht⟩ := hm
  change t = row z (three 1 i j a) p at ht
  rw [decomposedMP,retain,sat]
  intro q
  rw [sat,sat_and,sat_lift,sat_and]
  intro hq
  have hc : Checked t q := (Lines.prf (ext q (ext t ρ)) (.var 1) (.var 0)).mp hq
  obtain ⟨eq,data⟩ := decompose read st hc ht
  subst z
  exact ⟨hs,hq,realizeData ρ t q i j a p T ht data⟩

/-- Unconditional PA consequence of the actual active MP instruction. -/
theorem decomposedPA :
    Proof [] (.imp (.and Lines.active (Instruction.mp (.var 0))) (decomposedMP none)) := by
  apply consequence
  intro M _ _ σ _
  let ρ : Fin 6 → M := fun i => σ i.succ
  have e : σ = ext (σ 0) ρ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [e]
  exact replayData ρ _ none (fun _ _ _ _ => True.intro)

open Laver.Arith F.Internal

def unguarded (truth : Form 7) : Form 7 :=
  .all (.imp (B.prfAt (.var 1) (.var 0)) (skip truth))

end LTF.I.References
