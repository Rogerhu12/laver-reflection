import LTF.F.ZeroAssembly
import LTF.F.Availability
import LTF.A.Coherent
import LTF.A.Table

/-! Obtain both masks in the same table, without assuming a sign.
Failure then rules out a positive bit for every eligible assignment. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
variable {M : Type} [Ops M] [IsPA M]

theorem accurateChecked {B p q : M} (h : Accurate B B p q) :
    (diagramBits M).checked B p q := by
  intro c a hc ha seen
  have cell := (h c a hc hc ha).1.mp seen
  rcases cell with ⟨rfl,_⟩ | ⟨x,y,rfl,v,w,hv,hw,_⟩ | ⟨x,y,rfl,v,w,hv,hw,_⟩ |
    ⟨x,y,rfl,hx,hy,_⟩ | ⟨x,y,rfl,hx,hy,_⟩ |
    ⟨x,y,rfl,v,hv,r,_⟩ | ⟨x,y,rfl,v,hv,r,_⟩
  · exact .inl ⟨rfl,fun e => ((h.closed a ha).1 hc).2.mp e⟩
  · have eq := ((h.atomic (x := x) (y := y) ha v w hv hw).1 hc).2
    exact .inr (.inl ⟨x,y,rfl,v,w,hv,hw,eq⟩)
  · have eq := ((h.atomic (x := x) (y := y) ha v w hv hw).2 hc).2
    exact .inr (.inr (.inl ⟨x,y,rfl,v,w,hv,hw,eq⟩))
  · have eq := ((h.binary (x := x) (y := y) ha hx hy).1 hc).2
    exact .inr (.inr (.inr (.inl ⟨x,y,rfl,hx,hy,eq⟩)))
  · have eq := ((h.binary (x := x) (y := y) ha hx hy).2 hc).2
    exact .inr (.inr (.inr (.inr (.inl ⟨x,y,rfl,hx,hy,eq⟩))))
  · have eq := ((h.binder (x := x) (y := y) ha v hv r).1 hc).2
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨x,y,rfl,v,hv,r,eq⟩)))))
  · have eq := ((h.binder (x := x) (y := y) ha v hv r).2 hc).2
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨x,y,rfl,v,hv,r,eq⟩)))))

theorem masksOfAccurate (ρ : Fin 3 → M) (j z rest r i : M) {B p q t m : M}
    (h : Accurate B B p q) (hm : lt m B) (hz : lt z B)
    (seen : mark p m z) (hb : ρ 2 = pair t m) :
    sat (ext j (ext z (ext (pair B (pair p (pair q rest))) (ext r (ext i ρ)))))
      (Group.masks graphs) := by
  simp only [Group.masks, sat, sat_ex, sat_and, signAt, Paths.get, sat_sub,
    tableAt, val]
  exact fun _ => ⟨B,p,q,rest,t,m,rfl,hb,hm,hz,seen,accurateChecked h⟩

theorem rootTable (ρ : Fin 3 → M) (z t m : M) (ha : sat ρ I.datum.accepted)
    (hb : ρ 2 = pair t m) (hz : Drops z t (ρ 1)) :
    ∃ B p q, Accurate B B p q ∧ lt m B ∧ lt z B ∧ mark p m z := by
  have shape : sat ρ (A.Outer.shape (.var 2) (.var 1)) := ((sat_and ..).mp ha).1
  obtain ⟨l,hl,f⟩ := (sat_shape ..).mp shape
  obtain ⟨L,hL⟩ := visibleOfFormed f hb z (dropsThen hz hl)
  obtain ⟨hm,small,h⟩ := hL (S L) (lt_succ_self L)
  obtain ⟨p,q,_,_,acc⟩ := has_table (S L)
  exact ⟨S L,p,q,acc,hm,small,h p q acc.closed⟩

theorem assembledBound (ρ : Fin 3 → M) (r i z t m : M)
    (hf : sat (ext r (ext i ρ)) failed) (hb : ρ 2 = pair t m)
    (hz : Drops z t (ρ 1)) (ha : ∀ j, Assembled (ext z (ext r (ext i ρ))) t j) :
    sat (ext z (ext r (ext i ρ))) I.witnessBound := by
  obtain ⟨η,hη,hr,_,_⟩ := firstColumn ρ r i hf
  obtain ⟨rest,eq,_⟩ := cap η hη
  have headR : r = pair (η 26) rest := hr.symm.trans eq
  apply bounded _ (η 26) rest t m headR hb
  intro j hj
  obtain ⟨v,hv⟩ := get_of_drop hz hj
  obtain ⟨θ,hθ,hr',_,small⟩ := (ha j).2.2 hj v hv
  obtain ⟨tail,eq',below⟩ := cap θ hθ
  have same : θ 26 = η 26 := (pair_inj (eq'.symm.trans (hr'.trans headR))).1
  rw [same] at below
  exact ⟨v,lt_trans small below,hv⟩

theorem negativeRoot (ρ : Fin 3 → M) (r i z t m B p q : M)
    (hf : sat (ext r (ext i ρ)) failed) (hb : ρ 2 = pair t m)
    (hz : Drops z t (ρ 1)) (ha : ∀ j, Assembled (ext z (ext r (ext i ρ))) t j)
    (ok : (diagramBits M).checked B p q) (hm : lt m B) (small : lt z B)
    (seen : mark p m z) : ¬ mark q m z := by
  intro yes
  have holds := LTF.F.Joint.Decode.truth ok hm small seen yes
  have bound := assembledBound ρ r i z t m hf hb hz ha
  have miss : sat (ext r (ext i ρ)) (.neg I.datum.hit) := ((sat_and ..).mp hf).2
  rw [sat] at miss
  apply miss
  rw [Triple.hit,sat_ex]
  refine ⟨z,(sat_and ..).mpr ⟨bound,?_⟩⟩
  change sat (ext z (ext r (ext i ρ))) (.ex (.ex (.and (Payload.widen I.pieces.header)
    (.and (Payload.widen I.pieces.suffix) (Payload.widen I.pieces.matrix)))))
  rw [sat_ex]
  refine ⟨t,(sat_ex ..).mpr ⟨m,?_⟩⟩
  rw [sat_and,headAt,sat_and,suffixAt,matrixAt]
  exact ⟨hb,hz,holds⟩

theorem noStamp (ρ : Fin 3 → M) (r i z t m u B p q : M)
    (mask : Masks u B p q) (no : ¬ mark q m z) :
    ¬ sat (ext m (ext t (ext u (ext z (ext r (ext i ρ)))))) (Block.stamp graphs) := by
  intro stamp
  exact no (bitAt (ext z (ext r (ext i ρ))) u t m B p q mask stamp)

#print axioms rootTable
#print axioms negativeRoot
#print axioms noStamp
end LTF.F.Live
